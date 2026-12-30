// Lean compiler output
// Module: Lean.Meta.Sym.Util
// Imports: public import Lean.Meta.Sym.SymM public import Lean.Meta.Transform import Lean.Util.ForEachExpr public import Lean.Meta.Sym.AlphaShareBuilder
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint64_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM;
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint8_t l_Lean_Level_isAlreadyNormalizedCheap(lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDecl___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_ptrEqList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_preprocessExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Meta.Sym.Util"};
static const lean_object* l_Lean_Meta_Sym_preprocessExpr___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_preprocessExpr___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_preprocessExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Meta.Sym.preprocessExpr"};
static const lean_object* l_Lean_Meta_Sym_preprocessExpr___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_preprocessExpr___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_preprocessExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 110, .m_capacity = 110, .m_length = 109, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Sym.Util.949373316._hygCtx._hyg.9.0 ).enforceUnfoldReducible\n  "};
static const lean_object* l_Lean_Meta_Sym_preprocessExpr___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_preprocessExpr___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_preprocessExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_preprocessExpr___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_preprocessExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_preprocessExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_preprocessMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "term is not in the maximally shared table"};
static const lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__1;
static const lean_string_object l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "] "};
static const lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_checkMaxShared___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_checkMaxShared___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_checkMaxShared___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_checkMaxShared___closed__0;
static lean_once_cell_t l_Lean_Expr_checkMaxShared___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_checkMaxShared___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_checkMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_checkMaxShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_checkMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_checkMaxShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_normalizeLevels_spec__0(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_normalizeLevels___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_normalizeLevels___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_normalizeLevels___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_normalizeLevels___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_normalizeLevels___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_normalizeLevels___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_normalizeLevels___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12_spec__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_normalizeLevels___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_normalizeLevels___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_normalizeLevels___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_normalizeLevels___closed__0_value;
static const lean_closure_object l_Lean_Meta_Sym_normalizeLevels___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_normalizeLevels___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_normalizeLevels___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_normalizeLevels___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_normalizeLevels(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_normalizeLevels___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12_spec__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_mkNotS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_Sym_mkNotS___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_mkNotS___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_mkNotS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_mkNotS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_Sym_mkNotS___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_mkNotS___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkNotS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkNotS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_mkAndS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_Sym_mkAndS___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_mkAndS___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_mkAndS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_mkAndS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_Sym_mkAndS___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_mkAndS___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkAndS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkAndS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_mkOrS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_Meta_Sym_mkOrS___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_mkOrS___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_mkOrS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_mkOrS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_Meta_Sym_mkOrS___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_mkOrS___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkOrS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkOrS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_mkExistsS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l_Lean_Meta_Sym_mkExistsS___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_mkExistsS___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_mkExistsS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_mkExistsS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l_Lean_Meta_Sym_mkExistsS___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_mkExistsS___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkExistsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkExistsS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__0(lean_object* v_k_1_, lean_object* v_____do__lift_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = lean_apply_1(v_k_1_, v_____do__lift_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__1(lean_object* v___x_4_, lean_object* v_inst_5_, lean_object* v_toBind_6_, lean_object* v___f_7_, lean_object* v_x_8_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_9_ = l_Lean_Expr_fvarId_x21(v_x_8_);
v___x_10_ = l_Lean_Meta_Sym_Internal_mkFVarS___redArg(v___x_4_, v___x_9_);
v___x_11_ = lean_apply_2(v_inst_5_, lean_box(0), v___x_10_);
v___x_12_ = lean_apply_4(v_toBind_6_, lean_box(0), lean_box(0), v___x_11_, v___f_7_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__1___boxed(lean_object* v___x_13_, lean_object* v_inst_14_, lean_object* v_toBind_15_, lean_object* v___f_16_, lean_object* v_x_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__1(v___x_13_, v_inst_14_, v_toBind_15_, v___f_16_, v_x_17_);
lean_dec_ref(v_x_17_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg(lean_object* v_inst_19_, lean_object* v_inst_20_, lean_object* v_inst_21_, lean_object* v_name_22_, uint8_t v_bi_23_, lean_object* v_type_24_, lean_object* v_k_25_){
_start:
{
lean_object* v___x_26_; lean_object* v_toBind_27_; lean_object* v___f_28_; lean_object* v___f_29_; uint8_t v___x_30_; lean_object* v___x_31_; 
v___x_26_ = l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM;
v_toBind_27_ = lean_ctor_get(v_inst_19_, 1);
v___f_28_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__0), 2, 1);
lean_closure_set(v___f_28_, 0, v_k_25_);
lean_inc(v_toBind_27_);
v___f_29_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_29_, 0, v___x_26_);
lean_closure_set(v___f_29_, 1, v_inst_21_);
lean_closure_set(v___f_29_, 2, v_toBind_27_);
lean_closure_set(v___f_29_, 3, v___f_28_);
v___x_30_ = 0;
v___x_31_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_20_, v_inst_19_, v_name_22_, v_bi_23_, v_type_24_, v___f_29_, v___x_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___redArg___boxed(lean_object* v_inst_32_, lean_object* v_inst_33_, lean_object* v_inst_34_, lean_object* v_name_35_, lean_object* v_bi_36_, lean_object* v_type_37_, lean_object* v_k_38_){
_start:
{
uint8_t v_bi_boxed_39_; lean_object* v_res_40_; 
v_bi_boxed_39_ = lean_unbox(v_bi_36_);
v_res_40_ = l_Lean_Meta_Sym_withLocalDeclS___redArg(v_inst_32_, v_inst_33_, v_inst_34_, v_name_35_, v_bi_boxed_39_, v_type_37_, v_k_38_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS(lean_object* v_n_41_, lean_object* v_00_u03b1_42_, lean_object* v_inst_43_, lean_object* v_inst_44_, lean_object* v_inst_45_, lean_object* v_name_46_, uint8_t v_bi_47_, lean_object* v_type_48_, lean_object* v_k_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_Meta_Sym_withLocalDeclS___redArg(v_inst_43_, v_inst_44_, v_inst_45_, v_name_46_, v_bi_47_, v_type_48_, v_k_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___boxed(lean_object* v_n_51_, lean_object* v_00_u03b1_52_, lean_object* v_inst_53_, lean_object* v_inst_54_, lean_object* v_inst_55_, lean_object* v_name_56_, lean_object* v_bi_57_, lean_object* v_type_58_, lean_object* v_k_59_){
_start:
{
uint8_t v_bi_boxed_60_; lean_object* v_res_61_; 
v_bi_boxed_60_ = lean_unbox(v_bi_57_);
v_res_61_ = l_Lean_Meta_Sym_withLocalDeclS(v_n_51_, v_00_u03b1_52_, v_inst_53_, v_inst_54_, v_inst_55_, v_name_56_, v_bi_boxed_60_, v_type_58_, v_k_59_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___redArg(lean_object* v_inst_62_, lean_object* v_inst_63_, lean_object* v_inst_64_, lean_object* v_name_65_, lean_object* v_type_66_, lean_object* v_val_67_, lean_object* v_k_68_, uint8_t v_nondep_69_){
_start:
{
lean_object* v___x_70_; lean_object* v_toBind_71_; lean_object* v___f_72_; lean_object* v___f_73_; uint8_t v___x_74_; lean_object* v___x_75_; 
v___x_70_ = l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM;
v_toBind_71_ = lean_ctor_get(v_inst_62_, 1);
v___f_72_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__0), 2, 1);
lean_closure_set(v___f_72_, 0, v_k_68_);
lean_inc(v_toBind_71_);
v___f_73_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withLocalDeclS___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_73_, 0, v___x_70_);
lean_closure_set(v___f_73_, 1, v_inst_64_);
lean_closure_set(v___f_73_, 2, v_toBind_71_);
lean_closure_set(v___f_73_, 3, v___f_72_);
v___x_74_ = 0;
v___x_75_ = l_Lean_Meta_withLetDecl___redArg(v_inst_63_, v_inst_62_, v_name_65_, v_type_66_, v_val_67_, v___f_73_, v_nondep_69_, v___x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___redArg___boxed(lean_object* v_inst_76_, lean_object* v_inst_77_, lean_object* v_inst_78_, lean_object* v_name_79_, lean_object* v_type_80_, lean_object* v_val_81_, lean_object* v_k_82_, lean_object* v_nondep_83_){
_start:
{
uint8_t v_nondep_boxed_84_; lean_object* v_res_85_; 
v_nondep_boxed_84_ = lean_unbox(v_nondep_83_);
v_res_85_ = l_Lean_Meta_Sym_withLetDeclS___redArg(v_inst_76_, v_inst_77_, v_inst_78_, v_name_79_, v_type_80_, v_val_81_, v_k_82_, v_nondep_boxed_84_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS(lean_object* v_n_86_, lean_object* v_00_u03b1_87_, lean_object* v_inst_88_, lean_object* v_inst_89_, lean_object* v_inst_90_, lean_object* v_name_91_, lean_object* v_type_92_, lean_object* v_val_93_, lean_object* v_k_94_, uint8_t v_nondep_95_){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = l_Lean_Meta_Sym_withLetDeclS___redArg(v_inst_88_, v_inst_89_, v_inst_90_, v_name_91_, v_type_92_, v_val_93_, v_k_94_, v_nondep_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___boxed(lean_object* v_n_97_, lean_object* v_00_u03b1_98_, lean_object* v_inst_99_, lean_object* v_inst_100_, lean_object* v_inst_101_, lean_object* v_name_102_, lean_object* v_type_103_, lean_object* v_val_104_, lean_object* v_k_105_, lean_object* v_nondep_106_){
_start:
{
uint8_t v_nondep_boxed_107_; lean_object* v_res_108_; 
v_nondep_boxed_107_ = lean_unbox(v_nondep_106_);
v_res_108_ = l_Lean_Meta_Sym_withLetDeclS(v_n_97_, v_00_u03b1_98_, v_inst_99_, v_inst_100_, v_inst_101_, v_name_102_, v_type_103_, v_val_104_, v_k_105_, v_nondep_boxed_107_);
return v_res_108_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___closed__0(void){
_start:
{
lean_object* v___x_109_; 
v___x_109_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0(lean_object* v_msg_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v___x_118_; lean_object* v___x_391__overap_119_; lean_object* v___x_120_; 
v___x_118_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___closed__0, &l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___closed__0);
v___x_391__overap_119_ = lean_panic_fn_borrowed(v___x_118_, v_msg_110_);
lean_inc(v___y_116_);
lean_inc_ref(v___y_115_);
lean_inc(v___y_114_);
lean_inc_ref(v___y_113_);
lean_inc(v___y_112_);
lean_inc_ref(v___y_111_);
v___x_120_ = lean_apply_7(v___x_391__overap_119_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_120_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_120_);
lean_dec_ref(v___x_120_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0___boxed(lean_object* v_msg_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0(v_msg_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
return v_res_129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___redArg(lean_object* v_e_130_, lean_object* v___y_131_){
_start:
{
uint8_t v___x_133_; 
v___x_133_ = l_Lean_Expr_hasMVar(v_e_130_);
if (v___x_133_ == 0)
{
uint8_t v_tag_134_; 
v_tag_134_ = 0;
struct lean_results_1 _res = {v_e_130_, v_tag_134_};
return _res;
}
else
{
lean_object* v___x_135_; lean_object* v_mctx_136_; lean_object* v___x_137_; lean_object* v_fst_138_; lean_object* v_snd_139_; lean_object* v___x_140_; lean_object* v_cache_141_; lean_object* v_zetaDeltaFVarIds_142_; lean_object* v_postponed_143_; lean_object* v_diag_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_153_; 
v___x_135_ = lean_st_ref_get(v___y_131_);
v_mctx_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc_ref(v_mctx_136_);
lean_dec(v___x_135_);
v___x_137_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_130_, v_mctx_136_);
v_fst_138_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_fst_138_);
v_snd_139_ = lean_ctor_get(v___x_137_, 1);
lean_inc(v_snd_139_);
lean_dec_ref(v___x_137_);
v___x_140_ = lean_st_ref_take(v___y_131_);
v_cache_141_ = lean_ctor_get(v___x_140_, 1);
v_zetaDeltaFVarIds_142_ = lean_ctor_get(v___x_140_, 2);
v_postponed_143_ = lean_ctor_get(v___x_140_, 3);
v_diag_144_ = lean_ctor_get(v___x_140_, 4);
v_isSharedCheck_153_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_153_ == 0)
{
lean_object* v_unused_154_; 
v_unused_154_ = lean_ctor_get(v___x_140_, 0);
lean_dec(v_unused_154_);
v___x_146_ = v___x_140_;
v_isShared_147_ = v_isSharedCheck_153_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_diag_144_);
lean_inc(v_postponed_143_);
lean_inc(v_zetaDeltaFVarIds_142_);
lean_inc(v_cache_141_);
lean_dec(v___x_140_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_153_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
lean_object* v___x_149_; 
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 0, v_snd_139_);
v___x_149_ = v___x_146_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_snd_139_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_cache_141_);
lean_ctor_set(v_reuseFailAlloc_152_, 2, v_zetaDeltaFVarIds_142_);
lean_ctor_set(v_reuseFailAlloc_152_, 3, v_postponed_143_);
lean_ctor_set(v_reuseFailAlloc_152_, 4, v_diag_144_);
v___x_149_ = v_reuseFailAlloc_152_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
lean_object* v___x_150_; uint8_t v_tag_151_; 
v___x_150_ = lean_st_ref_put(v___y_131_, v___x_149_);
v_tag_151_ = 0;
struct lean_results_1 _res = {v_fst_138_, v_tag_151_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___redArg___boxed(lean_object* v_e_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___redArg(v_e_155_, v___y_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec(v___y_156_);
return v_res_158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1(lean_object* v_e_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___redArg(v_e_159_, v___y_163_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___boxed(lean_object* v_e_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
lean_object* v_res_177_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1(v_e_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_, v___y_175_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec(v___y_173_);
lean_dec_ref(v___y_172_);
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
return v_res_177_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_preprocessExpr___closed__3(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_181_ = ((lean_object*)(l_Lean_Meta_Sym_preprocessExpr___closed__2));
v___x_182_ = lean_unsigned_to_nat(2u);
v___x_183_ = lean_unsigned_to_nat(36u);
v___x_184_ = ((lean_object*)(l_Lean_Meta_Sym_preprocessExpr___closed__1));
v___x_185_ = ((lean_object*)(l_Lean_Meta_Sym_preprocessExpr___closed__0));
v___x_186_ = l_mkPanicMessageWithDecl(v___x_185_, v___x_184_, v___x_183_, v___x_182_, v___x_181_);
return v___x_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_preprocessExpr(lean_object* v_e_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
lean_object* v___y_195_; uint8_t v___y_196_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_188_);
v___y_195_ = _res.v0;
v___y_196_ = _res.v1;
}
if (v___y_196_ == 0)
{
uint8_t v_enforceUnfoldReducible_197_; 
v_enforceUnfoldReducible_197_ = lean_ctor_get_uint8(v___y_195_, 1);
lean_dec(v___y_195_);
if (v_enforceUnfoldReducible_197_ == 0)
{
lean_object* v___x_198_; 
lean_dec_ref(v_e_187_);
v___x_198_ = lean_obj_once(&l_Lean_Meta_Sym_preprocessExpr___closed__3, &l_Lean_Meta_Sym_preprocessExpr___closed__3_once, _init_l_Lean_Meta_Sym_preprocessExpr___closed__3);
return l_panic___at___00Lean_Meta_Sym_preprocessExpr_spec__0(v___x_198_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
}
else
{
lean_object* v___y_201_; uint8_t v___y_202_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_preprocessExpr_spec__1___redArg(v_e_187_, v_a_191_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
return l_Lean_Meta_Sym_shareCommon(v___y_201_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
}
}
else
{
uint8_t v_tag_205_; 
lean_dec_ref(v_e_187_);
v_tag_205_ = 1;
struct lean_results_1 _res = {v___y_195_, v_tag_205_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_preprocessExpr___boxed(lean_object* v_e_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_res_214_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_e_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v_a_212_);
lean_dec_ref(v_a_211_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_215_, lean_object* v_x_216_, lean_object* v_x_217_, lean_object* v_x_218_){
_start:
{
lean_object* v_ks_219_; lean_object* v_vs_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_244_; 
v_ks_219_ = lean_ctor_get(v_x_215_, 0);
v_vs_220_ = lean_ctor_get(v_x_215_, 1);
v_isSharedCheck_244_ = !lean_is_exclusive(v_x_215_);
if (v_isSharedCheck_244_ == 0)
{
v___x_222_ = v_x_215_;
v_isShared_223_ = v_isSharedCheck_244_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_vs_220_);
lean_inc(v_ks_219_);
lean_dec(v_x_215_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_244_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = lean_array_get_size(v_ks_219_);
v___x_225_ = lean_nat_dec_lt(v_x_216_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
lean_dec(v_x_216_);
v___x_226_ = lean_array_push(v_ks_219_, v_x_217_);
v___x_227_ = lean_array_push(v_vs_220_, v_x_218_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 1, v___x_227_);
lean_ctor_set(v___x_222_, 0, v___x_226_);
v___x_229_ = v___x_222_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v___x_227_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
else
{
lean_object* v_k_x27_231_; uint8_t v___x_232_; 
v_k_x27_231_ = lean_array_fget_borrowed(v_ks_219_, v_x_216_);
v___x_232_ = l_Lean_instBEqFVarId_beq(v_x_217_, v_k_x27_231_);
if (v___x_232_ == 0)
{
lean_object* v___x_234_; 
if (v_isShared_223_ == 0)
{
v___x_234_ = v___x_222_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_ks_219_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_vs_220_);
v___x_234_ = v_reuseFailAlloc_238_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_235_ = lean_unsigned_to_nat(1u);
v___x_236_ = lean_nat_add(v_x_216_, v___x_235_);
lean_dec(v_x_216_);
v_x_215_ = v___x_234_;
v_x_216_ = v___x_236_;
goto _start;
}
}
else
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_242_; 
v___x_239_ = lean_array_fset(v_ks_219_, v_x_216_, v_x_217_);
v___x_240_ = lean_array_fset(v_vs_220_, v_x_216_, v_x_218_);
lean_dec(v_x_216_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 1, v___x_240_);
lean_ctor_set(v___x_222_, 0, v___x_239_);
v___x_242_ = v___x_222_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v___x_240_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1___redArg(lean_object* v_n_245_, lean_object* v_k_246_, lean_object* v_v_247_){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = lean_unsigned_to_nat(0u);
v___x_249_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1_spec__3___redArg(v_n_245_, v___x_248_, v_k_246_, v_v_247_);
return v___x_249_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_250_; 
v___x_250_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg(lean_object* v_x_251_, size_t v_x_252_, size_t v_x_253_, lean_object* v_x_254_, lean_object* v_x_255_){
_start:
{
if (lean_ptr_tag(v_x_251_) == 0)
{
lean_object* v_es_256_; size_t v___x_257_; size_t v___x_258_; lean_object* v_j_259_; lean_object* v___x_260_; uint8_t v___x_261_; 
v_es_256_ = lean_ctor_get(v_x_251_, 0);
v___x_257_ = ((size_t)31ULL);
v___x_258_ = lean_usize_land(v_x_252_, v___x_257_);
v_j_259_ = lean_usize_to_nat(v___x_258_);
v___x_260_ = lean_array_get_size(v_es_256_);
v___x_261_ = lean_nat_dec_lt(v_j_259_, v___x_260_);
if (v___x_261_ == 0)
{
lean_dec(v_j_259_);
lean_dec(v_x_255_);
lean_dec(v_x_254_);
return v_x_251_;
}
else
{
lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_301_; 
lean_inc_ref(v_es_256_);
v_isSharedCheck_301_ = !lean_is_exclusive(v_x_251_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; 
v_unused_302_ = lean_ctor_get(v_x_251_, 0);
lean_dec(v_unused_302_);
v___x_263_ = v_x_251_;
v_isShared_264_ = v_isSharedCheck_301_;
goto v_resetjp_262_;
}
else
{
lean_dec(v_x_251_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_301_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v_xs_265_; lean_object* v_v_266_; lean_object* v___x_267_; lean_object* v_xs_x27_268_; lean_object* v___y_270_; 
v_xs_265_ = lean_ensure_exclusive_array(v_es_256_);
v_v_266_ = lean_array_fget_borrowed(v_xs_265_, v_j_259_);
v___x_267_ = lean_box(0);
v_xs_x27_268_ = lean_array_fset_exclusive_no_dec(v_xs_265_, v_j_259_, v___x_267_);
switch(lean_obj_tag(v_v_266_))
{
case 0:
{
lean_object* v_key_275_; lean_object* v_val_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_286_; 
v_key_275_ = lean_ctor_get(v_v_266_, 0);
v_val_276_ = lean_ctor_get(v_v_266_, 1);
v_isSharedCheck_286_ = !lean_is_exclusive(v_v_266_);
if (v_isSharedCheck_286_ == 0)
{
v___x_278_ = v_v_266_;
v_isShared_279_ = v_isSharedCheck_286_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_val_276_);
lean_inc(v_key_275_);
lean_dec(v_v_266_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_286_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
uint8_t v___x_280_; 
v___x_280_ = l_Lean_instBEqFVarId_beq(v_x_254_, v_key_275_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_282_; 
lean_del_object(v___x_278_);
v___x_281_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_275_, v_val_276_, v_x_254_, v_x_255_);
v___x_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
v___y_270_ = v___x_282_;
goto v___jp_269_;
}
else
{
lean_object* v___x_284_; 
lean_dec(v_val_276_);
lean_dec(v_key_275_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_x_255_);
lean_ctor_set(v___x_278_, 0, v_x_254_);
v___x_284_ = v___x_278_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v_x_254_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_x_255_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
v___y_270_ = v___x_284_;
goto v___jp_269_;
}
}
}
}
case 1:
{
lean_object* v_node_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_299_; 
v_node_287_ = lean_ctor_get(v_v_266_, 0);
v_isSharedCheck_299_ = !lean_is_exclusive(v_v_266_);
if (v_isSharedCheck_299_ == 0)
{
v___x_289_ = v_v_266_;
v_isShared_290_ = v_isSharedCheck_299_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_node_287_);
lean_dec(v_v_266_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_299_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
size_t v___x_291_; size_t v___x_292_; size_t v___x_293_; size_t v___x_294_; lean_object* v___x_295_; lean_object* v___x_297_; 
v___x_291_ = ((size_t)5ULL);
v___x_292_ = lean_usize_shift_right(v_x_252_, v___x_291_);
v___x_293_ = ((size_t)1ULL);
v___x_294_ = lean_usize_add(v_x_253_, v___x_293_);
v___x_295_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg(v_node_287_, v___x_292_, v___x_294_, v_x_254_, v_x_255_);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 0, v___x_295_);
v___x_297_ = v___x_289_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
v___y_270_ = v___x_297_;
goto v___jp_269_;
}
}
}
case 2:
{
lean_object* v___x_300_; 
v___x_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_300_, 0, v_x_254_);
lean_ctor_set(v___x_300_, 1, v_x_255_);
v___y_270_ = v___x_300_;
goto v___jp_269_;
}
default: LEAN_UNREACHABLE();
}
v___jp_269_:
{
lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_271_ = lean_array_fset(v_xs_x27_268_, v_j_259_, v___y_270_);
lean_dec(v_j_259_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___x_271_);
v___x_273_ = v___x_263_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_271_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
return v___x_273_;
}
}
}
}
}
else
{
lean_object* v_ks_303_; lean_object* v_vs_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_322_; 
v_ks_303_ = lean_ctor_get(v_x_251_, 0);
v_vs_304_ = lean_ctor_get(v_x_251_, 1);
v_isSharedCheck_322_ = !lean_is_exclusive(v_x_251_);
if (v_isSharedCheck_322_ == 0)
{
v___x_306_ = v_x_251_;
v_isShared_307_ = v_isSharedCheck_322_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_vs_304_);
lean_inc(v_ks_303_);
lean_dec(v_x_251_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_322_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_309_; 
if (v_isShared_307_ == 0)
{
v___x_309_ = v___x_306_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_ks_303_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_vs_304_);
v___x_309_ = v_reuseFailAlloc_321_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
lean_object* v_newNode_310_; size_t v___x_311_; uint8_t v___x_312_; 
v_newNode_310_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1___redArg(v___x_309_, v_x_254_, v_x_255_);
v___x_311_ = ((size_t)7ULL);
v___x_312_ = lean_usize_dec_le(v___x_311_, v_x_253_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_313_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_310_);
v___x_314_ = lean_unsigned_to_nat(4u);
v___x_315_ = lean_nat_dec_lt(v___x_313_, v___x_314_);
lean_dec(v___x_313_);
if (v___x_315_ == 0)
{
lean_object* v_ks_316_; lean_object* v_vs_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v_ks_316_ = lean_ctor_get(v_newNode_310_, 0);
lean_inc_ref(v_ks_316_);
v_vs_317_ = lean_ctor_get(v_newNode_310_, 1);
lean_inc_ref(v_vs_317_);
lean_dec_ref(v_newNode_310_);
v___x_318_ = lean_unsigned_to_nat(0u);
v___x_319_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0);
v___x_320_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___redArg(v_x_253_, v_ks_316_, v_vs_317_, v___x_318_, v___x_319_);
lean_dec_ref(v_vs_317_);
lean_dec_ref(v_ks_316_);
return v___x_320_;
}
else
{
return v_newNode_310_;
}
}
else
{
return v_newNode_310_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___redArg(size_t v_depth_323_, lean_object* v_keys_324_, lean_object* v_vals_325_, lean_object* v_i_326_, lean_object* v_entries_327_){
_start:
{
lean_object* v___x_328_; uint8_t v___x_329_; 
v___x_328_ = lean_array_get_size(v_keys_324_);
v___x_329_ = lean_nat_dec_lt(v_i_326_, v___x_328_);
if (v___x_329_ == 0)
{
lean_dec(v_i_326_);
return v_entries_327_;
}
else
{
lean_object* v_k_330_; lean_object* v_v_331_; uint64_t v___x_332_; size_t v_h_333_; size_t v___x_334_; lean_object* v___x_335_; size_t v___x_336_; size_t v___x_337_; size_t v___x_338_; size_t v_h_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v_k_330_ = lean_array_fget_borrowed(v_keys_324_, v_i_326_);
v_v_331_ = lean_array_fget_borrowed(v_vals_325_, v_i_326_);
v___x_332_ = l_Lean_instHashableFVarId_hash(v_k_330_);
v_h_333_ = lean_uint64_to_usize(v___x_332_);
v___x_334_ = ((size_t)5ULL);
v___x_335_ = lean_unsigned_to_nat(1u);
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_sub(v_depth_323_, v___x_336_);
v___x_338_ = lean_usize_mul(v___x_334_, v___x_337_);
v_h_339_ = lean_usize_shift_right(v_h_333_, v___x_338_);
v___x_340_ = lean_nat_add(v_i_326_, v___x_335_);
lean_dec(v_i_326_);
lean_inc(v_v_331_);
lean_inc(v_k_330_);
v___x_341_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg(v_entries_327_, v_h_339_, v_depth_323_, v_k_330_, v_v_331_);
v_i_326_ = v___x_340_;
v_entries_327_ = v___x_341_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_343_, lean_object* v_keys_344_, lean_object* v_vals_345_, lean_object* v_i_346_, lean_object* v_entries_347_){
_start:
{
size_t v_depth_boxed_348_; lean_object* v_res_349_; 
v_depth_boxed_348_ = lean_unbox_usize(v_depth_343_);
lean_dec(v_depth_343_);
v_res_349_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___redArg(v_depth_boxed_348_, v_keys_344_, v_vals_345_, v_i_346_, v_entries_347_);
lean_dec_ref(v_vals_345_);
lean_dec_ref(v_keys_344_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___boxed(lean_object* v_x_350_, lean_object* v_x_351_, lean_object* v_x_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
size_t v_x_6610__boxed_355_; size_t v_x_6611__boxed_356_; lean_object* v_res_357_; 
v_x_6610__boxed_355_ = lean_unbox_usize(v_x_351_);
lean_dec(v_x_351_);
v_x_6611__boxed_356_ = lean_unbox_usize(v_x_352_);
lean_dec(v_x_352_);
v_res_357_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg(v_x_350_, v_x_6610__boxed_355_, v_x_6611__boxed_356_, v_x_353_, v_x_354_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0___redArg(lean_object* v_x_358_, lean_object* v_x_359_, lean_object* v_x_360_){
_start:
{
uint64_t v___x_361_; size_t v___x_362_; size_t v___x_363_; lean_object* v___x_364_; 
v___x_361_ = l_Lean_instHashableFVarId_hash(v_x_359_);
v___x_362_ = lean_uint64_to_usize(v___x_361_);
v___x_363_ = ((size_t)1ULL);
v___x_364_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg(v_x_358_, v___x_362_, v___x_363_, v_x_359_, v_x_360_);
return v___x_364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6_spec__8(lean_object* v_as_365_, size_t v_sz_366_, size_t v_i_367_, lean_object* v_b_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
uint8_t v___x_376_; 
v___x_376_ = lean_usize_dec_lt(v_i_367_, v_sz_366_);
if (v___x_376_ == 0)
{
uint8_t v_tag_377_; 
v_tag_377_ = 0;
struct lean_results_1 _res = {v_b_368_, v_tag_377_};
return _res;
}
else
{
lean_object* v_snd_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_463_; 
v_snd_378_ = lean_ctor_get(v_b_368_, 1);
v_isSharedCheck_463_ = !lean_is_exclusive(v_b_368_);
if (v_isSharedCheck_463_ == 0)
{
lean_object* v_unused_464_; 
v_unused_464_ = lean_ctor_get(v_b_368_, 0);
lean_dec(v_unused_464_);
v___x_380_ = v_b_368_;
v_isShared_381_ = v_isSharedCheck_463_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_snd_378_);
lean_dec(v_b_368_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_463_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_382_; lean_object* v_a_384_; lean_object* v_a_392_; 
v___x_382_ = lean_box(0);
v_a_392_ = lean_array_uget(v_as_365_, v_i_367_);
if (!lean_is_scalar(v_a_392_))
{
lean_object* v_snd_393_; lean_object* v_val_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_462_; 
v_snd_393_ = lean_ctor_get(v_snd_378_, 1);
lean_inc(v_snd_393_);
v_val_394_ = lean_ctor_get(v_a_392_, 0);
v_isSharedCheck_462_ = !lean_is_exclusive(v_a_392_);
if (v_isSharedCheck_462_ == 0)
{
v___x_396_ = v_a_392_;
v_isShared_397_ = v_isSharedCheck_462_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_val_394_);
lean_dec(v_a_392_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_462_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v_fst_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_460_; 
v_fst_398_ = lean_ctor_get(v_snd_378_, 0);
v_isSharedCheck_460_ = !lean_is_exclusive(v_snd_378_);
if (v_isSharedCheck_460_ == 0)
{
lean_object* v_unused_461_; 
v_unused_461_ = lean_ctor_get(v_snd_378_, 1);
lean_dec(v_unused_461_);
v___x_400_ = v_snd_378_;
v_isShared_401_ = v_isSharedCheck_460_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_fst_398_);
lean_dec(v_snd_378_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_460_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v_fst_402_; lean_object* v_snd_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_459_; 
v_fst_402_ = lean_ctor_get(v_snd_393_, 0);
v_snd_403_ = lean_ctor_get(v_snd_393_, 1);
v_isSharedCheck_459_ = !lean_is_exclusive(v_snd_393_);
if (v_isSharedCheck_459_ == 0)
{
v___x_405_ = v_snd_393_;
v_isShared_406_ = v_isSharedCheck_459_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_snd_403_);
lean_inc(v_fst_402_);
lean_dec(v_snd_393_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_459_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v_decl_408_; 
if (lean_obj_tag(v_val_394_) == 0)
{
lean_object* v_fvarId_423_; lean_object* v_userName_424_; lean_object* v_type_425_; uint8_t v_bi_426_; uint8_t v_kind_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_437_; 
v_fvarId_423_ = lean_ctor_get(v_val_394_, 1);
v_userName_424_ = lean_ctor_get(v_val_394_, 2);
v_type_425_ = lean_ctor_get(v_val_394_, 3);
v_bi_426_ = lean_ctor_get_uint8(v_val_394_, sizeof(void*)*4);
v_kind_427_ = lean_ctor_get_uint8(v_val_394_, sizeof(void*)*4 + 1);
v_isSharedCheck_437_ = !lean_is_exclusive(v_val_394_);
if (v_isSharedCheck_437_ == 0)
{
lean_object* v_unused_438_; 
v_unused_438_ = lean_ctor_get(v_val_394_, 0);
lean_dec(v_unused_438_);
v___x_429_ = v_val_394_;
v_isShared_430_ = v_isSharedCheck_437_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_type_425_);
lean_inc(v_userName_424_);
lean_inc(v_fvarId_423_);
lean_dec(v_val_394_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_437_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v___y_431_; uint8_t v___y_432_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_425_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
v___y_431_ = _res.v0;
v___y_432_ = _res.v1;
}
if (v___y_432_ == 0)
{
lean_object* v___x_434_; 
lean_inc(v_snd_403_);
if (v_isShared_430_ == 0)
{
lean_ctor_set(v___x_429_, 3, v___y_431_);
lean_ctor_set(v___x_429_, 0, v_snd_403_);
v___x_434_ = v___x_429_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_snd_403_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_fvarId_423_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v_userName_424_);
lean_ctor_set(v_reuseFailAlloc_435_, 3, v___y_431_);
lean_ctor_set_uint8(v_reuseFailAlloc_435_, sizeof(void*)*4, v_bi_426_);
lean_ctor_set_uint8(v_reuseFailAlloc_435_, sizeof(void*)*4 + 1, v_kind_427_);
v___x_434_ = v_reuseFailAlloc_435_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
v_decl_408_ = v___x_434_;
goto v___jp_407_;
}
}
else
{
uint8_t v_tag_436_; 
lean_del_object(v___x_429_);
lean_dec(v_userName_424_);
lean_dec(v_fvarId_423_);
lean_del_object(v___x_405_);
lean_dec(v_snd_403_);
lean_dec(v_fst_402_);
lean_del_object(v___x_400_);
lean_dec(v_fst_398_);
lean_del_object(v___x_396_);
lean_del_object(v___x_380_);
v_tag_436_ = 1;
struct lean_results_1 _res = {v___y_431_, v_tag_436_};
return _res;
}
}
}
else
{
lean_object* v_fvarId_439_; lean_object* v_userName_440_; lean_object* v_type_441_; lean_object* v_value_442_; uint8_t v_nondep_443_; uint8_t v_kind_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_457_; 
v_fvarId_439_ = lean_ctor_get(v_val_394_, 1);
v_userName_440_ = lean_ctor_get(v_val_394_, 2);
v_type_441_ = lean_ctor_get(v_val_394_, 3);
v_value_442_ = lean_ctor_get(v_val_394_, 4);
v_nondep_443_ = lean_ctor_get_uint8(v_val_394_, sizeof(void*)*5);
v_kind_444_ = lean_ctor_get_uint8(v_val_394_, sizeof(void*)*5 + 1);
v_isSharedCheck_457_ = !lean_is_exclusive(v_val_394_);
if (v_isSharedCheck_457_ == 0)
{
lean_object* v_unused_458_; 
v_unused_458_ = lean_ctor_get(v_val_394_, 0);
lean_dec(v_unused_458_);
v___x_446_ = v_val_394_;
v_isShared_447_ = v_isSharedCheck_457_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_value_442_);
lean_inc(v_type_441_);
lean_inc(v_userName_440_);
lean_inc(v_fvarId_439_);
lean_dec(v_val_394_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_457_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___y_448_; uint8_t v___y_449_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_441_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
if (v___y_449_ == 0)
{
lean_object* v___y_450_; uint8_t v___y_451_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_value_442_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
lean_object* v___x_453_; 
lean_inc(v_snd_403_);
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 4, v___y_450_);
lean_ctor_set(v___x_446_, 3, v___y_448_);
lean_ctor_set(v___x_446_, 0, v_snd_403_);
v___x_453_ = v___x_446_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_snd_403_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v_fvarId_439_);
lean_ctor_set(v_reuseFailAlloc_454_, 2, v_userName_440_);
lean_ctor_set(v_reuseFailAlloc_454_, 3, v___y_448_);
lean_ctor_set(v_reuseFailAlloc_454_, 4, v___y_450_);
lean_ctor_set_uint8(v_reuseFailAlloc_454_, sizeof(void*)*5, v_nondep_443_);
lean_ctor_set_uint8(v_reuseFailAlloc_454_, sizeof(void*)*5 + 1, v_kind_444_);
v___x_453_ = v_reuseFailAlloc_454_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
v_decl_408_ = v___x_453_;
goto v___jp_407_;
}
}
else
{
uint8_t v_tag_455_; 
lean_dec(v___y_448_);
lean_del_object(v___x_446_);
lean_dec(v_userName_440_);
lean_dec(v_fvarId_439_);
lean_del_object(v___x_405_);
lean_dec(v_snd_403_);
lean_dec(v_fst_402_);
lean_del_object(v___x_400_);
lean_dec(v_fst_398_);
lean_del_object(v___x_396_);
lean_del_object(v___x_380_);
v_tag_455_ = 1;
struct lean_results_1 _res = {v___y_450_, v_tag_455_};
return _res;
}
}
else
{
uint8_t v_tag_456_; 
lean_del_object(v___x_446_);
lean_dec_ref(v_value_442_);
lean_dec(v_userName_440_);
lean_dec(v_fvarId_439_);
lean_del_object(v___x_405_);
lean_dec(v_snd_403_);
lean_dec(v_fst_402_);
lean_del_object(v___x_400_);
lean_dec(v_fst_398_);
lean_del_object(v___x_396_);
lean_del_object(v___x_380_);
v_tag_456_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_456_};
return _res;
}
}
}
v___jp_407_:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_412_; 
v___x_409_ = lean_unsigned_to_nat(1u);
v___x_410_ = lean_nat_add(v_snd_403_, v___x_409_);
lean_dec(v_snd_403_);
lean_inc_ref(v_decl_408_);
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 0, v_decl_408_);
v___x_412_ = v___x_396_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_decl_408_);
v___x_412_ = v_reuseFailAlloc_422_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_417_; 
v___x_413_ = l_Lean_PersistentArray_push___redArg(v_fst_402_, v___x_412_);
v___x_414_ = l_Lean_LocalDecl_fvarId(v_decl_408_);
v___x_415_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0___redArg(v_fst_398_, v___x_414_, v_decl_408_);
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 1, v___x_410_);
lean_ctor_set(v___x_405_, 0, v___x_413_);
v___x_417_ = v___x_405_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_421_, 1, v___x_410_);
v___x_417_ = v_reuseFailAlloc_421_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
lean_object* v___x_419_; 
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 1, v___x_417_);
lean_ctor_set(v___x_400_, 0, v___x_415_);
v___x_419_ = v___x_400_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v___x_415_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v___x_417_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
v_a_384_ = v___x_419_;
goto v___jp_383_;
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
v_a_384_ = v_snd_378_;
goto v___jp_383_;
}
v___jp_383_:
{
lean_object* v___x_386_; 
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 1, v_a_384_);
lean_ctor_set(v___x_380_, 0, v___x_382_);
v___x_386_ = v___x_380_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_382_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_a_384_);
v___x_386_ = v_reuseFailAlloc_391_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
size_t v___x_387_; size_t v___x_388_; 
v___x_387_ = ((size_t)1ULL);
v___x_388_ = lean_usize_add(v_i_367_, v___x_387_);
v_i_367_ = v___x_388_;
v_b_368_ = v___x_386_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6_spec__8___boxed(lean_object* v_as_465_, lean_object* v_sz_466_, lean_object* v_i_467_, lean_object* v_b_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
size_t v_sz_boxed_476_; size_t v_i_boxed_477_; lean_object* v_res_478_; 
v_sz_boxed_476_ = lean_unbox_usize(v_sz_466_);
lean_dec(v_sz_466_);
v_i_boxed_477_ = lean_unbox_usize(v_i_467_);
lean_dec(v_i_467_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6_spec__8(v_as_465_, v_sz_boxed_476_, v_i_boxed_477_, v_b_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
lean_dec_ref(v_as_465_);
return v_res_478_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6(lean_object* v_as_479_, size_t v_sz_480_, size_t v_i_481_, lean_object* v_b_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
uint8_t v___x_490_; 
v___x_490_ = lean_usize_dec_lt(v_i_481_, v_sz_480_);
if (v___x_490_ == 0)
{
uint8_t v_tag_491_; 
v_tag_491_ = 0;
struct lean_results_1 _res = {v_b_482_, v_tag_491_};
return _res;
}
else
{
lean_object* v_snd_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_577_; 
v_snd_492_ = lean_ctor_get(v_b_482_, 1);
v_isSharedCheck_577_ = !lean_is_exclusive(v_b_482_);
if (v_isSharedCheck_577_ == 0)
{
lean_object* v_unused_578_; 
v_unused_578_ = lean_ctor_get(v_b_482_, 0);
lean_dec(v_unused_578_);
v___x_494_ = v_b_482_;
v_isShared_495_ = v_isSharedCheck_577_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_snd_492_);
lean_dec(v_b_482_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_577_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v___x_496_; lean_object* v_a_498_; lean_object* v_a_506_; 
v___x_496_ = lean_box(0);
v_a_506_ = lean_array_uget(v_as_479_, v_i_481_);
if (!lean_is_scalar(v_a_506_))
{
lean_object* v_snd_507_; lean_object* v_val_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_576_; 
v_snd_507_ = lean_ctor_get(v_snd_492_, 1);
lean_inc(v_snd_507_);
v_val_508_ = lean_ctor_get(v_a_506_, 0);
v_isSharedCheck_576_ = !lean_is_exclusive(v_a_506_);
if (v_isSharedCheck_576_ == 0)
{
v___x_510_ = v_a_506_;
v_isShared_511_ = v_isSharedCheck_576_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_val_508_);
lean_dec(v_a_506_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_576_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v_fst_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_574_; 
v_fst_512_ = lean_ctor_get(v_snd_492_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v_snd_492_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; 
v_unused_575_ = lean_ctor_get(v_snd_492_, 1);
lean_dec(v_unused_575_);
v___x_514_ = v_snd_492_;
v_isShared_515_ = v_isSharedCheck_574_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_fst_512_);
lean_dec(v_snd_492_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_574_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v_fst_516_; lean_object* v_snd_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_573_; 
v_fst_516_ = lean_ctor_get(v_snd_507_, 0);
v_snd_517_ = lean_ctor_get(v_snd_507_, 1);
v_isSharedCheck_573_ = !lean_is_exclusive(v_snd_507_);
if (v_isSharedCheck_573_ == 0)
{
v___x_519_ = v_snd_507_;
v_isShared_520_ = v_isSharedCheck_573_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_snd_517_);
lean_inc(v_fst_516_);
lean_dec(v_snd_507_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_573_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v_decl_522_; 
if (lean_obj_tag(v_val_508_) == 0)
{
lean_object* v_fvarId_537_; lean_object* v_userName_538_; lean_object* v_type_539_; uint8_t v_bi_540_; uint8_t v_kind_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_551_; 
v_fvarId_537_ = lean_ctor_get(v_val_508_, 1);
v_userName_538_ = lean_ctor_get(v_val_508_, 2);
v_type_539_ = lean_ctor_get(v_val_508_, 3);
v_bi_540_ = lean_ctor_get_uint8(v_val_508_, sizeof(void*)*4);
v_kind_541_ = lean_ctor_get_uint8(v_val_508_, sizeof(void*)*4 + 1);
v_isSharedCheck_551_ = !lean_is_exclusive(v_val_508_);
if (v_isSharedCheck_551_ == 0)
{
lean_object* v_unused_552_; 
v_unused_552_ = lean_ctor_get(v_val_508_, 0);
lean_dec(v_unused_552_);
v___x_543_ = v_val_508_;
v_isShared_544_ = v_isSharedCheck_551_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_type_539_);
lean_inc(v_userName_538_);
lean_inc(v_fvarId_537_);
lean_dec(v_val_508_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_551_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___y_545_; uint8_t v___y_546_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_539_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
v___y_545_ = _res.v0;
v___y_546_ = _res.v1;
}
if (v___y_546_ == 0)
{
lean_object* v___x_548_; 
lean_inc(v_snd_517_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 3, v___y_545_);
lean_ctor_set(v___x_543_, 0, v_snd_517_);
v___x_548_ = v___x_543_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_snd_517_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_fvarId_537_);
lean_ctor_set(v_reuseFailAlloc_549_, 2, v_userName_538_);
lean_ctor_set(v_reuseFailAlloc_549_, 3, v___y_545_);
lean_ctor_set_uint8(v_reuseFailAlloc_549_, sizeof(void*)*4, v_bi_540_);
lean_ctor_set_uint8(v_reuseFailAlloc_549_, sizeof(void*)*4 + 1, v_kind_541_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
v_decl_522_ = v___x_548_;
goto v___jp_521_;
}
}
else
{
uint8_t v_tag_550_; 
lean_del_object(v___x_543_);
lean_dec(v_userName_538_);
lean_dec(v_fvarId_537_);
lean_del_object(v___x_519_);
lean_dec(v_snd_517_);
lean_dec(v_fst_516_);
lean_del_object(v___x_514_);
lean_dec(v_fst_512_);
lean_del_object(v___x_510_);
lean_del_object(v___x_494_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_545_, v_tag_550_};
return _res;
}
}
}
else
{
lean_object* v_fvarId_553_; lean_object* v_userName_554_; lean_object* v_type_555_; lean_object* v_value_556_; uint8_t v_nondep_557_; uint8_t v_kind_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_571_; 
v_fvarId_553_ = lean_ctor_get(v_val_508_, 1);
v_userName_554_ = lean_ctor_get(v_val_508_, 2);
v_type_555_ = lean_ctor_get(v_val_508_, 3);
v_value_556_ = lean_ctor_get(v_val_508_, 4);
v_nondep_557_ = lean_ctor_get_uint8(v_val_508_, sizeof(void*)*5);
v_kind_558_ = lean_ctor_get_uint8(v_val_508_, sizeof(void*)*5 + 1);
v_isSharedCheck_571_ = !lean_is_exclusive(v_val_508_);
if (v_isSharedCheck_571_ == 0)
{
lean_object* v_unused_572_; 
v_unused_572_ = lean_ctor_get(v_val_508_, 0);
lean_dec(v_unused_572_);
v___x_560_ = v_val_508_;
v_isShared_561_ = v_isSharedCheck_571_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_value_556_);
lean_inc(v_type_555_);
lean_inc(v_userName_554_);
lean_inc(v_fvarId_553_);
lean_dec(v_val_508_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_571_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v___y_562_; uint8_t v___y_563_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_555_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
v___y_562_ = _res.v0;
v___y_563_ = _res.v1;
}
if (v___y_563_ == 0)
{
lean_object* v___y_564_; uint8_t v___y_565_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_value_556_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
v___y_564_ = _res.v0;
v___y_565_ = _res.v1;
}
if (v___y_565_ == 0)
{
lean_object* v___x_567_; 
lean_inc(v_snd_517_);
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 4, v___y_564_);
lean_ctor_set(v___x_560_, 3, v___y_562_);
lean_ctor_set(v___x_560_, 0, v_snd_517_);
v___x_567_ = v___x_560_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_snd_517_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v_fvarId_553_);
lean_ctor_set(v_reuseFailAlloc_568_, 2, v_userName_554_);
lean_ctor_set(v_reuseFailAlloc_568_, 3, v___y_562_);
lean_ctor_set(v_reuseFailAlloc_568_, 4, v___y_564_);
lean_ctor_set_uint8(v_reuseFailAlloc_568_, sizeof(void*)*5, v_nondep_557_);
lean_ctor_set_uint8(v_reuseFailAlloc_568_, sizeof(void*)*5 + 1, v_kind_558_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
v_decl_522_ = v___x_567_;
goto v___jp_521_;
}
}
else
{
uint8_t v_tag_569_; 
lean_dec(v___y_562_);
lean_del_object(v___x_560_);
lean_dec(v_userName_554_);
lean_dec(v_fvarId_553_);
lean_del_object(v___x_519_);
lean_dec(v_snd_517_);
lean_dec(v_fst_516_);
lean_del_object(v___x_514_);
lean_dec(v_fst_512_);
lean_del_object(v___x_510_);
lean_del_object(v___x_494_);
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_564_, v_tag_569_};
return _res;
}
}
else
{
uint8_t v_tag_570_; 
lean_del_object(v___x_560_);
lean_dec_ref(v_value_556_);
lean_dec(v_userName_554_);
lean_dec(v_fvarId_553_);
lean_del_object(v___x_519_);
lean_dec(v_snd_517_);
lean_dec(v_fst_516_);
lean_del_object(v___x_514_);
lean_dec(v_fst_512_);
lean_del_object(v___x_510_);
lean_del_object(v___x_494_);
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_562_, v_tag_570_};
return _res;
}
}
}
v___jp_521_:
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_523_ = lean_unsigned_to_nat(1u);
v___x_524_ = lean_nat_add(v_snd_517_, v___x_523_);
lean_dec(v_snd_517_);
lean_inc_ref(v_decl_522_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v_decl_522_);
v___x_526_ = v___x_510_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_decl_522_);
v___x_526_ = v_reuseFailAlloc_536_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_531_; 
v___x_527_ = l_Lean_PersistentArray_push___redArg(v_fst_516_, v___x_526_);
v___x_528_ = l_Lean_LocalDecl_fvarId(v_decl_522_);
v___x_529_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0___redArg(v_fst_512_, v___x_528_, v_decl_522_);
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 1, v___x_524_);
lean_ctor_set(v___x_519_, 0, v___x_527_);
v___x_531_ = v___x_519_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v___x_524_);
v___x_531_ = v_reuseFailAlloc_535_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
lean_object* v___x_533_; 
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 1, v___x_531_);
lean_ctor_set(v___x_514_, 0, v___x_529_);
v___x_533_ = v___x_514_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_529_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v___x_531_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
v_a_498_ = v___x_533_;
goto v___jp_497_;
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
v_a_498_ = v_snd_492_;
goto v___jp_497_;
}
v___jp_497_:
{
lean_object* v___x_500_; 
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 1, v_a_498_);
lean_ctor_set(v___x_494_, 0, v___x_496_);
v___x_500_ = v___x_494_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v___x_496_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_a_498_);
v___x_500_ = v_reuseFailAlloc_505_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
size_t v___x_501_; size_t v___x_502_; 
v___x_501_ = ((size_t)1ULL);
v___x_502_ = lean_usize_add(v_i_481_, v___x_501_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6_spec__8(v_as_479_, v_sz_480_, v___x_502_, v___x_500_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6___boxed(lean_object* v_as_579_, lean_object* v_sz_580_, lean_object* v_i_581_, lean_object* v_b_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
size_t v_sz_boxed_590_; size_t v_i_boxed_591_; lean_object* v_res_592_; 
v_sz_boxed_590_ = lean_unbox_usize(v_sz_580_);
lean_dec(v_sz_580_);
v_i_boxed_591_ = lean_unbox_usize(v_i_581_);
lean_dec(v_i_581_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6(v_as_579_, v_sz_boxed_590_, v_i_boxed_591_, v_b_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec_ref(v_as_579_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2(lean_object* v_init_593_, lean_object* v_n_594_, lean_object* v_b_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_){
_start:
{
if (lean_ptr_tag(v_n_594_) == 0)
{
lean_object* v_cs_603_; lean_object* v___x_604_; lean_object* v___x_605_; size_t v_sz_606_; size_t v___x_607_; lean_object* v___y_608_; uint8_t v___y_609_; 
v_cs_603_ = lean_ctor_get(v_n_594_, 0);
v___x_604_ = lean_box(0);
v___x_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
lean_ctor_set(v___x_605_, 1, v_b_595_);
v_sz_606_ = lean_array_size(v_cs_603_);
v___x_607_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__5(v_init_593_, v_cs_603_, v_sz_606_, v___x_607_, v___x_605_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
v___y_608_ = _res.v0;
v___y_609_ = _res.v1;
}
if (v___y_609_ == 0)
{
lean_object* v_fst_610_; 
v_fst_610_ = lean_ctor_get(v___y_608_, 0);
if (!lean_is_scalar(v_fst_610_))
{
lean_object* v_val_614_; uint8_t v_tag_615_; 
lean_inc_ref(v_fst_610_);
lean_dec(v___y_608_);
v_val_614_ = lean_ctor_get(v_fst_610_, 0);
lean_inc(v_val_614_);
lean_dec_ref_known(v_fst_610_, 1);
v_tag_615_ = 0;
struct lean_results_1 _res = {v_val_614_, v_tag_615_};
return _res;
}
else
{
lean_object* v_snd_611_; lean_object* v___x_612_; uint8_t v_tag_613_; 
v_snd_611_ = lean_ctor_get(v___y_608_, 1);
lean_inc(v_snd_611_);
lean_dec(v___y_608_);
v___x_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_612_, 0, v_snd_611_);
v_tag_613_ = 0;
struct lean_results_1 _res = {v___x_612_, v_tag_613_};
return _res;
}
}
else
{
uint8_t v_tag_616_; 
v_tag_616_ = 1;
struct lean_results_1 _res = {v___y_608_, v_tag_616_};
return _res;
}
}
else
{
lean_object* v_vs_617_; lean_object* v___x_618_; lean_object* v___x_619_; size_t v_sz_620_; size_t v___x_621_; lean_object* v___y_622_; uint8_t v___y_623_; 
v_vs_617_ = lean_ctor_get(v_n_594_, 0);
v___x_618_ = lean_box(0);
v___x_619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
lean_ctor_set(v___x_619_, 1, v_b_595_);
v_sz_620_ = lean_array_size(v_vs_617_);
v___x_621_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__6(v_vs_617_, v_sz_620_, v___x_621_, v___x_619_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
if (v___y_623_ == 0)
{
lean_object* v_fst_624_; 
v_fst_624_ = lean_ctor_get(v___y_622_, 0);
if (!lean_is_scalar(v_fst_624_))
{
lean_object* v_val_628_; uint8_t v_tag_629_; 
lean_inc_ref(v_fst_624_);
lean_dec(v___y_622_);
v_val_628_ = lean_ctor_get(v_fst_624_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v_fst_624_, 1);
v_tag_629_ = 0;
struct lean_results_1 _res = {v_val_628_, v_tag_629_};
return _res;
}
else
{
lean_object* v_snd_625_; lean_object* v___x_626_; uint8_t v_tag_627_; 
v_snd_625_ = lean_ctor_get(v___y_622_, 1);
lean_inc(v_snd_625_);
lean_dec(v___y_622_);
v___x_626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_626_, 0, v_snd_625_);
v_tag_627_ = 0;
struct lean_results_1 _res = {v___x_626_, v_tag_627_};
return _res;
}
}
else
{
uint8_t v_tag_630_; 
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_622_, v_tag_630_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__5(lean_object* v_init_631_, lean_object* v_as_632_, size_t v_sz_633_, size_t v_i_634_, lean_object* v_b_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
uint8_t v___x_643_; 
v___x_643_ = lean_usize_dec_lt(v_i_634_, v_sz_633_);
if (v___x_643_ == 0)
{
uint8_t v_tag_644_; 
v_tag_644_ = 0;
struct lean_results_1 _res = {v_b_635_, v_tag_644_};
return _res;
}
else
{
lean_object* v_snd_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_667_; 
v_snd_645_ = lean_ctor_get(v_b_635_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v_b_635_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; 
v_unused_668_ = lean_ctor_get(v_b_635_, 0);
lean_dec(v_unused_668_);
v___x_647_ = v_b_635_;
v_isShared_648_ = v_isSharedCheck_667_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_snd_645_);
lean_dec(v_b_635_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_667_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_649_; lean_object* v_a_650_; lean_object* v___y_651_; uint8_t v___y_652_; 
v___x_649_ = lean_box(0);
v_a_650_ = lean_array_uget_borrowed(v_as_632_, v_i_634_);
lean_inc(v_snd_645_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2(v_init_631_, v_a_650_, v_snd_645_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_);
v___y_651_ = _res.v0;
v___y_652_ = _res.v1;
}
if (v___y_652_ == 0)
{
if (lean_obj_tag(v___y_651_) == 0)
{
lean_object* v___x_653_; lean_object* v___x_655_; 
v___x_653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_653_, 0, v___y_651_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 0, v___x_653_);
v___x_655_ = v___x_647_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_snd_645_);
v___x_655_ = v_reuseFailAlloc_657_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
uint8_t v_tag_656_; 
v_tag_656_ = 0;
struct lean_results_1 _res = {v___x_655_, v_tag_656_};
return _res;
}
}
else
{
lean_object* v_a_658_; lean_object* v___x_660_; 
lean_dec(v_snd_645_);
v_a_658_ = lean_ctor_get(v___y_651_, 0);
lean_inc(v_a_658_);
lean_dec_ref_known(v___y_651_, 1);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 1, v_a_658_);
lean_ctor_set(v___x_647_, 0, v___x_649_);
v___x_660_ = v___x_647_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_a_658_);
v___x_660_ = v_reuseFailAlloc_665_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
size_t v___x_661_; size_t v___x_662_; 
v___x_661_ = ((size_t)1ULL);
v___x_662_ = lean_usize_add(v_i_634_, v___x_661_);
v_i_634_ = v___x_662_;
v_b_635_ = v___x_660_;
goto _start;
}
}
}
else
{
uint8_t v_tag_666_; 
lean_del_object(v___x_647_);
lean_dec(v_snd_645_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_651_, v_tag_666_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__5___boxed(lean_object* v_init_669_, lean_object* v_as_670_, lean_object* v_sz_671_, lean_object* v_i_672_, lean_object* v_b_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
size_t v_sz_boxed_681_; size_t v_i_boxed_682_; lean_object* v_res_683_; 
v_sz_boxed_681_ = lean_unbox_usize(v_sz_671_);
lean_dec(v_sz_671_);
v_i_boxed_682_ = lean_unbox_usize(v_i_672_);
lean_dec(v_i_672_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2_spec__5(v_init_669_, v_as_670_, v_sz_boxed_681_, v_i_boxed_682_, v_b_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v_res_683_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_683_, 0, _res.v0);
}
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec_ref(v_as_670_);
lean_dec_ref(v_init_669_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2___boxed(lean_object* v_init_684_, lean_object* v_n_685_, lean_object* v_b_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2(v_init_684_, v_n_685_, v_b_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec_ref(v_n_685_);
lean_dec_ref(v_init_684_);
return v_res_694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3_spec__8(lean_object* v_as_695_, size_t v_sz_696_, size_t v_i_697_, lean_object* v_b_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_){
_start:
{
uint8_t v___x_706_; 
v___x_706_ = lean_usize_dec_lt(v_i_697_, v_sz_696_);
if (v___x_706_ == 0)
{
uint8_t v_tag_707_; 
v_tag_707_ = 0;
struct lean_results_1 _res = {v_b_698_, v_tag_707_};
return _res;
}
else
{
lean_object* v_snd_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_793_; 
v_snd_708_ = lean_ctor_get(v_b_698_, 1);
v_isSharedCheck_793_ = !lean_is_exclusive(v_b_698_);
if (v_isSharedCheck_793_ == 0)
{
lean_object* v_unused_794_; 
v_unused_794_ = lean_ctor_get(v_b_698_, 0);
lean_dec(v_unused_794_);
v___x_710_ = v_b_698_;
v_isShared_711_ = v_isSharedCheck_793_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_snd_708_);
lean_dec(v_b_698_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_793_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v_a_714_; lean_object* v_a_722_; 
v___x_712_ = lean_box(0);
v_a_722_ = lean_array_uget(v_as_695_, v_i_697_);
if (!lean_is_scalar(v_a_722_))
{
lean_object* v_snd_723_; lean_object* v_val_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_792_; 
v_snd_723_ = lean_ctor_get(v_snd_708_, 1);
lean_inc(v_snd_723_);
v_val_724_ = lean_ctor_get(v_a_722_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v_a_722_);
if (v_isSharedCheck_792_ == 0)
{
v___x_726_ = v_a_722_;
v_isShared_727_ = v_isSharedCheck_792_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_val_724_);
lean_dec(v_a_722_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_792_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v_fst_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_790_; 
v_fst_728_ = lean_ctor_get(v_snd_708_, 0);
v_isSharedCheck_790_ = !lean_is_exclusive(v_snd_708_);
if (v_isSharedCheck_790_ == 0)
{
lean_object* v_unused_791_; 
v_unused_791_ = lean_ctor_get(v_snd_708_, 1);
lean_dec(v_unused_791_);
v___x_730_ = v_snd_708_;
v_isShared_731_ = v_isSharedCheck_790_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_fst_728_);
lean_dec(v_snd_708_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_790_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v_fst_732_; lean_object* v_snd_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_789_; 
v_fst_732_ = lean_ctor_get(v_snd_723_, 0);
v_snd_733_ = lean_ctor_get(v_snd_723_, 1);
v_isSharedCheck_789_ = !lean_is_exclusive(v_snd_723_);
if (v_isSharedCheck_789_ == 0)
{
v___x_735_ = v_snd_723_;
v_isShared_736_ = v_isSharedCheck_789_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_snd_733_);
lean_inc(v_fst_732_);
lean_dec(v_snd_723_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_789_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v_decl_738_; 
if (lean_obj_tag(v_val_724_) == 0)
{
lean_object* v_fvarId_753_; lean_object* v_userName_754_; lean_object* v_type_755_; uint8_t v_bi_756_; uint8_t v_kind_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_767_; 
v_fvarId_753_ = lean_ctor_get(v_val_724_, 1);
v_userName_754_ = lean_ctor_get(v_val_724_, 2);
v_type_755_ = lean_ctor_get(v_val_724_, 3);
v_bi_756_ = lean_ctor_get_uint8(v_val_724_, sizeof(void*)*4);
v_kind_757_ = lean_ctor_get_uint8(v_val_724_, sizeof(void*)*4 + 1);
v_isSharedCheck_767_ = !lean_is_exclusive(v_val_724_);
if (v_isSharedCheck_767_ == 0)
{
lean_object* v_unused_768_; 
v_unused_768_ = lean_ctor_get(v_val_724_, 0);
lean_dec(v_unused_768_);
v___x_759_ = v_val_724_;
v_isShared_760_ = v_isSharedCheck_767_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_type_755_);
lean_inc(v_userName_754_);
lean_inc(v_fvarId_753_);
lean_dec(v_val_724_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_767_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___y_761_; uint8_t v___y_762_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_755_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
if (v___y_762_ == 0)
{
lean_object* v___x_764_; 
lean_inc(v_snd_733_);
if (v_isShared_760_ == 0)
{
lean_ctor_set(v___x_759_, 3, v___y_761_);
lean_ctor_set(v___x_759_, 0, v_snd_733_);
v___x_764_ = v___x_759_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v_snd_733_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_fvarId_753_);
lean_ctor_set(v_reuseFailAlloc_765_, 2, v_userName_754_);
lean_ctor_set(v_reuseFailAlloc_765_, 3, v___y_761_);
lean_ctor_set_uint8(v_reuseFailAlloc_765_, sizeof(void*)*4, v_bi_756_);
lean_ctor_set_uint8(v_reuseFailAlloc_765_, sizeof(void*)*4 + 1, v_kind_757_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
v_decl_738_ = v___x_764_;
goto v___jp_737_;
}
}
else
{
uint8_t v_tag_766_; 
lean_del_object(v___x_759_);
lean_dec(v_userName_754_);
lean_dec(v_fvarId_753_);
lean_del_object(v___x_735_);
lean_dec(v_snd_733_);
lean_dec(v_fst_732_);
lean_del_object(v___x_730_);
lean_dec(v_fst_728_);
lean_del_object(v___x_726_);
lean_del_object(v___x_710_);
v_tag_766_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_766_};
return _res;
}
}
}
else
{
lean_object* v_fvarId_769_; lean_object* v_userName_770_; lean_object* v_type_771_; lean_object* v_value_772_; uint8_t v_nondep_773_; uint8_t v_kind_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_787_; 
v_fvarId_769_ = lean_ctor_get(v_val_724_, 1);
v_userName_770_ = lean_ctor_get(v_val_724_, 2);
v_type_771_ = lean_ctor_get(v_val_724_, 3);
v_value_772_ = lean_ctor_get(v_val_724_, 4);
v_nondep_773_ = lean_ctor_get_uint8(v_val_724_, sizeof(void*)*5);
v_kind_774_ = lean_ctor_get_uint8(v_val_724_, sizeof(void*)*5 + 1);
v_isSharedCheck_787_ = !lean_is_exclusive(v_val_724_);
if (v_isSharedCheck_787_ == 0)
{
lean_object* v_unused_788_; 
v_unused_788_ = lean_ctor_get(v_val_724_, 0);
lean_dec(v_unused_788_);
v___x_776_ = v_val_724_;
v_isShared_777_ = v_isSharedCheck_787_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_value_772_);
lean_inc(v_type_771_);
lean_inc(v_userName_770_);
lean_inc(v_fvarId_769_);
lean_dec(v_val_724_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_787_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___y_778_; uint8_t v___y_779_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_771_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
lean_object* v___y_780_; uint8_t v___y_781_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_value_772_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
if (v___y_781_ == 0)
{
lean_object* v___x_783_; 
lean_inc(v_snd_733_);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 4, v___y_780_);
lean_ctor_set(v___x_776_, 3, v___y_778_);
lean_ctor_set(v___x_776_, 0, v_snd_733_);
v___x_783_ = v___x_776_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_snd_733_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_fvarId_769_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v_userName_770_);
lean_ctor_set(v_reuseFailAlloc_784_, 3, v___y_778_);
lean_ctor_set(v_reuseFailAlloc_784_, 4, v___y_780_);
lean_ctor_set_uint8(v_reuseFailAlloc_784_, sizeof(void*)*5, v_nondep_773_);
lean_ctor_set_uint8(v_reuseFailAlloc_784_, sizeof(void*)*5 + 1, v_kind_774_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
v_decl_738_ = v___x_783_;
goto v___jp_737_;
}
}
else
{
uint8_t v_tag_785_; 
lean_dec(v___y_778_);
lean_del_object(v___x_776_);
lean_dec(v_userName_770_);
lean_dec(v_fvarId_769_);
lean_del_object(v___x_735_);
lean_dec(v_snd_733_);
lean_dec(v_fst_732_);
lean_del_object(v___x_730_);
lean_dec(v_fst_728_);
lean_del_object(v___x_726_);
lean_del_object(v___x_710_);
v_tag_785_ = 1;
struct lean_results_1 _res = {v___y_780_, v_tag_785_};
return _res;
}
}
else
{
uint8_t v_tag_786_; 
lean_del_object(v___x_776_);
lean_dec_ref(v_value_772_);
lean_dec(v_userName_770_);
lean_dec(v_fvarId_769_);
lean_del_object(v___x_735_);
lean_dec(v_snd_733_);
lean_dec(v_fst_732_);
lean_del_object(v___x_730_);
lean_dec(v_fst_728_);
lean_del_object(v___x_726_);
lean_del_object(v___x_710_);
v_tag_786_ = 1;
struct lean_results_1 _res = {v___y_778_, v_tag_786_};
return _res;
}
}
}
v___jp_737_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_742_; 
v___x_739_ = lean_unsigned_to_nat(1u);
v___x_740_ = lean_nat_add(v_snd_733_, v___x_739_);
lean_dec(v_snd_733_);
lean_inc_ref(v_decl_738_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v_decl_738_);
v___x_742_ = v___x_726_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_decl_738_);
v___x_742_ = v_reuseFailAlloc_752_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_743_ = l_Lean_PersistentArray_push___redArg(v_fst_732_, v___x_742_);
v___x_744_ = l_Lean_LocalDecl_fvarId(v_decl_738_);
v___x_745_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0___redArg(v_fst_728_, v___x_744_, v_decl_738_);
if (v_isShared_736_ == 0)
{
lean_ctor_set(v___x_735_, 1, v___x_740_);
lean_ctor_set(v___x_735_, 0, v___x_743_);
v___x_747_ = v___x_735_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v___x_740_);
v___x_747_ = v_reuseFailAlloc_751_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v___x_749_; 
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_747_);
lean_ctor_set(v___x_730_, 0, v___x_745_);
v___x_749_ = v___x_730_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v___x_747_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
v_a_714_ = v___x_749_;
goto v___jp_713_;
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
v_a_714_ = v_snd_708_;
goto v___jp_713_;
}
v___jp_713_:
{
lean_object* v___x_716_; 
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 1, v_a_714_);
lean_ctor_set(v___x_710_, 0, v___x_712_);
v___x_716_ = v___x_710_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v___x_712_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v_a_714_);
v___x_716_ = v_reuseFailAlloc_721_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
size_t v___x_717_; size_t v___x_718_; 
v___x_717_ = ((size_t)1ULL);
v___x_718_ = lean_usize_add(v_i_697_, v___x_717_);
v_i_697_ = v___x_718_;
v_b_698_ = v___x_716_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3_spec__8___boxed(lean_object* v_as_795_, lean_object* v_sz_796_, lean_object* v_i_797_, lean_object* v_b_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
size_t v_sz_boxed_806_; size_t v_i_boxed_807_; lean_object* v_res_808_; 
v_sz_boxed_806_ = lean_unbox_usize(v_sz_796_);
lean_dec(v_sz_796_);
v_i_boxed_807_ = lean_unbox_usize(v_i_797_);
lean_dec(v_i_797_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3_spec__8(v_as_795_, v_sz_boxed_806_, v_i_boxed_807_, v_b_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec(v___y_800_);
lean_dec_ref(v___y_799_);
lean_dec_ref(v_as_795_);
return v_res_808_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3(lean_object* v_as_809_, size_t v_sz_810_, size_t v_i_811_, lean_object* v_b_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
uint8_t v___x_820_; 
v___x_820_ = lean_usize_dec_lt(v_i_811_, v_sz_810_);
if (v___x_820_ == 0)
{
uint8_t v_tag_821_; 
v_tag_821_ = 0;
struct lean_results_1 _res = {v_b_812_, v_tag_821_};
return _res;
}
else
{
lean_object* v_snd_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_907_; 
v_snd_822_ = lean_ctor_get(v_b_812_, 1);
v_isSharedCheck_907_ = !lean_is_exclusive(v_b_812_);
if (v_isSharedCheck_907_ == 0)
{
lean_object* v_unused_908_; 
v_unused_908_ = lean_ctor_get(v_b_812_, 0);
lean_dec(v_unused_908_);
v___x_824_ = v_b_812_;
v_isShared_825_ = v_isSharedCheck_907_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_snd_822_);
lean_dec(v_b_812_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_907_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v___x_826_; lean_object* v_a_828_; lean_object* v_a_836_; 
v___x_826_ = lean_box(0);
v_a_836_ = lean_array_uget(v_as_809_, v_i_811_);
if (!lean_is_scalar(v_a_836_))
{
lean_object* v_snd_837_; lean_object* v_val_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_906_; 
v_snd_837_ = lean_ctor_get(v_snd_822_, 1);
lean_inc(v_snd_837_);
v_val_838_ = lean_ctor_get(v_a_836_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v_a_836_);
if (v_isSharedCheck_906_ == 0)
{
v___x_840_ = v_a_836_;
v_isShared_841_ = v_isSharedCheck_906_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_val_838_);
lean_dec(v_a_836_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_906_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v_fst_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_904_; 
v_fst_842_ = lean_ctor_get(v_snd_822_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v_snd_822_);
if (v_isSharedCheck_904_ == 0)
{
lean_object* v_unused_905_; 
v_unused_905_ = lean_ctor_get(v_snd_822_, 1);
lean_dec(v_unused_905_);
v___x_844_ = v_snd_822_;
v_isShared_845_ = v_isSharedCheck_904_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_fst_842_);
lean_dec(v_snd_822_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_904_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v_fst_846_; lean_object* v_snd_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_903_; 
v_fst_846_ = lean_ctor_get(v_snd_837_, 0);
v_snd_847_ = lean_ctor_get(v_snd_837_, 1);
v_isSharedCheck_903_ = !lean_is_exclusive(v_snd_837_);
if (v_isSharedCheck_903_ == 0)
{
v___x_849_ = v_snd_837_;
v_isShared_850_ = v_isSharedCheck_903_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_snd_847_);
lean_inc(v_fst_846_);
lean_dec(v_snd_837_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_903_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v_decl_852_; 
if (lean_obj_tag(v_val_838_) == 0)
{
lean_object* v_fvarId_867_; lean_object* v_userName_868_; lean_object* v_type_869_; uint8_t v_bi_870_; uint8_t v_kind_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_881_; 
v_fvarId_867_ = lean_ctor_get(v_val_838_, 1);
v_userName_868_ = lean_ctor_get(v_val_838_, 2);
v_type_869_ = lean_ctor_get(v_val_838_, 3);
v_bi_870_ = lean_ctor_get_uint8(v_val_838_, sizeof(void*)*4);
v_kind_871_ = lean_ctor_get_uint8(v_val_838_, sizeof(void*)*4 + 1);
v_isSharedCheck_881_ = !lean_is_exclusive(v_val_838_);
if (v_isSharedCheck_881_ == 0)
{
lean_object* v_unused_882_; 
v_unused_882_ = lean_ctor_get(v_val_838_, 0);
lean_dec(v_unused_882_);
v___x_873_ = v_val_838_;
v_isShared_874_ = v_isSharedCheck_881_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_type_869_);
lean_inc(v_userName_868_);
lean_inc(v_fvarId_867_);
lean_dec(v_val_838_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_881_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___y_875_; uint8_t v___y_876_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_869_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v___y_875_ = _res.v0;
v___y_876_ = _res.v1;
}
if (v___y_876_ == 0)
{
lean_object* v___x_878_; 
lean_inc(v_snd_847_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 3, v___y_875_);
lean_ctor_set(v___x_873_, 0, v_snd_847_);
v___x_878_ = v___x_873_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_snd_847_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_fvarId_867_);
lean_ctor_set(v_reuseFailAlloc_879_, 2, v_userName_868_);
lean_ctor_set(v_reuseFailAlloc_879_, 3, v___y_875_);
lean_ctor_set_uint8(v_reuseFailAlloc_879_, sizeof(void*)*4, v_bi_870_);
lean_ctor_set_uint8(v_reuseFailAlloc_879_, sizeof(void*)*4 + 1, v_kind_871_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
v_decl_852_ = v___x_878_;
goto v___jp_851_;
}
}
else
{
uint8_t v_tag_880_; 
lean_del_object(v___x_873_);
lean_dec(v_userName_868_);
lean_dec(v_fvarId_867_);
lean_del_object(v___x_849_);
lean_dec(v_snd_847_);
lean_dec(v_fst_846_);
lean_del_object(v___x_844_);
lean_dec(v_fst_842_);
lean_del_object(v___x_840_);
lean_del_object(v___x_824_);
v_tag_880_ = 1;
struct lean_results_1 _res = {v___y_875_, v_tag_880_};
return _res;
}
}
}
else
{
lean_object* v_fvarId_883_; lean_object* v_userName_884_; lean_object* v_type_885_; lean_object* v_value_886_; uint8_t v_nondep_887_; uint8_t v_kind_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_901_; 
v_fvarId_883_ = lean_ctor_get(v_val_838_, 1);
v_userName_884_ = lean_ctor_get(v_val_838_, 2);
v_type_885_ = lean_ctor_get(v_val_838_, 3);
v_value_886_ = lean_ctor_get(v_val_838_, 4);
v_nondep_887_ = lean_ctor_get_uint8(v_val_838_, sizeof(void*)*5);
v_kind_888_ = lean_ctor_get_uint8(v_val_838_, sizeof(void*)*5 + 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v_val_838_);
if (v_isSharedCheck_901_ == 0)
{
lean_object* v_unused_902_; 
v_unused_902_ = lean_ctor_get(v_val_838_, 0);
lean_dec(v_unused_902_);
v___x_890_ = v_val_838_;
v_isShared_891_ = v_isSharedCheck_901_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_value_886_);
lean_inc(v_type_885_);
lean_inc(v_userName_884_);
lean_inc(v_fvarId_883_);
lean_dec(v_val_838_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_901_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___y_892_; uint8_t v___y_893_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_885_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v___y_892_ = _res.v0;
v___y_893_ = _res.v1;
}
if (v___y_893_ == 0)
{
lean_object* v___y_894_; uint8_t v___y_895_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_value_886_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
if (v___y_895_ == 0)
{
lean_object* v___x_897_; 
lean_inc(v_snd_847_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 4, v___y_894_);
lean_ctor_set(v___x_890_, 3, v___y_892_);
lean_ctor_set(v___x_890_, 0, v_snd_847_);
v___x_897_ = v___x_890_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_snd_847_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v_fvarId_883_);
lean_ctor_set(v_reuseFailAlloc_898_, 2, v_userName_884_);
lean_ctor_set(v_reuseFailAlloc_898_, 3, v___y_892_);
lean_ctor_set(v_reuseFailAlloc_898_, 4, v___y_894_);
lean_ctor_set_uint8(v_reuseFailAlloc_898_, sizeof(void*)*5, v_nondep_887_);
lean_ctor_set_uint8(v_reuseFailAlloc_898_, sizeof(void*)*5 + 1, v_kind_888_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
v_decl_852_ = v___x_897_;
goto v___jp_851_;
}
}
else
{
uint8_t v_tag_899_; 
lean_dec(v___y_892_);
lean_del_object(v___x_890_);
lean_dec(v_userName_884_);
lean_dec(v_fvarId_883_);
lean_del_object(v___x_849_);
lean_dec(v_snd_847_);
lean_dec(v_fst_846_);
lean_del_object(v___x_844_);
lean_dec(v_fst_842_);
lean_del_object(v___x_840_);
lean_del_object(v___x_824_);
v_tag_899_ = 1;
struct lean_results_1 _res = {v___y_894_, v_tag_899_};
return _res;
}
}
else
{
uint8_t v_tag_900_; 
lean_del_object(v___x_890_);
lean_dec_ref(v_value_886_);
lean_dec(v_userName_884_);
lean_dec(v_fvarId_883_);
lean_del_object(v___x_849_);
lean_dec(v_snd_847_);
lean_dec(v_fst_846_);
lean_del_object(v___x_844_);
lean_dec(v_fst_842_);
lean_del_object(v___x_840_);
lean_del_object(v___x_824_);
v_tag_900_ = 1;
struct lean_results_1 _res = {v___y_892_, v_tag_900_};
return _res;
}
}
}
v___jp_851_:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_856_; 
v___x_853_ = lean_unsigned_to_nat(1u);
v___x_854_ = lean_nat_add(v_snd_847_, v___x_853_);
lean_dec(v_snd_847_);
lean_inc_ref(v_decl_852_);
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 0, v_decl_852_);
v___x_856_ = v___x_840_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_decl_852_);
v___x_856_ = v_reuseFailAlloc_866_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_861_; 
v___x_857_ = l_Lean_PersistentArray_push___redArg(v_fst_846_, v___x_856_);
v___x_858_ = l_Lean_LocalDecl_fvarId(v_decl_852_);
v___x_859_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0___redArg(v_fst_842_, v___x_858_, v_decl_852_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 1, v___x_854_);
lean_ctor_set(v___x_849_, 0, v___x_857_);
v___x_861_ = v___x_849_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v___x_857_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v___x_854_);
v___x_861_ = v_reuseFailAlloc_865_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
lean_object* v___x_863_; 
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 1, v___x_861_);
lean_ctor_set(v___x_844_, 0, v___x_859_);
v___x_863_ = v___x_844_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v___x_861_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
v_a_828_ = v___x_863_;
goto v___jp_827_;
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
v_a_828_ = v_snd_822_;
goto v___jp_827_;
}
v___jp_827_:
{
lean_object* v___x_830_; 
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 1, v_a_828_);
lean_ctor_set(v___x_824_, 0, v___x_826_);
v___x_830_ = v___x_824_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_a_828_);
v___x_830_ = v_reuseFailAlloc_835_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
size_t v___x_831_; size_t v___x_832_; 
v___x_831_ = ((size_t)1ULL);
v___x_832_ = lean_usize_add(v_i_811_, v___x_831_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3_spec__8(v_as_809_, v_sz_810_, v___x_832_, v___x_830_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3___boxed(lean_object* v_as_909_, lean_object* v_sz_910_, lean_object* v_i_911_, lean_object* v_b_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
size_t v_sz_boxed_920_; size_t v_i_boxed_921_; lean_object* v_res_922_; 
v_sz_boxed_920_ = lean_unbox_usize(v_sz_910_);
lean_dec(v_sz_910_);
v_i_boxed_921_ = lean_unbox_usize(v_i_911_);
lean_dec(v_i_911_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3(v_as_909_, v_sz_boxed_920_, v_i_boxed_921_, v_b_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_);
v_res_922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_922_, 0, _res.v0);
}
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec_ref(v_as_909_);
return v_res_922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1(lean_object* v_t_923_, lean_object* v_init_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
lean_object* v_root_932_; lean_object* v_tail_933_; lean_object* v___y_934_; uint8_t v___y_935_; 
v_root_932_ = lean_ctor_get(v_t_923_, 0);
v_tail_933_ = lean_ctor_get(v_t_923_, 1);
lean_inc_ref(v_init_924_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__2(v_init_924_, v_root_932_, v_init_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
v___y_934_ = _res.v0;
v___y_935_ = _res.v1;
}
lean_dec_ref(v_init_924_);
if (v___y_935_ == 0)
{
if (lean_obj_tag(v___y_934_) == 0)
{
lean_object* v_a_936_; uint8_t v_tag_937_; 
v_a_936_ = lean_ctor_get(v___y_934_, 0);
lean_inc(v_a_936_);
lean_dec_ref_known(v___y_934_, 1);
v_tag_937_ = 0;
struct lean_results_1 _res = {v_a_936_, v_tag_937_};
return _res;
}
else
{
lean_object* v_a_938_; lean_object* v___x_939_; lean_object* v___x_940_; size_t v_sz_941_; size_t v___x_942_; lean_object* v___y_943_; uint8_t v___y_944_; 
v_a_938_ = lean_ctor_get(v___y_934_, 0);
lean_inc(v_a_938_);
lean_dec_ref_known(v___y_934_, 1);
v___x_939_ = lean_box(0);
v___x_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
lean_ctor_set(v___x_940_, 1, v_a_938_);
v_sz_941_ = lean_array_size(v_tail_933_);
v___x_942_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1_spec__3(v_tail_933_, v_sz_941_, v___x_942_, v___x_940_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
if (v___y_944_ == 0)
{
lean_object* v_fst_945_; 
v_fst_945_ = lean_ctor_get(v___y_943_, 0);
if (!lean_is_scalar(v_fst_945_))
{
lean_object* v_val_948_; uint8_t v_tag_949_; 
lean_inc_ref(v_fst_945_);
lean_dec(v___y_943_);
v_val_948_ = lean_ctor_get(v_fst_945_, 0);
lean_inc(v_val_948_);
lean_dec_ref_known(v_fst_945_, 1);
v_tag_949_ = 0;
struct lean_results_1 _res = {v_val_948_, v_tag_949_};
return _res;
}
else
{
lean_object* v_snd_946_; uint8_t v_tag_947_; 
v_snd_946_ = lean_ctor_get(v___y_943_, 1);
lean_inc(v_snd_946_);
lean_dec(v___y_943_);
v_tag_947_ = 0;
struct lean_results_1 _res = {v_snd_946_, v_tag_947_};
return _res;
}
}
else
{
uint8_t v_tag_950_; 
v_tag_950_ = 1;
struct lean_results_1 _res = {v___y_943_, v_tag_950_};
return _res;
}
}
}
else
{
uint8_t v_tag_951_; 
v_tag_951_ = 1;
struct lean_results_1 _res = {v___y_934_, v_tag_951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1___boxed(lean_object* v_t_952_, lean_object* v_init_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v_res_961_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1(v_t_952_, v_init_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec(v___y_957_);
lean_dec_ref(v___y_956_);
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec_ref(v_t_952_);
return v_res_961_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__0(void){
_start:
{
lean_object* v___x_962_; 
v___x_962_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_962_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__1(void){
_start:
{
lean_object* v___x_963_; lean_object* v_fvarIdToDecl_964_; 
v___x_963_ = lean_obj_once(&l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__0, &l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__0_once, _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__0);
v_fvarIdToDecl_964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fvarIdToDecl_964_, 0, v___x_963_);
return v_fvarIdToDecl_964_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__2(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_965_ = lean_unsigned_to_nat(32u);
v___x_966_ = lean_mk_empty_array_with_capacity(v___x_965_);
v___x_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
return v___x_967_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__3(void){
_start:
{
size_t v___x_968_; lean_object* v_index_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v_decls_973_; 
v___x_968_ = ((size_t)5ULL);
v_index_969_ = lean_unsigned_to_nat(0u);
v___x_970_ = lean_unsigned_to_nat(32u);
v___x_971_ = lean_mk_empty_array_with_capacity(v___x_970_);
v___x_972_ = lean_obj_once(&l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__2, &l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__2_once, _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__2);
v_decls_973_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_decls_973_, 0, v___x_972_);
lean_ctor_set(v_decls_973_, 1, v___x_971_);
lean_ctor_set(v_decls_973_, 2, v_index_969_);
lean_ctor_set(v_decls_973_, 3, v_index_969_);
lean_ctor_set_usize(v_decls_973_, 4, v___x_968_);
return v_decls_973_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__4(void){
_start:
{
lean_object* v_index_974_; lean_object* v_decls_975_; lean_object* v___x_976_; 
v_index_974_ = lean_unsigned_to_nat(0u);
v_decls_975_ = lean_obj_once(&l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__3, &l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__3_once, _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__3);
v___x_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_976_, 0, v_decls_975_);
lean_ctor_set(v___x_976_, 1, v_index_974_);
return v___x_976_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__5(void){
_start:
{
lean_object* v___x_977_; lean_object* v_fvarIdToDecl_978_; lean_object* v___x_979_; 
v___x_977_ = lean_obj_once(&l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__4, &l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__4_once, _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__4);
v_fvarIdToDecl_978_ = lean_obj_once(&l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__1, &l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__1_once, _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__1);
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v_fvarIdToDecl_978_);
lean_ctor_set(v___x_979_, 1, v___x_977_);
return v___x_979_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx(lean_object* v_lctx_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
lean_object* v_decls_988_; lean_object* v_auxDeclToFullName_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1004_; 
v_decls_988_ = lean_ctor_get(v_lctx_980_, 1);
v_auxDeclToFullName_989_ = lean_ctor_get(v_lctx_980_, 2);
v_isSharedCheck_1004_ = !lean_is_exclusive(v_lctx_980_);
if (v_isSharedCheck_1004_ == 0)
{
lean_object* v_unused_1005_; 
v_unused_1005_ = lean_ctor_get(v_lctx_980_, 0);
lean_dec(v_unused_1005_);
v___x_991_ = v_lctx_980_;
v_isShared_992_ = v_isSharedCheck_1004_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_auxDeclToFullName_989_);
lean_inc(v_decls_988_);
lean_dec(v_lctx_980_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1004_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___y_994_; uint8_t v___y_995_; 
v___x_993_ = lean_obj_once(&l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__5, &l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__5_once, _init_l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___closed__5);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__1(v_decls_988_, v___x_993_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_);
v___y_994_ = _res.v0;
v___y_995_ = _res.v1;
}
lean_dec_ref(v_decls_988_);
if (v___y_995_ == 0)
{
lean_object* v_snd_996_; lean_object* v_fst_997_; lean_object* v_fst_998_; lean_object* v___x_1000_; 
v_snd_996_ = lean_ctor_get(v___y_994_, 1);
lean_inc(v_snd_996_);
v_fst_997_ = lean_ctor_get(v___y_994_, 0);
lean_inc(v_fst_997_);
lean_dec(v___y_994_);
v_fst_998_ = lean_ctor_get(v_snd_996_, 0);
lean_inc(v_fst_998_);
lean_dec(v_snd_996_);
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 1, v_fst_998_);
lean_ctor_set(v___x_991_, 0, v_fst_997_);
v___x_1000_ = v___x_991_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_fst_997_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v_fst_998_);
lean_ctor_set(v_reuseFailAlloc_1002_, 2, v_auxDeclToFullName_989_);
v___x_1000_ = v_reuseFailAlloc_1002_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
uint8_t v_tag_1001_; 
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___x_1000_, v_tag_1001_};
return _res;
}
}
else
{
uint8_t v_tag_1003_; 
lean_del_object(v___x_991_);
lean_dec(v_auxDeclToFullName_989_);
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_994_, v_tag_1003_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx___boxed(lean_object* v_lctx_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_){
_start:
{
lean_object* v_res_1014_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx(v_lctx_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v_res_1014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1014_, 0, _res.v0);
}
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0(lean_object* v_00_u03b2_1015_, lean_object* v_x_1016_, lean_object* v_x_1017_, lean_object* v_x_1018_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0___redArg(v_x_1016_, v_x_1017_, v_x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0(lean_object* v_00_u03b2_1020_, lean_object* v_x_1021_, size_t v_x_1022_, size_t v_x_1023_, lean_object* v_x_1024_, lean_object* v_x_1025_){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg(v_x_1021_, v_x_1022_, v_x_1023_, v_x_1024_, v_x_1025_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_, lean_object* v_x_1030_, lean_object* v_x_1031_, lean_object* v_x_1032_){
_start:
{
size_t v_x_7863__boxed_1033_; size_t v_x_7864__boxed_1034_; lean_object* v_res_1035_; 
v_x_7863__boxed_1033_ = lean_unbox_usize(v_x_1029_);
lean_dec(v_x_1029_);
v_x_7864__boxed_1034_ = lean_unbox_usize(v_x_1030_);
lean_dec(v_x_1030_);
v_res_1035_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0(v_00_u03b2_1027_, v_x_1028_, v_x_7863__boxed_1033_, v_x_7864__boxed_1034_, v_x_1031_, v_x_1032_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1036_, lean_object* v_n_1037_, lean_object* v_k_1038_, lean_object* v_v_1039_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1___redArg(v_n_1037_, v_k_1038_, v_v_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1041_, size_t v_depth_1042_, lean_object* v_keys_1043_, lean_object* v_vals_1044_, lean_object* v_heq_1045_, lean_object* v_i_1046_, lean_object* v_entries_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___redArg(v_depth_1042_, v_keys_1043_, v_vals_1044_, v_i_1046_, v_entries_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1049_, lean_object* v_depth_1050_, lean_object* v_keys_1051_, lean_object* v_vals_1052_, lean_object* v_heq_1053_, lean_object* v_i_1054_, lean_object* v_entries_1055_){
_start:
{
size_t v_depth_boxed_1056_; lean_object* v_res_1057_; 
v_depth_boxed_1056_ = lean_unbox_usize(v_depth_1050_);
lean_dec(v_depth_1050_);
v_res_1057_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__2(v_00_u03b2_1049_, v_depth_boxed_1056_, v_keys_1051_, v_vals_1052_, v_heq_1053_, v_i_1054_, v_entries_1055_);
lean_dec_ref(v_vals_1052_);
lean_dec_ref(v_keys_1051_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1058_, lean_object* v_x_1059_, lean_object* v_x_1060_, lean_object* v_x_1061_, lean_object* v_x_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1059_, v_x_1060_, v_x_1061_, v_x_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1064_, lean_object* v_x_1065_, lean_object* v_x_1066_, lean_object* v_x_1067_){
_start:
{
lean_object* v_ks_1068_; lean_object* v_vs_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1093_; 
v_ks_1068_ = lean_ctor_get(v_x_1064_, 0);
v_vs_1069_ = lean_ctor_get(v_x_1064_, 1);
v_isSharedCheck_1093_ = !lean_is_exclusive(v_x_1064_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1071_ = v_x_1064_;
v_isShared_1072_ = v_isSharedCheck_1093_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_vs_1069_);
lean_inc(v_ks_1068_);
lean_dec(v_x_1064_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1093_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1073_; uint8_t v___x_1074_; 
v___x_1073_ = lean_array_get_size(v_ks_1068_);
v___x_1074_ = lean_nat_dec_lt(v_x_1065_, v___x_1073_);
if (v___x_1074_ == 0)
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1078_; 
lean_dec(v_x_1065_);
v___x_1075_ = lean_array_push(v_ks_1068_, v_x_1066_);
v___x_1076_ = lean_array_push(v_vs_1069_, v_x_1067_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 1, v___x_1076_);
lean_ctor_set(v___x_1071_, 0, v___x_1075_);
v___x_1078_ = v___x_1071_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_1075_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v___x_1076_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
else
{
lean_object* v_k_x27_1080_; uint8_t v___x_1081_; 
v_k_x27_1080_ = lean_array_fget_borrowed(v_ks_1068_, v_x_1065_);
v___x_1081_ = l_Lean_instBEqMVarId_beq(v_x_1066_, v_k_x27_1080_);
if (v___x_1081_ == 0)
{
lean_object* v___x_1083_; 
if (v_isShared_1072_ == 0)
{
v___x_1083_ = v___x_1071_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_ks_1068_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v_vs_1069_);
v___x_1083_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = lean_unsigned_to_nat(1u);
v___x_1085_ = lean_nat_add(v_x_1065_, v___x_1084_);
lean_dec(v_x_1065_);
v_x_1064_ = v___x_1083_;
v_x_1065_ = v___x_1085_;
goto _start;
}
}
else
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1088_ = lean_array_fset(v_ks_1068_, v_x_1065_, v_x_1066_);
v___x_1089_ = lean_array_fset(v_vs_1069_, v_x_1065_, v_x_1067_);
lean_dec(v_x_1065_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 1, v___x_1089_);
lean_ctor_set(v___x_1071_, 0, v___x_1088_);
v___x_1091_ = v___x_1071_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_1088_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_n_1094_, lean_object* v_k_1095_, lean_object* v_v_1096_){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1097_ = lean_unsigned_to_nat(0u);
v___x_1098_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_n_1094_, v___x_1097_, v_k_1095_, v_v_1096_);
return v___x_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1099_, size_t v_x_1100_, size_t v_x_1101_, lean_object* v_x_1102_, lean_object* v_x_1103_){
_start:
{
if (lean_ptr_tag(v_x_1099_) == 0)
{
lean_object* v_es_1104_; size_t v___x_1105_; size_t v___x_1106_; lean_object* v_j_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v_es_1104_ = lean_ctor_get(v_x_1099_, 0);
v___x_1105_ = ((size_t)31ULL);
v___x_1106_ = lean_usize_land(v_x_1100_, v___x_1105_);
v_j_1107_ = lean_usize_to_nat(v___x_1106_);
v___x_1108_ = lean_array_get_size(v_es_1104_);
v___x_1109_ = lean_nat_dec_lt(v_j_1107_, v___x_1108_);
if (v___x_1109_ == 0)
{
lean_dec(v_j_1107_);
lean_dec(v_x_1103_);
lean_dec(v_x_1102_);
return v_x_1099_;
}
else
{
lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1149_; 
lean_inc_ref(v_es_1104_);
v_isSharedCheck_1149_ = !lean_is_exclusive(v_x_1099_);
if (v_isSharedCheck_1149_ == 0)
{
lean_object* v_unused_1150_; 
v_unused_1150_ = lean_ctor_get(v_x_1099_, 0);
lean_dec(v_unused_1150_);
v___x_1111_ = v_x_1099_;
v_isShared_1112_ = v_isSharedCheck_1149_;
goto v_resetjp_1110_;
}
else
{
lean_dec(v_x_1099_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1149_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v_xs_1113_; lean_object* v_v_1114_; lean_object* v___x_1115_; lean_object* v_xs_x27_1116_; lean_object* v___y_1118_; 
v_xs_1113_ = lean_ensure_exclusive_array(v_es_1104_);
v_v_1114_ = lean_array_fget_borrowed(v_xs_1113_, v_j_1107_);
v___x_1115_ = lean_box(0);
v_xs_x27_1116_ = lean_array_fset_exclusive_no_dec(v_xs_1113_, v_j_1107_, v___x_1115_);
switch(lean_obj_tag(v_v_1114_))
{
case 0:
{
lean_object* v_key_1123_; lean_object* v_val_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1134_; 
v_key_1123_ = lean_ctor_get(v_v_1114_, 0);
v_val_1124_ = lean_ctor_get(v_v_1114_, 1);
v_isSharedCheck_1134_ = !lean_is_exclusive(v_v_1114_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1126_ = v_v_1114_;
v_isShared_1127_ = v_isSharedCheck_1134_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_val_1124_);
lean_inc(v_key_1123_);
lean_dec(v_v_1114_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1134_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
uint8_t v___x_1128_; 
v___x_1128_ = l_Lean_instBEqMVarId_beq(v_x_1102_, v_key_1123_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
lean_del_object(v___x_1126_);
v___x_1129_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1123_, v_val_1124_, v_x_1102_, v_x_1103_);
v___x_1130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
v___y_1118_ = v___x_1130_;
goto v___jp_1117_;
}
else
{
lean_object* v___x_1132_; 
lean_dec(v_val_1124_);
lean_dec(v_key_1123_);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 1, v_x_1103_);
lean_ctor_set(v___x_1126_, 0, v_x_1102_);
v___x_1132_ = v___x_1126_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_x_1102_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_x_1103_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
v___y_1118_ = v___x_1132_;
goto v___jp_1117_;
}
}
}
}
case 1:
{
lean_object* v_node_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1147_; 
v_node_1135_ = lean_ctor_get(v_v_1114_, 0);
v_isSharedCheck_1147_ = !lean_is_exclusive(v_v_1114_);
if (v_isSharedCheck_1147_ == 0)
{
v___x_1137_ = v_v_1114_;
v_isShared_1138_ = v_isSharedCheck_1147_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_node_1135_);
lean_dec(v_v_1114_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1147_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
size_t v___x_1139_; size_t v___x_1140_; size_t v___x_1141_; size_t v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1145_; 
v___x_1139_ = ((size_t)5ULL);
v___x_1140_ = lean_usize_shift_right(v_x_1100_, v___x_1139_);
v___x_1141_ = ((size_t)1ULL);
v___x_1142_ = lean_usize_add(v_x_1101_, v___x_1141_);
v___x_1143_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg(v_node_1135_, v___x_1140_, v___x_1142_, v_x_1102_, v_x_1103_);
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 0, v___x_1143_);
v___x_1145_ = v___x_1137_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v___x_1143_);
v___x_1145_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
v___y_1118_ = v___x_1145_;
goto v___jp_1117_;
}
}
}
case 2:
{
lean_object* v___x_1148_; 
v___x_1148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1148_, 0, v_x_1102_);
lean_ctor_set(v___x_1148_, 1, v_x_1103_);
v___y_1118_ = v___x_1148_;
goto v___jp_1117_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1117_:
{
lean_object* v___x_1119_; lean_object* v___x_1121_; 
v___x_1119_ = lean_array_fset(v_xs_x27_1116_, v_j_1107_, v___y_1118_);
lean_dec(v_j_1107_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 0, v___x_1119_);
v___x_1121_ = v___x_1111_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v___x_1119_);
v___x_1121_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
return v___x_1121_;
}
}
}
}
}
else
{
lean_object* v_ks_1151_; lean_object* v_vs_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1170_; 
v_ks_1151_ = lean_ctor_get(v_x_1099_, 0);
v_vs_1152_ = lean_ctor_get(v_x_1099_, 1);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_x_1099_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1154_ = v_x_1099_;
v_isShared_1155_ = v_isSharedCheck_1170_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_vs_1152_);
lean_inc(v_ks_1151_);
lean_dec(v_x_1099_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1170_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1157_; 
if (v_isShared_1155_ == 0)
{
v___x_1157_ = v___x_1154_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_ks_1151_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_vs_1152_);
v___x_1157_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
lean_object* v_newNode_1158_; size_t v___x_1159_; uint8_t v___x_1160_; 
v_newNode_1158_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1157_, v_x_1102_, v_x_1103_);
v___x_1159_ = ((size_t)7ULL);
v___x_1160_ = lean_usize_dec_le(v___x_1159_, v_x_1101_);
if (v___x_1160_ == 0)
{
lean_object* v___x_1161_; lean_object* v___x_1162_; uint8_t v___x_1163_; 
v___x_1161_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1158_);
v___x_1162_ = lean_unsigned_to_nat(4u);
v___x_1163_ = lean_nat_dec_lt(v___x_1161_, v___x_1162_);
lean_dec(v___x_1161_);
if (v___x_1163_ == 0)
{
lean_object* v_ks_1164_; lean_object* v_vs_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v_ks_1164_ = lean_ctor_get(v_newNode_1158_, 0);
lean_inc_ref(v_ks_1164_);
v_vs_1165_ = lean_ctor_get(v_newNode_1158_, 1);
lean_inc_ref(v_vs_1165_);
lean_dec_ref(v_newNode_1158_);
v___x_1166_ = lean_unsigned_to_nat(0u);
v___x_1167_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx_spec__0_spec__0___redArg___closed__0);
v___x_1168_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1101_, v_ks_1164_, v_vs_1165_, v___x_1166_, v___x_1167_);
lean_dec_ref(v_vs_1165_);
lean_dec_ref(v_ks_1164_);
return v___x_1168_;
}
else
{
return v_newNode_1158_;
}
}
else
{
return v_newNode_1158_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___redArg(size_t v_depth_1171_, lean_object* v_keys_1172_, lean_object* v_vals_1173_, lean_object* v_i_1174_, lean_object* v_entries_1175_){
_start:
{
lean_object* v___x_1176_; uint8_t v___x_1177_; 
v___x_1176_ = lean_array_get_size(v_keys_1172_);
v___x_1177_ = lean_nat_dec_lt(v_i_1174_, v___x_1176_);
if (v___x_1177_ == 0)
{
lean_dec(v_i_1174_);
return v_entries_1175_;
}
else
{
lean_object* v_k_1178_; lean_object* v_v_1179_; uint64_t v___x_1180_; size_t v_h_1181_; size_t v___x_1182_; lean_object* v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; size_t v___x_1186_; size_t v_h_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v_k_1178_ = lean_array_fget_borrowed(v_keys_1172_, v_i_1174_);
v_v_1179_ = lean_array_fget_borrowed(v_vals_1173_, v_i_1174_);
v___x_1180_ = l_Lean_instHashableMVarId_hash(v_k_1178_);
v_h_1181_ = lean_uint64_to_usize(v___x_1180_);
v___x_1182_ = ((size_t)5ULL);
v___x_1183_ = lean_unsigned_to_nat(1u);
v___x_1184_ = ((size_t)1ULL);
v___x_1185_ = lean_usize_sub(v_depth_1171_, v___x_1184_);
v___x_1186_ = lean_usize_mul(v___x_1182_, v___x_1185_);
v_h_1187_ = lean_usize_shift_right(v_h_1181_, v___x_1186_);
v___x_1188_ = lean_nat_add(v_i_1174_, v___x_1183_);
lean_dec(v_i_1174_);
lean_inc(v_v_1179_);
lean_inc(v_k_1178_);
v___x_1189_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg(v_entries_1175_, v_h_1187_, v_depth_1171_, v_k_1178_, v_v_1179_);
v_i_1174_ = v___x_1188_;
v_entries_1175_ = v___x_1189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_depth_1191_, lean_object* v_keys_1192_, lean_object* v_vals_1193_, lean_object* v_i_1194_, lean_object* v_entries_1195_){
_start:
{
size_t v_depth_boxed_1196_; lean_object* v_res_1197_; 
v_depth_boxed_1196_ = lean_unbox_usize(v_depth_1191_);
lean_dec(v_depth_1191_);
v_res_1197_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_boxed_1196_, v_keys_1192_, v_vals_1193_, v_i_1194_, v_entries_1195_);
lean_dec_ref(v_vals_1193_);
lean_dec_ref(v_keys_1192_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1198_, lean_object* v_x_1199_, lean_object* v_x_1200_, lean_object* v_x_1201_, lean_object* v_x_1202_){
_start:
{
size_t v_x_2017__boxed_1203_; size_t v_x_2018__boxed_1204_; lean_object* v_res_1205_; 
v_x_2017__boxed_1203_ = lean_unbox_usize(v_x_1199_);
lean_dec(v_x_1199_);
v_x_2018__boxed_1204_ = lean_unbox_usize(v_x_1200_);
lean_dec(v_x_1200_);
v_res_1205_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg(v_x_1198_, v_x_2017__boxed_1203_, v_x_2018__boxed_1204_, v_x_1201_, v_x_1202_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0___redArg(lean_object* v_x_1206_, lean_object* v_x_1207_, lean_object* v_x_1208_){
_start:
{
uint64_t v___x_1209_; size_t v___x_1210_; size_t v___x_1211_; lean_object* v___x_1212_; 
v___x_1209_ = l_Lean_instHashableMVarId_hash(v_x_1207_);
v___x_1210_ = lean_uint64_to_usize(v___x_1209_);
v___x_1211_ = ((size_t)1ULL);
v___x_1212_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg(v_x_1206_, v___x_1210_, v___x_1211_, v_x_1207_, v_x_1208_);
return v___x_1212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___redArg(lean_object* v_mvarId_1213_, lean_object* v_val_1214_, lean_object* v___y_1215_){
_start:
{
lean_object* v___x_1217_; lean_object* v_mctx_1218_; lean_object* v_cache_1219_; lean_object* v_zetaDeltaFVarIds_1220_; lean_object* v_postponed_1221_; lean_object* v_diag_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1251_; 
v___x_1217_ = lean_st_ref_take(v___y_1215_);
v_mctx_1218_ = lean_ctor_get(v___x_1217_, 0);
v_cache_1219_ = lean_ctor_get(v___x_1217_, 1);
v_zetaDeltaFVarIds_1220_ = lean_ctor_get(v___x_1217_, 2);
v_postponed_1221_ = lean_ctor_get(v___x_1217_, 3);
v_diag_1222_ = lean_ctor_get(v___x_1217_, 4);
v_isSharedCheck_1251_ = !lean_is_exclusive(v___x_1217_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1224_ = v___x_1217_;
v_isShared_1225_ = v_isSharedCheck_1251_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_diag_1222_);
lean_inc(v_postponed_1221_);
lean_inc(v_zetaDeltaFVarIds_1220_);
lean_inc(v_cache_1219_);
lean_inc(v_mctx_1218_);
lean_dec(v___x_1217_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1251_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v_depth_1226_; lean_object* v_levelAssignDepth_1227_; lean_object* v_lmvarCounter_1228_; lean_object* v_mvarCounter_1229_; lean_object* v_lDecls_1230_; lean_object* v_decls_1231_; lean_object* v_userNames_1232_; lean_object* v_lAssignment_1233_; lean_object* v_eAssignment_1234_; lean_object* v_dAssignment_1235_; lean_object* v_instanceTypedMVars_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1250_; 
v_depth_1226_ = lean_ctor_get(v_mctx_1218_, 0);
v_levelAssignDepth_1227_ = lean_ctor_get(v_mctx_1218_, 1);
v_lmvarCounter_1228_ = lean_ctor_get(v_mctx_1218_, 2);
v_mvarCounter_1229_ = lean_ctor_get(v_mctx_1218_, 3);
v_lDecls_1230_ = lean_ctor_get(v_mctx_1218_, 4);
v_decls_1231_ = lean_ctor_get(v_mctx_1218_, 5);
v_userNames_1232_ = lean_ctor_get(v_mctx_1218_, 6);
v_lAssignment_1233_ = lean_ctor_get(v_mctx_1218_, 7);
v_eAssignment_1234_ = lean_ctor_get(v_mctx_1218_, 8);
v_dAssignment_1235_ = lean_ctor_get(v_mctx_1218_, 9);
v_instanceTypedMVars_1236_ = lean_ctor_get(v_mctx_1218_, 10);
v_isSharedCheck_1250_ = !lean_is_exclusive(v_mctx_1218_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1238_ = v_mctx_1218_;
v_isShared_1239_ = v_isSharedCheck_1250_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_instanceTypedMVars_1236_);
lean_inc(v_dAssignment_1235_);
lean_inc(v_eAssignment_1234_);
lean_inc(v_lAssignment_1233_);
lean_inc(v_userNames_1232_);
lean_inc(v_decls_1231_);
lean_inc(v_lDecls_1230_);
lean_inc(v_mvarCounter_1229_);
lean_inc(v_lmvarCounter_1228_);
lean_inc(v_levelAssignDepth_1227_);
lean_inc(v_depth_1226_);
lean_dec(v_mctx_1218_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1250_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1243_; 
v___x_1240_ = lean_box(0);
v___x_1241_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0___redArg(v_eAssignment_1234_, v_mvarId_1213_, v_val_1214_);
if (v_isShared_1239_ == 0)
{
lean_ctor_set(v___x_1238_, 8, v___x_1241_);
v___x_1243_ = v___x_1238_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_depth_1226_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_levelAssignDepth_1227_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_lmvarCounter_1228_);
lean_ctor_set(v_reuseFailAlloc_1249_, 3, v_mvarCounter_1229_);
lean_ctor_set(v_reuseFailAlloc_1249_, 4, v_lDecls_1230_);
lean_ctor_set(v_reuseFailAlloc_1249_, 5, v_decls_1231_);
lean_ctor_set(v_reuseFailAlloc_1249_, 6, v_userNames_1232_);
lean_ctor_set(v_reuseFailAlloc_1249_, 7, v_lAssignment_1233_);
lean_ctor_set(v_reuseFailAlloc_1249_, 8, v___x_1241_);
lean_ctor_set(v_reuseFailAlloc_1249_, 9, v_dAssignment_1235_);
lean_ctor_set(v_reuseFailAlloc_1249_, 10, v_instanceTypedMVars_1236_);
v___x_1243_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
lean_object* v___x_1245_; 
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v___x_1243_);
v___x_1245_ = v___x_1224_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_cache_1219_);
lean_ctor_set(v_reuseFailAlloc_1248_, 2, v_zetaDeltaFVarIds_1220_);
lean_ctor_set(v_reuseFailAlloc_1248_, 3, v_postponed_1221_);
lean_ctor_set(v_reuseFailAlloc_1248_, 4, v_diag_1222_);
v___x_1245_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
lean_object* v___x_1246_; uint8_t v_tag_1247_; 
v___x_1246_ = lean_st_ref_put(v___y_1215_, v___x_1245_);
v_tag_1247_ = 0;
struct lean_results_1 _res = {v___x_1240_, v_tag_1247_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___redArg___boxed(lean_object* v_mvarId_1252_, lean_object* v_val_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v_res_1256_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___redArg(v_mvarId_1252_, v_val_1253_, v___y_1254_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec(v___y_1254_);
return v_res_1256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_preprocessMVar(lean_object* v_mvarId_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_){
_start:
{
lean_object* v___y_1265_; uint8_t v___y_1266_; 
lean_inc(v_mvarId_1257_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1257_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
if (v___y_1266_ == 0)
{
lean_object* v_userName_1267_; lean_object* v_lctx_1268_; lean_object* v_type_1269_; lean_object* v_localInstances_1270_; lean_object* v___y_1271_; uint8_t v___y_1272_; 
v_userName_1267_ = lean_ctor_get(v___y_1265_, 0);
lean_inc(v_userName_1267_);
v_lctx_1268_ = lean_ctor_get(v___y_1265_, 1);
lean_inc_ref(v_lctx_1268_);
v_type_1269_ = lean_ctor_get(v___y_1265_, 2);
lean_inc_ref(v_type_1269_);
v_localInstances_1270_ = lean_ctor_get(v___y_1265_, 4);
lean_inc_ref(v_localInstances_1270_);
lean_dec(v___y_1265_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_preprocessLCtx(v_lctx_1268_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_);
v___y_1271_ = _res.v0;
v___y_1272_ = _res.v1;
}
if (v___y_1272_ == 0)
{
lean_object* v___y_1273_; uint8_t v___y_1274_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v_type_1269_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
uint8_t v___x_1275_; lean_object* v___x_1276_; lean_object* v___y_1277_; uint8_t v___y_1278_; 
v___x_1275_ = 2;
v___x_1276_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___y_1271_, v_localInstances_1270_, v___y_1273_, v___x_1275_, v_userName_1267_, v___x_1276_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
if (v___y_1278_ == 0)
{
lean_object* v___y_1279_; uint8_t v___y_1280_; lean_object* v___x_1281_; uint8_t v_tag_1282_; 
lean_inc(v___y_1277_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___redArg(v_mvarId_1257_, v___y_1277_, v_a_1261_);
v___y_1279_ = _res.v0;
v___y_1280_ = _res.v1;
}
lean_dec(v___y_1279_);
v___x_1281_ = l_Lean_Expr_mvarId_x21(v___y_1277_);
lean_dec(v___y_1277_);
v_tag_1282_ = 0;
struct lean_results_1 _res = {v___x_1281_, v_tag_1282_};
return _res;
}
else
{
uint8_t v_tag_1283_; 
lean_dec(v_mvarId_1257_);
v_tag_1283_ = 1;
struct lean_results_1 _res = {v___y_1277_, v_tag_1283_};
return _res;
}
}
else
{
uint8_t v_tag_1284_; 
lean_dec(v___y_1271_);
lean_dec_ref(v_localInstances_1270_);
lean_dec(v_userName_1267_);
lean_dec(v_mvarId_1257_);
v_tag_1284_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1284_};
return _res;
}
}
else
{
uint8_t v_tag_1285_; 
lean_dec_ref(v_localInstances_1270_);
lean_dec_ref(v_type_1269_);
lean_dec(v_userName_1267_);
lean_dec(v_mvarId_1257_);
v_tag_1285_ = 1;
struct lean_results_1 _res = {v___y_1271_, v_tag_1285_};
return _res;
}
}
else
{
uint8_t v_tag_1286_; 
lean_dec(v_mvarId_1257_);
v_tag_1286_ = 1;
struct lean_results_1 _res = {v___y_1265_, v_tag_1286_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_preprocessMVar___boxed(lean_object* v_mvarId_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_res_1295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_mvarId_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_);
v_res_1295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1295_, 0, _res.v0);
}
lean_dec(v_a_1293_);
lean_dec_ref(v_a_1292_);
lean_dec(v_a_1291_);
lean_dec_ref(v_a_1290_);
lean_dec(v_a_1289_);
lean_dec_ref(v_a_1288_);
return v_res_1295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0(lean_object* v_mvarId_1296_, lean_object* v_val_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___redArg(v_mvarId_1296_, v_val_1297_, v___y_1301_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0___boxed(lean_object* v_mvarId_1307_, lean_object* v_val_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_res_1316_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0(v_mvarId_1307_, v_val_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
v_res_1316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1316_, 0, _res.v0);
}
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec_ref(v___y_1309_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0(lean_object* v_00_u03b2_1317_, lean_object* v_x_1318_, lean_object* v_x_1319_, lean_object* v_x_1320_){
_start:
{
lean_object* v___x_1321_; 
v___x_1321_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0___redArg(v_x_1318_, v_x_1319_, v_x_1320_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1322_, lean_object* v_x_1323_, size_t v_x_1324_, size_t v_x_1325_, lean_object* v_x_1326_, lean_object* v_x_1327_){
_start:
{
lean_object* v___x_1328_; 
v___x_1328_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___redArg(v_x_1323_, v_x_1324_, v_x_1325_, v_x_1326_, v_x_1327_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1329_, lean_object* v_x_1330_, lean_object* v_x_1331_, lean_object* v_x_1332_, lean_object* v_x_1333_, lean_object* v_x_1334_){
_start:
{
size_t v_x_2318__boxed_1335_; size_t v_x_2319__boxed_1336_; lean_object* v_res_1337_; 
v_x_2318__boxed_1335_ = lean_unbox_usize(v_x_1331_);
lean_dec(v_x_1331_);
v_x_2319__boxed_1336_ = lean_unbox_usize(v_x_1332_);
lean_dec(v_x_1332_);
v_res_1337_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1(v_00_u03b2_1329_, v_x_1330_, v_x_2318__boxed_1335_, v_x_2319__boxed_1336_, v_x_1333_, v_x_1334_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1338_, lean_object* v_n_1339_, lean_object* v_k_1340_, lean_object* v_v_1341_){
_start:
{
lean_object* v___x_1342_; 
v___x_1342_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2___redArg(v_n_1339_, v_k_1340_, v_v_1341_);
return v___x_1342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1343_, size_t v_depth_1344_, lean_object* v_keys_1345_, lean_object* v_vals_1346_, lean_object* v_heq_1347_, lean_object* v_i_1348_, lean_object* v_entries_1349_){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_1344_, v_keys_1345_, v_vals_1346_, v_i_1348_, v_entries_1349_);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1351_, lean_object* v_depth_1352_, lean_object* v_keys_1353_, lean_object* v_vals_1354_, lean_object* v_heq_1355_, lean_object* v_i_1356_, lean_object* v_entries_1357_){
_start:
{
size_t v_depth_boxed_1358_; lean_object* v_res_1359_; 
v_depth_boxed_1358_ = lean_unbox_usize(v_depth_1352_);
lean_dec(v_depth_1352_);
v_res_1359_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1351_, v_depth_boxed_1358_, v_keys_1353_, v_vals_1354_, v_heq_1355_, v_i_1356_, v_entries_1357_);
lean_dec_ref(v_vals_1354_);
lean_dec_ref(v_keys_1353_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_1360_, lean_object* v_x_1361_, lean_object* v_x_1362_, lean_object* v_x_1363_, lean_object* v_x_1364_){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_preprocessMVar_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_x_1361_, v_x_1362_, v_x_1363_, v_x_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0_spec__0(lean_object* v_msgData_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_){
_start:
{
lean_object* v___x_1372_; lean_object* v_env_1373_; uint8_t v___x_1374_; lean_object* v_env_1375_; lean_object* v___x_1376_; lean_object* v_toCold_1377_; lean_object* v_mctx_1378_; lean_object* v_lctx_1379_; lean_object* v_options_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; uint8_t v_tag_1383_; 
v___x_1372_ = lean_st_ref_get(v___y_1370_);
v_env_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc_ref(v_env_1373_);
lean_dec(v___x_1372_);
v___x_1374_ = 0;
v_env_1375_ = l_Lean_Environment_setRecordingDeps(v_env_1373_, v___x_1374_);
v___x_1376_ = lean_st_ref_get(v___y_1368_);
v_toCold_1377_ = lean_ctor_get(v___y_1369_, 0);
v_mctx_1378_ = lean_ctor_get(v___x_1376_, 0);
lean_inc_ref(v_mctx_1378_);
lean_dec(v___x_1376_);
v_lctx_1379_ = lean_ctor_get(v___y_1367_, 2);
v_options_1380_ = lean_ctor_get(v_toCold_1377_, 2);
lean_inc_ref(v_options_1380_);
lean_inc_ref(v_lctx_1379_);
v___x_1381_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1381_, 0, v_env_1375_);
lean_ctor_set(v___x_1381_, 1, v_mctx_1378_);
lean_ctor_set(v___x_1381_, 2, v_lctx_1379_);
lean_ctor_set(v___x_1381_, 3, v_options_1380_);
v___x_1382_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
lean_ctor_set(v___x_1382_, 1, v_msgData_1366_);
v_tag_1383_ = 0;
struct lean_results_1 _res = {v___x_1382_, v_tag_1383_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0_spec__0___boxed(lean_object* v_msgData_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v_res_1390_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0_spec__0(v_msgData_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
v_res_1390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1390_, 0, _res.v0);
}
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
return v_res_1390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___redArg(lean_object* v_msg_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v_ref_1397_; lean_object* v___y_1398_; uint8_t v___y_1399_; lean_object* v___x_1400_; uint8_t v_tag_1401_; 
v_ref_1397_ = lean_ctor_get(v___y_1394_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0_spec__0(v_msg_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_);
v___y_1398_ = _res.v0;
v___y_1399_ = _res.v1;
}
lean_inc(v_ref_1397_);
v___x_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1400_, 0, v_ref_1397_);
lean_ctor_set(v___x_1400_, 1, v___y_1398_);
v_tag_1401_ = 1;
struct lean_results_1 _res = {v___x_1400_, v_tag_1401_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___redArg___boxed(lean_object* v_msg_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_res_1408_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___redArg(v_msg_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
v_res_1408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1408_, 0, _res.v0);
}
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
return v_res_1408_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__1(void){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1410_ = ((lean_object*)(l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__0));
v___x_1411_ = l_Lean_stringToMessageData(v___x_1410_);
return v___x_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared(lean_object* v_msg_1415_, lean_object* v_e_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_){
_start:
{
lean_object* v___y_1425_; lean_object* v___x_1433_; uint8_t v___x_1434_; 
v___x_1433_ = ((lean_object*)(l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__2));
v___x_1434_ = lean_string_dec_eq(v_msg_1415_, v___x_1433_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1435_ = ((lean_object*)(l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__3));
v___x_1436_ = lean_string_append(v___x_1435_, v_msg_1415_);
lean_dec_ref(v_msg_1415_);
v___x_1437_ = ((lean_object*)(l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__4));
v___x_1438_ = lean_string_append(v___x_1436_, v___x_1437_);
v___y_1425_ = v___x_1438_;
goto v___jp_1424_;
}
else
{
v___y_1425_ = v_msg_1415_;
goto v___jp_1424_;
}
v___jp_1424_:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1426_ = l_Lean_stringToMessageData(v___y_1425_);
v___x_1427_ = lean_obj_once(&l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__1, &l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__1_once, _init_l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___closed__1);
v___x_1428_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1428_, 0, v___x_1426_);
lean_ctor_set(v___x_1428_, 1, v___x_1427_);
v___x_1429_ = l_Lean_indentExpr(v_e_1416_);
v___x_1430_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1428_);
lean_ctor_set(v___x_1430_, 1, v___x_1429_);
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___redArg(v___x_1430_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared___boxed(lean_object* v_msg_1439_, lean_object* v_e_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_){
_start:
{
lean_object* v_res_1448_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared(v_msg_1439_, v_e_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_);
v_res_1448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1448_, 0, _res.v0);
}
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec(v_a_1444_);
lean_dec_ref(v_a_1443_);
lean_dec(v_a_1442_);
lean_dec_ref(v_a_1441_);
return v_res_1448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0(lean_object* v_00_u03b1_1449_, lean_object* v_msg_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___redArg(v_msg_1450_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0___boxed(lean_object* v_00_u03b1_1460_, lean_object* v_msg_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_){
_start:
{
lean_object* v_res_1469_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared_spec__0(v_00_u03b1_1460_, v_msg_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_);
v_res_1469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1469_, 0, _res.v0);
}
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
return v_res_1469_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1470_, lean_object* v_vals_1471_, lean_object* v_k_1472_, lean_object* v_miss_1473_, size_t v_i_1474_){
_start:
{
size_t v___x_1475_; uint8_t v___x_1476_; 
v___x_1475_ = lean_array_size(v_keys_1470_);
v___x_1476_ = lean_usize_dec_lt(v_i_1474_, v___x_1475_);
if (v___x_1476_ == 0)
{
lean_inc(v_miss_1473_);
return v_miss_1473_;
}
else
{
lean_object* v_key_1477_; uint8_t v___x_1478_; 
v_key_1477_ = lean_array_uget_borrowed(v_keys_1470_, v_i_1474_);
v___x_1478_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_1472_, v_key_1477_);
if (v___x_1478_ == 0)
{
size_t v___x_1479_; size_t v___x_1480_; 
v___x_1479_ = ((size_t)1ULL);
v___x_1480_ = lean_usize_add(v_i_1474_, v___x_1479_);
v_i_1474_ = v___x_1480_;
goto _start;
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = lean_array_uget_borrowed(v_vals_1471_, v_i_1474_);
lean_inc(v___x_1482_);
lean_inc(v_key_1477_);
v___x_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1483_, 0, v_key_1477_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
return v___x_1484_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1485_, lean_object* v_vals_1486_, lean_object* v_k_1487_, lean_object* v_miss_1488_, lean_object* v_i_1489_){
_start:
{
size_t v_i_boxed_1490_; lean_object* v_res_1491_; 
v_i_boxed_1490_ = lean_unbox_usize(v_i_1489_);
lean_dec(v_i_1489_);
v_res_1491_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___redArg(v_keys_1485_, v_vals_1486_, v_k_1487_, v_miss_1488_, v_i_boxed_1490_);
lean_dec(v_miss_1488_);
lean_dec_ref(v_k_1487_);
lean_dec_ref(v_vals_1486_);
lean_dec_ref(v_keys_1485_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___redArg(lean_object* v_x_1492_, size_t v_x_1493_, lean_object* v_x_1494_){
_start:
{
if (lean_ptr_tag(v_x_1492_) == 0)
{
lean_object* v_es_1495_; lean_object* v___x_1496_; size_t v___x_1497_; size_t v___x_1498_; lean_object* v_j_1499_; lean_object* v___x_1500_; 
v_es_1495_ = lean_ctor_get(v_x_1492_, 0);
v___x_1496_ = lean_box(2);
v___x_1497_ = ((size_t)31ULL);
v___x_1498_ = lean_usize_land(v_x_1493_, v___x_1497_);
v_j_1499_ = lean_usize_to_nat(v___x_1498_);
v___x_1500_ = lean_array_get_borrowed(v___x_1496_, v_es_1495_, v_j_1499_);
lean_dec(v_j_1499_);
switch(lean_obj_tag(v___x_1500_))
{
case 0:
{
lean_object* v_key_1501_; lean_object* v_val_1502_; uint8_t v___x_1503_; 
v_key_1501_ = lean_ctor_get(v___x_1500_, 0);
v_val_1502_ = lean_ctor_get(v___x_1500_, 1);
v___x_1503_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_1494_, v_key_1501_);
if (v___x_1503_ == 0)
{
lean_object* v___x_1504_; 
v___x_1504_ = lean_box(0);
return v___x_1504_;
}
else
{
lean_object* v___x_1505_; lean_object* v___x_1506_; 
lean_inc(v_val_1502_);
lean_inc(v_key_1501_);
v___x_1505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1505_, 0, v_key_1501_);
lean_ctor_set(v___x_1505_, 1, v_val_1502_);
v___x_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1505_);
return v___x_1506_;
}
}
case 1:
{
lean_object* v_node_1507_; size_t v___x_1508_; size_t v___x_1509_; 
v_node_1507_ = lean_ctor_get(v___x_1500_, 0);
v___x_1508_ = ((size_t)5ULL);
v___x_1509_ = lean_usize_shift_right(v_x_1493_, v___x_1508_);
v_x_1492_ = v_node_1507_;
v_x_1493_ = v___x_1509_;
goto _start;
}
case 2:
{
lean_object* v___x_1511_; 
v___x_1511_ = lean_box(0);
return v___x_1511_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1512_; lean_object* v_vs_1513_; lean_object* v___x_1514_; size_t v_i_1515_; lean_object* v___x_1516_; 
v_ks_1512_ = lean_ctor_get(v_x_1492_, 0);
v_vs_1513_ = lean_ctor_get(v_x_1492_, 1);
v___x_1514_ = lean_box(0);
v_i_1515_ = ((size_t)0ULL);
v___x_1516_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___redArg(v_ks_1512_, v_vs_1513_, v_x_1494_, v___x_1514_, v_i_1515_);
return v___x_1516_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___redArg___boxed(lean_object* v_x_1517_, lean_object* v_x_1518_, lean_object* v_x_1519_){
_start:
{
size_t v_x_6175__boxed_1520_; lean_object* v_res_1521_; 
v_x_6175__boxed_1520_ = lean_unbox_usize(v_x_1518_);
lean_dec(v_x_1518_);
v_res_1521_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___redArg(v_x_1517_, v_x_6175__boxed_1520_, v_x_1519_);
lean_dec_ref(v_x_1519_);
lean_dec_ref(v_x_1517_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___redArg(lean_object* v_x_1522_, lean_object* v_x_1523_){
_start:
{
uint64_t v___x_1524_; size_t v___x_1525_; lean_object* v___x_1526_; 
v___x_1524_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_1523_);
v___x_1525_ = lean_uint64_to_usize(v___x_1524_);
v___x_1526_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___redArg(v_x_1522_, v___x_1525_, v_x_1523_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___redArg___boxed(lean_object* v_x_1527_, lean_object* v_x_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___redArg(v_x_1527_, v_x_1528_);
lean_dec_ref(v_x_1528_);
lean_dec_ref(v_x_1527_);
return v_res_1529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_checkMaxShared___lam__0(lean_object* v_msg_1530_, lean_object* v_e_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v___y_1544_; lean_object* v___x_1547_; lean_object* v_share_1548_; lean_object* v___x_1549_; 
v___x_1547_ = lean_st_ref_get(v___y_1533_);
v_share_1548_ = lean_ctor_get(v___x_1547_, 0);
lean_inc_ref(v_share_1548_);
lean_dec(v___x_1547_);
v___x_1549_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___redArg(v_share_1548_, v_e_1531_);
lean_dec_ref(v_share_1548_);
if (!lean_is_scalar(v___x_1549_))
{
lean_object* v_val_1551_; lean_object* v_fst_1552_; size_t v___x_1553_; size_t v___x_1554_; uint8_t v___x_1555_; 
v_val_1551_ = lean_ctor_get(v___x_1549_, 0);
lean_inc(v_val_1551_);
lean_dec_ref_known(v___x_1549_, 1);
v_fst_1552_ = lean_ctor_get(v_val_1551_, 0);
lean_inc(v_fst_1552_);
lean_dec(v_val_1551_);
v___x_1553_ = lean_ptr_addr(v_fst_1552_);
lean_dec(v_fst_1552_);
v___x_1554_ = lean_ptr_addr(v_e_1531_);
v___x_1555_ = lean_usize_dec_eq(v___x_1553_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1556_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared(v_msg_1530_, v_e_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___x_1556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1556_, 0, _res.v0);
}
v___y_1544_ = v___x_1556_;
goto v___jp_1543_;
}
else
{
lean_dec_ref(v_e_1531_);
lean_dec_ref(v_msg_1530_);
goto v___jp_1539_;
}
}
else
{
lean_object* v___x_1550_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Util_0__Lean_Expr_checkMaxShared_throwNotMaxShared(v_msg_1530_, v_e_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___x_1550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1550_, 0, _res.v0);
}
v___y_1544_ = v___x_1550_;
goto v___jp_1543_;
}
v___jp_1539_:
{
uint8_t v___x_1540_; uint8_t v_tag_1541_; lean_object* v___x_1542_; 
v___x_1540_ = 1;
v_tag_1541_ = 0;
v___x_1542_ = lean_box(v___x_1540_);
struct lean_results_1 _res = {v___x_1542_, v_tag_1541_};
return _res;
}
v___jp_1543_:
{
lean_object* v_a_1545_; uint8_t v_tag_1546_; 
v_a_1545_ = lean_ctor_get(v___y_1544_, 0);
lean_inc(v_a_1545_);
lean_dec_ref(v___y_1544_);
v_tag_1546_ = 1;
struct lean_results_1 _res = {v_a_1545_, v_tag_1546_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_checkMaxShared___lam__0___boxed(lean_object* v_msg_1557_, lean_object* v_e_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared___lam__0(v_msg_1557_, v_e_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
return v_res_1566_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___redArg(lean_object* v_a_1567_, lean_object* v_x_1568_){
_start:
{
if (!lean_is_scalar(v_x_1568_))
{
lean_object* v_key_1570_; lean_object* v_value_1571_; lean_object* v_tail_1572_; uint8_t v___x_1573_; 
v_key_1570_ = lean_ctor_get(v_x_1568_, 0);
v_value_1571_ = lean_ctor_get(v_x_1568_, 1);
v_tail_1572_ = lean_ctor_get(v_x_1568_, 2);
v___x_1573_ = lean_expr_eqv(v_key_1570_, v_a_1567_);
if (v___x_1573_ == 0)
{
v_x_1568_ = v_tail_1572_;
goto _start;
}
else
{
lean_object* v___x_1575_; 
lean_inc(v_value_1571_);
v___x_1575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1575_, 0, v_value_1571_);
return v___x_1575_;
}
}
else
{
lean_object* v___x_1569_; 
v___x_1569_ = lean_box(0);
return v___x_1569_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_a_1576_, lean_object* v_x_1577_){
_start:
{
lean_object* v_res_1578_; 
v_res_1578_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___redArg(v_a_1576_, v_x_1577_);
lean_dec(v_x_1577_);
lean_dec_ref(v_a_1576_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___redArg(lean_object* v_m_1579_, lean_object* v_a_1580_){
_start:
{
lean_object* v_buckets_1581_; lean_object* v___x_1582_; uint64_t v___x_1583_; uint64_t v___x_1584_; uint64_t v___x_1585_; uint64_t v_fold_1586_; uint64_t v___x_1587_; uint64_t v___x_1588_; uint64_t v___x_1589_; size_t v___x_1590_; size_t v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; size_t v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
v_buckets_1581_ = lean_ctor_get(v_m_1579_, 1);
v___x_1582_ = lean_array_get_size(v_buckets_1581_);
v___x_1583_ = l_Lean_Expr_hash(v_a_1580_);
v___x_1584_ = 32ULL;
v___x_1585_ = lean_uint64_shift_right(v___x_1583_, v___x_1584_);
v_fold_1586_ = lean_uint64_xor(v___x_1583_, v___x_1585_);
v___x_1587_ = 16ULL;
v___x_1588_ = lean_uint64_shift_right(v_fold_1586_, v___x_1587_);
v___x_1589_ = lean_uint64_xor(v_fold_1586_, v___x_1588_);
v___x_1590_ = lean_uint64_to_usize(v___x_1589_);
v___x_1591_ = lean_usize_of_nat(v___x_1582_);
v___x_1592_ = ((size_t)1ULL);
v___x_1593_ = lean_usize_sub(v___x_1591_, v___x_1592_);
v___x_1594_ = lean_usize_land(v___x_1590_, v___x_1593_);
v___x_1595_ = lean_array_uget_borrowed(v_buckets_1581_, v___x_1594_);
v___x_1596_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___redArg(v_a_1580_, v___x_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___redArg___boxed(lean_object* v_m_1597_, lean_object* v_a_1598_){
_start:
{
lean_object* v_res_1599_; 
v_res_1599_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___redArg(v_m_1597_, v_a_1598_);
lean_dec_ref(v_a_1598_);
lean_dec_ref(v_m_1597_);
return v_res_1599_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___redArg(lean_object* v_a_1600_, lean_object* v_x_1601_){
_start:
{
if (!lean_is_scalar(v_x_1601_))
{
lean_object* v_key_1603_; lean_object* v_tail_1604_; uint8_t v___x_1605_; 
v_key_1603_ = lean_ctor_get(v_x_1601_, 0);
v_tail_1604_ = lean_ctor_get(v_x_1601_, 2);
v___x_1605_ = lean_expr_eqv(v_key_1603_, v_a_1600_);
if (v___x_1605_ == 0)
{
v_x_1601_ = v_tail_1604_;
goto _start;
}
else
{
return v___x_1605_;
}
}
else
{
uint8_t v___x_1602_; 
v___x_1602_ = 0;
return v___x_1602_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_a_1607_, lean_object* v_x_1608_){
_start:
{
uint8_t v_res_1609_; lean_object* v_r_1610_; 
v_res_1609_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___redArg(v_a_1607_, v_x_1608_);
lean_dec(v_x_1608_);
lean_dec_ref(v_a_1607_);
v_r_1610_ = lean_box(v_res_1609_);
return v_r_1610_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__8___redArg(lean_object* v_a_1611_, lean_object* v_b_1612_, lean_object* v_x_1613_){
_start:
{
if (!lean_is_scalar(v_x_1613_))
{
lean_object* v_key_1614_; lean_object* v_value_1615_; lean_object* v_tail_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1628_; 
v_key_1614_ = lean_ctor_get(v_x_1613_, 0);
v_value_1615_ = lean_ctor_get(v_x_1613_, 1);
v_tail_1616_ = lean_ctor_get(v_x_1613_, 2);
v_isSharedCheck_1628_ = !lean_is_exclusive(v_x_1613_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1618_ = v_x_1613_;
v_isShared_1619_ = v_isSharedCheck_1628_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_tail_1616_);
lean_inc(v_value_1615_);
lean_inc(v_key_1614_);
lean_dec(v_x_1613_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1628_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
uint8_t v___x_1620_; 
v___x_1620_ = lean_expr_eqv(v_key_1614_, v_a_1611_);
if (v___x_1620_ == 0)
{
lean_object* v___x_1621_; lean_object* v___x_1623_; 
v___x_1621_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__8___redArg(v_a_1611_, v_b_1612_, v_tail_1616_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 2, v___x_1621_);
v___x_1623_ = v___x_1618_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_key_1614_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_value_1615_);
lean_ctor_set(v_reuseFailAlloc_1624_, 2, v___x_1621_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
else
{
lean_object* v___x_1626_; 
lean_dec(v_value_1615_);
lean_dec(v_key_1614_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 1, v_b_1612_);
lean_ctor_set(v___x_1618_, 0, v_a_1611_);
v___x_1626_ = v___x_1618_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_a_1611_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_b_1612_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_tail_1616_);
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
else
{
lean_dec(v_b_1612_);
lean_dec_ref(v_a_1611_);
return v_x_1613_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8_spec__9___redArg(lean_object* v_x_1629_, lean_object* v_x_1630_){
_start:
{
if (!lean_is_scalar(v_x_1630_))
{
lean_object* v_key_1631_; lean_object* v_value_1632_; lean_object* v_tail_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1656_; 
v_key_1631_ = lean_ctor_get(v_x_1630_, 0);
v_value_1632_ = lean_ctor_get(v_x_1630_, 1);
v_tail_1633_ = lean_ctor_get(v_x_1630_, 2);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_x_1630_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1635_ = v_x_1630_;
v_isShared_1636_ = v_isSharedCheck_1656_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_tail_1633_);
lean_inc(v_value_1632_);
lean_inc(v_key_1631_);
lean_dec(v_x_1630_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1656_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1637_; uint64_t v___x_1638_; uint64_t v___x_1639_; uint64_t v___x_1640_; uint64_t v_fold_1641_; uint64_t v___x_1642_; uint64_t v___x_1643_; uint64_t v___x_1644_; size_t v___x_1645_; size_t v___x_1646_; size_t v___x_1647_; size_t v___x_1648_; size_t v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1652_; 
v___x_1637_ = lean_array_get_size(v_x_1629_);
v___x_1638_ = l_Lean_Expr_hash(v_key_1631_);
v___x_1639_ = 32ULL;
v___x_1640_ = lean_uint64_shift_right(v___x_1638_, v___x_1639_);
v_fold_1641_ = lean_uint64_xor(v___x_1638_, v___x_1640_);
v___x_1642_ = 16ULL;
v___x_1643_ = lean_uint64_shift_right(v_fold_1641_, v___x_1642_);
v___x_1644_ = lean_uint64_xor(v_fold_1641_, v___x_1643_);
v___x_1645_ = lean_uint64_to_usize(v___x_1644_);
v___x_1646_ = lean_usize_of_nat(v___x_1637_);
v___x_1647_ = ((size_t)1ULL);
v___x_1648_ = lean_usize_sub(v___x_1646_, v___x_1647_);
v___x_1649_ = lean_usize_land(v___x_1645_, v___x_1648_);
v___x_1650_ = lean_array_uget_borrowed(v_x_1629_, v___x_1649_);
lean_inc(v___x_1650_);
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 2, v___x_1650_);
v___x_1652_ = v___x_1635_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_key_1631_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_value_1632_);
lean_ctor_set(v_reuseFailAlloc_1655_, 2, v___x_1650_);
v___x_1652_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1653_; 
v___x_1653_ = lean_array_uset(v_x_1629_, v___x_1649_, v___x_1652_);
v_x_1629_ = v___x_1653_;
v_x_1630_ = v_tail_1633_;
goto _start;
}
}
}
else
{
return v_x_1629_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8___redArg(lean_object* v_i_1657_, lean_object* v_source_1658_, lean_object* v_target_1659_){
_start:
{
lean_object* v___x_1660_; uint8_t v___x_1661_; 
v___x_1660_ = lean_array_get_size(v_source_1658_);
v___x_1661_ = lean_nat_dec_lt(v_i_1657_, v___x_1660_);
if (v___x_1661_ == 0)
{
lean_dec_ref(v_source_1658_);
lean_dec(v_i_1657_);
return v_target_1659_;
}
else
{
lean_object* v_xs_1662_; lean_object* v_es_1663_; lean_object* v___x_1664_; lean_object* v_source_1665_; lean_object* v_target_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v_xs_1662_ = lean_ensure_exclusive_array(v_source_1658_);
v_es_1663_ = lean_array_fget_borrowed(v_xs_1662_, v_i_1657_);
v___x_1664_ = lean_box(0);
v_source_1665_ = lean_array_fset_exclusive_no_dec(v_xs_1662_, v_i_1657_, v___x_1664_);
v_target_1666_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8_spec__9___redArg(v_target_1659_, v_es_1663_);
v___x_1667_ = lean_unsigned_to_nat(1u);
v___x_1668_ = lean_nat_add(v_i_1657_, v___x_1667_);
lean_dec(v_i_1657_);
v_i_1657_ = v___x_1668_;
v_source_1658_ = v_source_1665_;
v_target_1659_ = v_target_1666_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7___redArg(lean_object* v_data_1670_){
_start:
{
lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v_nbuckets_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1671_ = lean_array_get_size(v_data_1670_);
v___x_1672_ = lean_unsigned_to_nat(2u);
v_nbuckets_1673_ = lean_nat_mul(v___x_1671_, v___x_1672_);
v___x_1674_ = lean_unsigned_to_nat(0u);
v___x_1675_ = lean_box(0);
v___x_1676_ = lean_mk_array(v_nbuckets_1673_, v___x_1675_);
v___x_1677_ = lean_array_propagate_mark(v_data_1670_, v___x_1676_);
v___x_1678_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8___redArg(v___x_1674_, v_data_1670_, v___x_1677_);
return v___x_1678_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3___redArg(lean_object* v_m_1679_, lean_object* v_a_1680_, lean_object* v_b_1681_){
_start:
{
lean_object* v_size_1682_; lean_object* v_buckets_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1726_; 
v_size_1682_ = lean_ctor_get(v_m_1679_, 0);
v_buckets_1683_ = lean_ctor_get(v_m_1679_, 1);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_m_1679_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1685_ = v_m_1679_;
v_isShared_1686_ = v_isSharedCheck_1726_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_buckets_1683_);
lean_inc(v_size_1682_);
lean_dec(v_m_1679_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1726_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1687_; uint64_t v___x_1688_; uint64_t v___x_1689_; uint64_t v___x_1690_; uint64_t v_fold_1691_; uint64_t v___x_1692_; uint64_t v___x_1693_; uint64_t v___x_1694_; size_t v___x_1695_; size_t v___x_1696_; size_t v___x_1697_; size_t v___x_1698_; size_t v___x_1699_; lean_object* v_bkt_1700_; uint8_t v___x_1701_; 
v___x_1687_ = lean_array_get_size(v_buckets_1683_);
v___x_1688_ = l_Lean_Expr_hash(v_a_1680_);
v___x_1689_ = 32ULL;
v___x_1690_ = lean_uint64_shift_right(v___x_1688_, v___x_1689_);
v_fold_1691_ = lean_uint64_xor(v___x_1688_, v___x_1690_);
v___x_1692_ = 16ULL;
v___x_1693_ = lean_uint64_shift_right(v_fold_1691_, v___x_1692_);
v___x_1694_ = lean_uint64_xor(v_fold_1691_, v___x_1693_);
v___x_1695_ = lean_uint64_to_usize(v___x_1694_);
v___x_1696_ = lean_usize_of_nat(v___x_1687_);
v___x_1697_ = ((size_t)1ULL);
v___x_1698_ = lean_usize_sub(v___x_1696_, v___x_1697_);
v___x_1699_ = lean_usize_land(v___x_1695_, v___x_1698_);
v_bkt_1700_ = lean_array_uget_borrowed(v_buckets_1683_, v___x_1699_);
v___x_1701_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___redArg(v_a_1680_, v_bkt_1700_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; lean_object* v_size_x27_1703_; lean_object* v___x_1704_; lean_object* v_buckets_x27_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1702_ = lean_unsigned_to_nat(1u);
v_size_x27_1703_ = lean_nat_add(v_size_1682_, v___x_1702_);
lean_dec(v_size_1682_);
lean_inc(v_bkt_1700_);
v___x_1704_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1704_, 0, v_a_1680_);
lean_ctor_set(v___x_1704_, 1, v_b_1681_);
lean_ctor_set(v___x_1704_, 2, v_bkt_1700_);
v_buckets_x27_1705_ = lean_array_uset(v_buckets_1683_, v___x_1699_, v___x_1704_);
v___x_1706_ = lean_unsigned_to_nat(4u);
v___x_1707_ = lean_nat_mul(v_size_x27_1703_, v___x_1706_);
v___x_1708_ = lean_unsigned_to_nat(3u);
v___x_1709_ = lean_nat_div(v___x_1707_, v___x_1708_);
lean_dec(v___x_1707_);
v___x_1710_ = lean_array_get_size(v_buckets_x27_1705_);
v___x_1711_ = lean_nat_dec_le(v___x_1709_, v___x_1710_);
lean_dec(v___x_1709_);
if (v___x_1711_ == 0)
{
lean_object* v_val_1712_; lean_object* v___x_1714_; 
v_val_1712_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7___redArg(v_buckets_x27_1705_);
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 1, v_val_1712_);
lean_ctor_set(v___x_1685_, 0, v_size_x27_1703_);
v___x_1714_ = v___x_1685_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v_size_x27_1703_);
lean_ctor_set(v_reuseFailAlloc_1715_, 1, v_val_1712_);
v___x_1714_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
return v___x_1714_;
}
}
else
{
lean_object* v___x_1717_; 
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 1, v_buckets_x27_1705_);
lean_ctor_set(v___x_1685_, 0, v_size_x27_1703_);
v___x_1717_ = v___x_1685_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_size_x27_1703_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v_buckets_x27_1705_);
v___x_1717_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
return v___x_1717_;
}
}
}
else
{
lean_object* v___x_1719_; lean_object* v_buckets_x27_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1724_; 
lean_inc(v_bkt_1700_);
v___x_1719_ = lean_box(0);
v_buckets_x27_1720_ = lean_array_uset(v_buckets_1683_, v___x_1699_, v___x_1719_);
v___x_1721_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__8___redArg(v_a_1680_, v_b_1681_, v_bkt_1700_);
v___x_1722_ = lean_array_uset(v_buckets_x27_1720_, v___x_1699_, v___x_1721_);
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 1, v___x_1722_);
v___x_1724_ = v___x_1685_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_size_1682_);
lean_ctor_set(v_reuseFailAlloc_1725_, 1, v___x_1722_);
v___x_1724_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
return v___x_1724_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(lean_object* v_g_1727_, lean_object* v_e_1728_, lean_object* v_a_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_){
_start:
{
lean_object* v_a_1738_; lean_object* v___y_1744_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1746_ = lean_st_ref_get(v_a_1729_);
v___x_1747_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___redArg(v___x_1746_, v_e_1728_);
lean_dec(v___x_1746_);
if (!lean_is_scalar(v___x_1747_))
{
lean_object* v_val_1783_; uint8_t v_tag_1784_; 
lean_dec_ref(v_e_1728_);
lean_dec_ref(v_g_1727_);
v_val_1783_ = lean_ctor_get(v___x_1747_, 0);
lean_inc(v_val_1783_);
lean_dec_ref_known(v___x_1747_, 1);
v_tag_1784_ = 0;
struct lean_results_1 _res = {v_val_1783_, v_tag_1784_};
return _res;
}
else
{
lean_object* v___x_1748_; 
lean_inc_ref(v_g_1727_);
lean_inc(v___y_1735_);
lean_inc_ref(v___y_1734_);
lean_inc(v___y_1733_);
lean_inc_ref(v___y_1732_);
lean_inc(v___y_1731_);
lean_inc_ref(v___y_1730_);
lean_inc_ref(v_e_1728_);
v___x_1748_ = lean_apply_8(v_g_1727_, v_e_1728_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, lean_box(0));
if (lean_ptr_tag(v___x_1748_) == 0)
{
lean_object* v_a_1749_; lean_object* v_d_1751_; lean_object* v_b_1752_; lean_object* v___y_1753_; uint8_t v___x_1757_; 
v_a_1749_ = lean_ctor_get(v___x_1748_, 0);
lean_inc(v_a_1749_);
lean_dec_ref_known(v___x_1748_, 1);
v___x_1757_ = lean_unbox(v_a_1749_);
lean_dec(v_a_1749_);
if (v___x_1757_ == 0)
{
lean_object* v___x_1758_; 
lean_dec_ref(v_g_1727_);
v___x_1758_ = lean_box(0);
v_a_1738_ = v___x_1758_;
goto v___jp_1737_;
}
else
{
switch(lean_ptr_tag(v_e_1728_))
{
case 7:
{
lean_object* v_binderType_1759_; lean_object* v_body_1760_; 
v_binderType_1759_ = lean_ctor_get(v_e_1728_, 1);
v_body_1760_ = lean_ctor_get(v_e_1728_, 2);
lean_inc_ref(v_body_1760_);
lean_inc_ref(v_binderType_1759_);
v_d_1751_ = v_binderType_1759_;
v_b_1752_ = v_body_1760_;
v___y_1753_ = v_a_1729_;
goto v___jp_1750_;
}
case 6:
{
lean_object* v_binderType_1761_; lean_object* v_body_1762_; 
v_binderType_1761_ = lean_ctor_get(v_e_1728_, 1);
v_body_1762_ = lean_ctor_get(v_e_1728_, 2);
lean_inc_ref(v_body_1762_);
lean_inc_ref(v_binderType_1761_);
v_d_1751_ = v_binderType_1761_;
v_b_1752_ = v_body_1762_;
v___y_1753_ = v_a_1729_;
goto v___jp_1750_;
}
case 8:
{
lean_object* v_type_1763_; lean_object* v_value_1764_; lean_object* v_body_1765_; lean_object* v___y_1766_; uint8_t v___y_1767_; 
v_type_1763_ = lean_ctor_get(v_e_1728_, 1);
v_value_1764_ = lean_ctor_get(v_e_1728_, 2);
v_body_1765_ = lean_ctor_get(v_e_1728_, 3);
lean_inc_ref(v_type_1763_);
lean_inc_ref(v_g_1727_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_type_1763_, v_a_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___y_1766_ = _res.v0;
v___y_1767_ = _res.v1;
}
if (v___y_1767_ == 0)
{
lean_object* v___y_1768_; uint8_t v___y_1769_; 
lean_dec(v___y_1766_);
lean_inc_ref(v_value_1764_);
lean_inc_ref(v_g_1727_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_value_1764_, v_a_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___y_1768_ = _res.v0;
v___y_1769_ = _res.v1;
}
if (v___y_1769_ == 0)
{
lean_object* v___x_1770_; 
lean_dec(v___y_1768_);
lean_inc_ref(v_body_1765_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_body_1765_, v_a_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___x_1770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1770_, 0, _res.v0);
}
v___y_1744_ = v___x_1770_;
goto v___jp_1743_;
}
else
{
lean_dec_ref_known(v_e_1728_, 4);
lean_dec_ref(v_g_1727_);
struct lean_results_1 _res = {v___y_1768_, v___y_1769_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1728_, 4);
lean_dec_ref(v_g_1727_);
struct lean_results_1 _res = {v___y_1766_, v___y_1767_};
return _res;
}
}
case 5:
{
lean_object* v_fn_1771_; lean_object* v_arg_1772_; lean_object* v___y_1773_; uint8_t v___y_1774_; 
v_fn_1771_ = lean_ctor_get(v_e_1728_, 0);
v_arg_1772_ = lean_ctor_get(v_e_1728_, 1);
lean_inc_ref(v_fn_1771_);
lean_inc_ref(v_g_1727_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_fn_1771_, v_a_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
if (v___y_1774_ == 0)
{
lean_object* v___x_1775_; 
lean_dec(v___y_1773_);
lean_inc_ref(v_arg_1772_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_arg_1772_, v_a_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___x_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1775_, 0, _res.v0);
}
v___y_1744_ = v___x_1775_;
goto v___jp_1743_;
}
else
{
lean_dec_ref_known(v_e_1728_, 2);
lean_dec_ref(v_g_1727_);
struct lean_results_1 _res = {v___y_1773_, v___y_1774_};
return _res;
}
}
case 10:
{
lean_object* v_expr_1776_; lean_object* v___x_1777_; 
v_expr_1776_ = lean_ctor_get(v_e_1728_, 1);
lean_inc_ref(v_expr_1776_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_expr_1776_, v_a_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___x_1777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1777_, 0, _res.v0);
}
v___y_1744_ = v___x_1777_;
goto v___jp_1743_;
}
case 11:
{
lean_object* v_struct_1778_; lean_object* v___x_1779_; 
v_struct_1778_ = lean_ctor_get(v_e_1728_, 2);
lean_inc_ref(v_struct_1778_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_struct_1778_, v_a_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___x_1779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1779_, 0, _res.v0);
}
v___y_1744_ = v___x_1779_;
goto v___jp_1743_;
}
default: 
{
lean_object* v___x_1780_; 
lean_dec_ref(v_g_1727_);
v___x_1780_ = lean_box(0);
v_a_1738_ = v___x_1780_;
goto v___jp_1737_;
}
}
}
v___jp_1750_:
{
lean_object* v___y_1754_; uint8_t v___y_1755_; 
lean_inc_ref(v_g_1727_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_d_1751_, v___y_1753_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
if (v___y_1755_ == 0)
{
lean_object* v___x_1756_; 
lean_dec(v___y_1754_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1727_, v_b_1752_, v___y_1753_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___x_1756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1756_, 0, _res.v0);
}
v___y_1744_ = v___x_1756_;
goto v___jp_1743_;
}
else
{
lean_dec_ref(v_b_1752_);
lean_dec_ref(v_e_1728_);
lean_dec_ref(v_g_1727_);
struct lean_results_1 _res = {v___y_1754_, v___y_1755_};
return _res;
}
}
}
else
{
lean_object* v_a_1781_; uint8_t v_tag_1782_; 
lean_dec_ref(v_e_1728_);
lean_dec_ref(v_g_1727_);
v_a_1781_ = lean_ctor_get(v___x_1748_, 0);
lean_inc(v_a_1781_);
lean_dec_ref_known(v___x_1748_, 1);
v_tag_1782_ = 1;
struct lean_results_1 _res = {v_a_1781_, v_tag_1782_};
return _res;
}
}
v___jp_1737_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v_tag_1742_; 
v___x_1739_ = lean_st_ref_take(v_a_1729_);
v___x_1740_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3___redArg(v___x_1739_, v_e_1728_, v_a_1738_);
v___x_1741_ = lean_st_ref_put(v_a_1729_, v___x_1740_);
v_tag_1742_ = 0;
struct lean_results_1 _res = {v_a_1738_, v_tag_1742_};
return _res;
}
v___jp_1743_:
{
if (lean_ptr_tag(v___y_1744_) == 0)
{
lean_object* v_a_1745_; 
v_a_1745_ = lean_ctor_get(v___y_1744_, 0);
lean_inc(v_a_1745_);
lean_dec_ref_known(v___y_1744_, 1);
v_a_1738_ = v_a_1745_;
goto v___jp_1737_;
}
else
{
lean_dec_ref(v_e_1728_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1744_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1744_);
lean_dec_ref(v___y_1744_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1___boxed(lean_object* v_g_1785_, lean_object* v_e_1786_, lean_object* v_a_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
lean_object* v_res_1795_; 
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v_g_1785_, v_e_1786_, v_a_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_);
v_res_1795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1795_, 0, _res.v0);
}
lean_dec(v___y_1793_);
lean_dec_ref(v___y_1792_);
lean_dec(v___y_1791_);
lean_dec_ref(v___y_1790_);
lean_dec(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec(v_a_1787_);
return v_res_1795_;
}
}
static lean_object* _init_l_Lean_Expr_checkMaxShared___closed__0(void){
_start:
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1796_ = lean_box(0);
v___x_1797_ = lean_unsigned_to_nat(16u);
v___x_1798_ = lean_mk_array(v___x_1797_, v___x_1796_);
return v___x_1798_;
}
}
static lean_object* _init_l_Lean_Expr_checkMaxShared___closed__1(void){
_start:
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1799_ = lean_obj_once(&l_Lean_Expr_checkMaxShared___closed__0, &l_Lean_Expr_checkMaxShared___closed__0_once, _init_l_Lean_Expr_checkMaxShared___closed__0);
v___x_1800_ = lean_unsigned_to_nat(0u);
v___x_1801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1800_);
lean_ctor_set(v___x_1801_, 1, v___x_1799_);
return v___x_1801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_checkMaxShared(lean_object* v_e_1802_, lean_object* v_msg_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_){
_start:
{
lean_object* v___f_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___y_1814_; uint8_t v___y_1815_; 
v___f_1811_ = lean_alloc_closure((void*)(l_Lean_Expr_checkMaxShared___lam__0___boxed), 9, 1);
lean_closure_set(v___f_1811_, 0, v_msg_1803_);
v___x_1812_ = lean_obj_once(&l_Lean_Expr_checkMaxShared___closed__1, &l_Lean_Expr_checkMaxShared___closed__1_once, _init_l_Lean_Expr_checkMaxShared___closed__1);
v___x_1813_ = lean_st_mk_ref(v___x_1812_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1(v___f_1811_, v_e_1802_, v___x_1813_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_);
v___y_1814_ = _res.v0;
v___y_1815_ = _res.v1;
}
if (v___y_1815_ == 0)
{
lean_object* v___x_1816_; uint8_t v_tag_1817_; 
v___x_1816_ = lean_st_ref_get(v___x_1813_);
lean_dec(v___x_1813_);
lean_dec(v___x_1816_);
v_tag_1817_ = 0;
struct lean_results_1 _res = {v___y_1814_, v_tag_1817_};
return _res;
}
else
{
lean_dec(v___x_1813_);
struct lean_results_1 _res = {v___y_1814_, v___y_1815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_checkMaxShared___boxed(lean_object* v_e_1818_, lean_object* v_msg_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_){
_start:
{
lean_object* v_res_1827_; 
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v_e_1818_, v_msg_1819_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_);
v_res_1827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1827_, 0, _res.v0);
}
lean_dec(v_a_1825_);
lean_dec_ref(v_a_1824_);
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_a_1820_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0(lean_object* v_00_u03b2_1828_, lean_object* v_x_1829_, lean_object* v_x_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___redArg(v_x_1829_, v_x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0___boxed(lean_object* v_00_u03b2_1832_, lean_object* v_x_1833_, lean_object* v_x_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0(v_00_u03b2_1832_, v_x_1833_, v_x_1834_);
lean_dec_ref(v_x_1834_);
lean_dec_ref(v_x_1833_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0(lean_object* v_00_u03b2_1836_, lean_object* v_x_1837_, size_t v_x_1838_, lean_object* v_x_1839_){
_start:
{
lean_object* v___x_1840_; 
v___x_1840_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___redArg(v_x_1837_, v_x_1838_, v_x_1839_);
return v___x_1840_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1841_, lean_object* v_x_1842_, lean_object* v_x_1843_, lean_object* v_x_1844_){
_start:
{
size_t v_x_6731__boxed_1845_; lean_object* v_res_1846_; 
v_x_6731__boxed_1845_ = lean_unbox_usize(v_x_1843_);
lean_dec(v_x_1843_);
v_res_1846_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0(v_00_u03b2_1841_, v_x_1842_, v_x_6731__boxed_1845_, v_x_1844_);
lean_dec_ref(v_x_1844_);
lean_dec_ref(v_x_1842_);
return v_res_1846_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2(lean_object* v_00_u03b2_1847_, lean_object* v_m_1848_, lean_object* v_a_1849_){
_start:
{
lean_object* v___x_1850_; 
v___x_1850_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___redArg(v_m_1848_, v_a_1849_);
return v___x_1850_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1851_, lean_object* v_m_1852_, lean_object* v_a_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2(v_00_u03b2_1851_, v_m_1852_, v_a_1853_);
lean_dec_ref(v_a_1853_);
lean_dec_ref(v_m_1852_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3(lean_object* v_00_u03b2_1855_, lean_object* v_m_1856_, lean_object* v_a_1857_, lean_object* v_b_1858_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3___redArg(v_m_1856_, v_a_1857_, v_b_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1860_, lean_object* v_keys_1861_, lean_object* v_vals_1862_, lean_object* v_heq_1863_, lean_object* v_k_1864_, lean_object* v_miss_1865_, size_t v_i_1866_){
_start:
{
lean_object* v___x_1867_; 
v___x_1867_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___redArg(v_keys_1861_, v_vals_1862_, v_k_1864_, v_miss_1865_, v_i_1866_);
return v___x_1867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1868_, lean_object* v_keys_1869_, lean_object* v_vals_1870_, lean_object* v_heq_1871_, lean_object* v_k_1872_, lean_object* v_miss_1873_, lean_object* v_i_1874_){
_start:
{
size_t v_i_boxed_1875_; lean_object* v_res_1876_; 
v_i_boxed_1875_ = lean_unbox_usize(v_i_1874_);
lean_dec(v_i_1874_);
v_res_1876_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Expr_checkMaxShared_spec__0_spec__0_spec__1(v_00_u03b2_1868_, v_keys_1869_, v_vals_1870_, v_heq_1871_, v_k_1872_, v_miss_1873_, v_i_boxed_1875_);
lean_dec(v_miss_1873_);
lean_dec_ref(v_k_1872_);
lean_dec_ref(v_vals_1870_);
lean_dec_ref(v_keys_1869_);
return v_res_1876_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1877_, lean_object* v_a_1878_, lean_object* v_x_1879_){
_start:
{
lean_object* v___x_1880_; 
v___x_1880_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___redArg(v_a_1878_, v_x_1879_);
return v___x_1880_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_1881_, lean_object* v_a_1882_, lean_object* v_x_1883_){
_start:
{
lean_object* v_res_1884_; 
v_res_1884_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__2_spec__4(v_00_u03b2_1881_, v_a_1882_, v_x_1883_);
lean_dec(v_x_1883_);
lean_dec_ref(v_a_1882_);
return v_res_1884_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1885_, lean_object* v_a_1886_, lean_object* v_x_1887_){
_start:
{
uint8_t v___x_1888_; 
v___x_1888_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___redArg(v_a_1886_, v_x_1887_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1889_, lean_object* v_a_1890_, lean_object* v_x_1891_){
_start:
{
uint8_t v_res_1892_; lean_object* v_r_1893_; 
v_res_1892_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__6(v_00_u03b2_1889_, v_a_1890_, v_x_1891_);
lean_dec(v_x_1891_);
lean_dec_ref(v_a_1890_);
v_r_1893_ = lean_box(v_res_1892_);
return v_r_1893_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7(lean_object* v_00_u03b2_1894_, lean_object* v_data_1895_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7___redArg(v_data_1895_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_1897_, lean_object* v_a_1898_, lean_object* v_b_1899_, lean_object* v_x_1900_){
_start:
{
lean_object* v___x_1901_; 
v___x_1901_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__8___redArg(v_a_1898_, v_b_1899_, v_x_1900_);
return v___x_1901_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8(lean_object* v_00_u03b2_1902_, lean_object* v_i_1903_, lean_object* v_source_1904_, lean_object* v_target_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8___redArg(v_i_1903_, v_source_1904_, v_target_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8_spec__9(lean_object* v_00_u03b2_1907_, lean_object* v_x_1908_, lean_object* v_x_1909_){
_start:
{
lean_object* v___x_1910_; 
v___x_1910_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Expr_checkMaxShared_spec__1_spec__3_spec__7_spec__8_spec__9___redArg(v_x_1908_, v_x_1909_);
return v___x_1910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_checkMaxShared(lean_object* v_mvarId_1911_, lean_object* v_msg_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_){
_start:
{
lean_object* v___y_1920_; uint8_t v___y_1921_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1911_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
v___y_1920_ = _res.v0;
v___y_1921_ = _res.v1;
}
if (v___y_1921_ == 0)
{
lean_object* v_type_1922_; 
v_type_1922_ = lean_ctor_get(v___y_1920_, 2);
lean_inc_ref(v_type_1922_);
lean_dec(v___y_1920_);
return l_Lean_Expr_checkMaxShared(v_type_1922_, v_msg_1912_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
}
else
{
uint8_t v_tag_1925_; 
lean_dec_ref(v_msg_1912_);
v_tag_1925_ = 1;
struct lean_results_1 _res = {v___y_1920_, v_tag_1925_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_checkMaxShared___boxed(lean_object* v_mvarId_1926_, lean_object* v_msg_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_){
_start:
{
lean_object* v_res_1935_; 
{
struct lean_results_1 _res = l_Lean_MVarId_checkMaxShared(v_mvarId_1926_, v_msg_1927_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_);
v_res_1935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1935_, 0, _res.v0);
}
lean_dec(v_a_1933_);
lean_dec_ref(v_a_1932_);
lean_dec(v_a_1931_);
lean_dec_ref(v_a_1930_);
lean_dec(v_a_1929_);
lean_dec_ref(v_a_1928_);
return v_res_1935_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized_spec__0(lean_object* v_x_1936_){
_start:
{
if (!lean_is_scalar(v_x_1936_))
{
lean_object* v_head_1938_; lean_object* v_tail_1939_; uint8_t v___x_1940_; 
v_head_1938_ = lean_ctor_get(v_x_1936_, 0);
v_tail_1939_ = lean_ctor_get(v_x_1936_, 1);
v___x_1940_ = l_Lean_Level_isAlreadyNormalizedCheap(v_head_1938_);
if (v___x_1940_ == 0)
{
uint8_t v___x_1941_; 
v___x_1941_ = 1;
return v___x_1941_;
}
else
{
v_x_1936_ = v_tail_1939_;
goto _start;
}
}
else
{
uint8_t v___x_1937_; 
v___x_1937_ = 0;
return v___x_1937_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized_spec__0___boxed(lean_object* v_x_1943_){
_start:
{
uint8_t v_res_1944_; lean_object* v_r_1945_; 
v_res_1944_ = l_List_any___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized_spec__0(v_x_1943_);
lean_dec(v_x_1943_);
v_r_1945_ = lean_box(v_res_1944_);
return v_r_1945_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___lam__0(lean_object* v_x_1946_){
_start:
{
switch(lean_ptr_tag(v_x_1946_))
{
case 4:
{
lean_object* v_us_1947_; uint8_t v___x_1948_; 
v_us_1947_ = lean_ctor_get(v_x_1946_, 1);
v___x_1948_ = l_List_any___at___00__private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized_spec__0(v_us_1947_);
return v___x_1948_;
}
case 3:
{
lean_object* v_u_1949_; uint8_t v___x_1950_; 
v_u_1949_ = lean_ctor_get(v_x_1946_, 0);
v___x_1950_ = l_Lean_Level_isAlreadyNormalizedCheap(v_u_1949_);
if (v___x_1950_ == 0)
{
uint8_t v___x_1951_; 
v___x_1951_ = 1;
return v___x_1951_;
}
else
{
uint8_t v___x_1952_; 
v___x_1952_ = 0;
return v___x_1952_;
}
}
default: 
{
uint8_t v___x_1953_; 
v___x_1953_ = 0;
return v___x_1953_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___lam__0___boxed(lean_object* v_x_1954_){
_start:
{
uint8_t v_res_1955_; lean_object* v_r_1956_; 
v_res_1955_ = l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___lam__0(v_x_1954_);
lean_dec_ref(v_x_1954_);
v_r_1956_ = lean_box(v_res_1955_);
return v_r_1956_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized(lean_object* v_e_1958_){
_start:
{
lean_object* v___f_1959_; lean_object* v___x_1960_; 
v___f_1959_ = ((lean_object*)(l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___closed__0));
v___x_1960_ = lean_find_expr(v___f_1959_, v_e_1958_);
if (!lean_is_scalar(v___x_1960_))
{
uint8_t v___x_1962_; 
lean_dec_ref_known(v___x_1960_, 1);
v___x_1962_ = 0;
return v___x_1962_;
}
else
{
uint8_t v___x_1961_; 
v___x_1961_ = 1;
return v___x_1961_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized___boxed(lean_object* v_e_1963_){
_start:
{
uint8_t v_res_1964_; lean_object* v_r_1965_; 
v_res_1964_ = l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized(v_e_1963_);
lean_dec_ref(v_e_1963_);
v_r_1965_ = lean_box(v_res_1964_);
return v_r_1965_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_normalizeLevels_spec__0(lean_object* v_a_1966_, lean_object* v_a_1967_){
_start:
{
if (!lean_is_scalar(v_a_1966_))
{
lean_object* v_head_1969_; lean_object* v_tail_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1979_; 
v_head_1969_ = lean_ctor_get(v_a_1966_, 0);
v_tail_1970_ = lean_ctor_get(v_a_1966_, 1);
v_isSharedCheck_1979_ = !lean_is_exclusive(v_a_1966_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1972_ = v_a_1966_;
v_isShared_1973_ = v_isSharedCheck_1979_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_tail_1970_);
lean_inc(v_head_1969_);
lean_dec(v_a_1966_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1979_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1974_; lean_object* v___x_1976_; 
v___x_1974_ = l_Lean_Level_normalize(v_head_1969_);
lean_dec(v_head_1969_);
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 1, v_a_1967_);
lean_ctor_set(v___x_1972_, 0, v___x_1974_);
v___x_1976_ = v___x_1972_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v___x_1974_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v_a_1967_);
v___x_1976_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
v_a_1966_ = v_tail_1970_;
v_a_1967_ = v___x_1976_;
goto _start;
}
}
}
else
{
lean_object* v___x_1968_; 
v___x_1968_ = l_List_reverse___redArg(v_a_1967_);
return v___x_1968_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_normalizeLevels___lam__0(lean_object* v_e_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
lean_object* v___y_1987_; lean_object* v___y_1991_; 
switch(lean_ptr_tag(v_e_1982_))
{
case 3:
{
lean_object* v_u_1994_; lean_object* v___x_1995_; size_t v___x_1996_; size_t v___x_1997_; uint8_t v___x_1998_; 
v_u_1994_ = lean_ctor_get(v_e_1982_, 0);
v___x_1995_ = l_Lean_Level_normalize(v_u_1994_);
v___x_1996_ = lean_ptr_addr(v_u_1994_);
v___x_1997_ = lean_ptr_addr(v___x_1995_);
v___x_1998_ = lean_usize_dec_eq(v___x_1996_, v___x_1997_);
if (v___x_1998_ == 0)
{
lean_object* v___x_1999_; 
lean_dec_ref_known(v_e_1982_, 1);
v___x_1999_ = l_Lean_Expr_sort___override(v___x_1995_);
v___y_1987_ = v___x_1999_;
goto v___jp_1986_;
}
else
{
lean_dec(v___x_1995_);
v___y_1987_ = v_e_1982_;
goto v___jp_1986_;
}
}
case 4:
{
lean_object* v_declName_2000_; lean_object* v_us_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; uint8_t v___x_2004_; 
v_declName_2000_ = lean_ctor_get(v_e_1982_, 0);
v_us_2001_ = lean_ctor_get(v_e_1982_, 1);
v___x_2002_ = lean_box(0);
lean_inc(v_us_2001_);
v___x_2003_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_normalizeLevels_spec__0(v_us_2001_, v___x_2002_);
v___x_2004_ = l_ptrEqList___redArg(v_us_2001_, v___x_2003_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; 
lean_inc(v_declName_2000_);
lean_dec_ref_known(v_e_1982_, 2);
v___x_2005_ = l_Lean_Expr_const___override(v_declName_2000_, v___x_2003_);
v___y_1991_ = v___x_2005_;
goto v___jp_1990_;
}
else
{
lean_dec(v___x_2003_);
v___y_1991_ = v_e_1982_;
goto v___jp_1990_;
}
}
default: 
{
lean_object* v___x_2006_; uint8_t v_tag_2007_; 
lean_dec_ref(v_e_1982_);
v___x_2006_ = ((lean_object*)(l_Lean_Meta_Sym_normalizeLevels___lam__0___closed__0));
v_tag_2007_ = 0;
struct lean_results_1 _res = {v___x_2006_, v_tag_2007_};
return _res;
}
}
v___jp_1986_:
{
lean_object* v___x_1988_; uint8_t v_tag_1989_; 
v___x_1988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1988_, 0, v___y_1987_);
v_tag_1989_ = 0;
struct lean_results_1 _res = {v___x_1988_, v_tag_1989_};
return _res;
}
v___jp_1990_:
{
lean_object* v___x_1992_; uint8_t v_tag_1993_; 
v___x_1992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1992_, 0, v___y_1991_);
v_tag_1993_ = 0;
struct lean_results_1 _res = {v___x_1992_, v_tag_1993_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_normalizeLevels___lam__0___boxed(lean_object* v_e_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_){
_start:
{
lean_object* v_res_2012_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_normalizeLevels___lam__0(v_e_2008_, v___y_2009_, v___y_2010_);
v_res_2012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2012_, 0, _res.v0);
}
lean_dec(v___y_2010_);
lean_dec_ref(v___y_2009_);
return v_res_2012_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_normalizeLevels___lam__1(lean_object* v_e_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_){
_start:
{
lean_object* v___x_2017_; uint8_t v_tag_2018_; 
v___x_2017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2017_, 0, v_e_2013_);
v_tag_2018_ = 0;
struct lean_results_1 _res = {v___x_2017_, v_tag_2018_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_normalizeLevels___lam__1___boxed(lean_object* v_e_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_){
_start:
{
lean_object* v_res_2023_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_normalizeLevels___lam__1(v_e_2019_, v___y_2020_, v___y_2021_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__12___redArg(lean_object* v_a_2024_, lean_object* v_b_2025_, lean_object* v_x_2026_){
_start:
{
if (!lean_is_scalar(v_x_2026_))
{
lean_object* v_key_2027_; lean_object* v_value_2028_; lean_object* v_tail_2029_; lean_object* v___x_2031_; uint8_t v_isShared_2032_; uint8_t v_isSharedCheck_2041_; 
v_key_2027_ = lean_ctor_get(v_x_2026_, 0);
v_value_2028_ = lean_ctor_get(v_x_2026_, 1);
v_tail_2029_ = lean_ctor_get(v_x_2026_, 2);
v_isSharedCheck_2041_ = !lean_is_exclusive(v_x_2026_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2031_ = v_x_2026_;
v_isShared_2032_ = v_isSharedCheck_2041_;
goto v_resetjp_2030_;
}
else
{
lean_inc(v_tail_2029_);
lean_inc(v_value_2028_);
lean_inc(v_key_2027_);
lean_dec(v_x_2026_);
v___x_2031_ = lean_box(0);
v_isShared_2032_ = v_isSharedCheck_2041_;
goto v_resetjp_2030_;
}
v_resetjp_2030_:
{
uint8_t v___x_2033_; 
v___x_2033_ = l_Lean_ExprStructEq_beq(v_key_2027_, v_a_2024_);
if (v___x_2033_ == 0)
{
lean_object* v___x_2034_; lean_object* v___x_2036_; 
v___x_2034_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__12___redArg(v_a_2024_, v_b_2025_, v_tail_2029_);
if (v_isShared_2032_ == 0)
{
lean_ctor_set(v___x_2031_, 2, v___x_2034_);
v___x_2036_ = v___x_2031_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_key_2027_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v_value_2028_);
lean_ctor_set(v_reuseFailAlloc_2037_, 2, v___x_2034_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
else
{
lean_object* v___x_2039_; 
lean_dec(v_value_2028_);
lean_dec(v_key_2027_);
if (v_isShared_2032_ == 0)
{
lean_ctor_set(v___x_2031_, 1, v_b_2025_);
lean_ctor_set(v___x_2031_, 0, v_a_2024_);
v___x_2039_ = v___x_2031_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_a_2024_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_b_2025_);
lean_ctor_set(v_reuseFailAlloc_2040_, 2, v_tail_2029_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
}
else
{
lean_dec(v_b_2025_);
lean_dec_ref(v_a_2024_);
return v_x_2026_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___redArg(lean_object* v_a_2042_, lean_object* v_x_2043_){
_start:
{
if (!lean_is_scalar(v_x_2043_))
{
lean_object* v_key_2045_; lean_object* v_tail_2046_; uint8_t v___x_2047_; 
v_key_2045_ = lean_ctor_get(v_x_2043_, 0);
v_tail_2046_ = lean_ctor_get(v_x_2043_, 2);
v___x_2047_ = l_Lean_ExprStructEq_beq(v_key_2045_, v_a_2042_);
if (v___x_2047_ == 0)
{
v_x_2043_ = v_tail_2046_;
goto _start;
}
else
{
return v___x_2047_;
}
}
else
{
uint8_t v___x_2044_; 
v___x_2044_ = 0;
return v___x_2044_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___redArg___boxed(lean_object* v_a_2049_, lean_object* v_x_2050_){
_start:
{
uint8_t v_res_2051_; lean_object* v_r_2052_; 
v_res_2051_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___redArg(v_a_2049_, v_x_2050_);
lean_dec(v_x_2050_);
lean_dec_ref(v_a_2049_);
v_r_2052_ = lean_box(v_res_2051_);
return v_r_2052_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12_spec__13___redArg(lean_object* v_x_2053_, lean_object* v_x_2054_){
_start:
{
if (!lean_is_scalar(v_x_2054_))
{
lean_object* v_key_2055_; lean_object* v_value_2056_; lean_object* v_tail_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2080_; 
v_key_2055_ = lean_ctor_get(v_x_2054_, 0);
v_value_2056_ = lean_ctor_get(v_x_2054_, 1);
v_tail_2057_ = lean_ctor_get(v_x_2054_, 2);
v_isSharedCheck_2080_ = !lean_is_exclusive(v_x_2054_);
if (v_isSharedCheck_2080_ == 0)
{
v___x_2059_ = v_x_2054_;
v_isShared_2060_ = v_isSharedCheck_2080_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_tail_2057_);
lean_inc(v_value_2056_);
lean_inc(v_key_2055_);
lean_dec(v_x_2054_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2080_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2061_; uint64_t v___x_2062_; uint64_t v___x_2063_; uint64_t v___x_2064_; uint64_t v_fold_2065_; uint64_t v___x_2066_; uint64_t v___x_2067_; uint64_t v___x_2068_; size_t v___x_2069_; size_t v___x_2070_; size_t v___x_2071_; size_t v___x_2072_; size_t v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2076_; 
v___x_2061_ = lean_array_get_size(v_x_2053_);
v___x_2062_ = l_Lean_ExprStructEq_hash(v_key_2055_);
v___x_2063_ = 32ULL;
v___x_2064_ = lean_uint64_shift_right(v___x_2062_, v___x_2063_);
v_fold_2065_ = lean_uint64_xor(v___x_2062_, v___x_2064_);
v___x_2066_ = 16ULL;
v___x_2067_ = lean_uint64_shift_right(v_fold_2065_, v___x_2066_);
v___x_2068_ = lean_uint64_xor(v_fold_2065_, v___x_2067_);
v___x_2069_ = lean_uint64_to_usize(v___x_2068_);
v___x_2070_ = lean_usize_of_nat(v___x_2061_);
v___x_2071_ = ((size_t)1ULL);
v___x_2072_ = lean_usize_sub(v___x_2070_, v___x_2071_);
v___x_2073_ = lean_usize_land(v___x_2069_, v___x_2072_);
v___x_2074_ = lean_array_uget_borrowed(v_x_2053_, v___x_2073_);
lean_inc(v___x_2074_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 2, v___x_2074_);
v___x_2076_ = v___x_2059_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v_key_2055_);
lean_ctor_set(v_reuseFailAlloc_2079_, 1, v_value_2056_);
lean_ctor_set(v_reuseFailAlloc_2079_, 2, v___x_2074_);
v___x_2076_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
lean_object* v___x_2077_; 
v___x_2077_ = lean_array_uset(v_x_2053_, v___x_2073_, v___x_2076_);
v_x_2053_ = v___x_2077_;
v_x_2054_ = v_tail_2057_;
goto _start;
}
}
}
else
{
return v_x_2053_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12___redArg(lean_object* v_i_2081_, lean_object* v_source_2082_, lean_object* v_target_2083_){
_start:
{
lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2084_ = lean_array_get_size(v_source_2082_);
v___x_2085_ = lean_nat_dec_lt(v_i_2081_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_dec_ref(v_source_2082_);
lean_dec(v_i_2081_);
return v_target_2083_;
}
else
{
lean_object* v_xs_2086_; lean_object* v_es_2087_; lean_object* v___x_2088_; lean_object* v_source_2089_; lean_object* v_target_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v_xs_2086_ = lean_ensure_exclusive_array(v_source_2082_);
v_es_2087_ = lean_array_fget_borrowed(v_xs_2086_, v_i_2081_);
v___x_2088_ = lean_box(0);
v_source_2089_ = lean_array_fset_exclusive_no_dec(v_xs_2086_, v_i_2081_, v___x_2088_);
v_target_2090_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12_spec__13___redArg(v_target_2083_, v_es_2087_);
v___x_2091_ = lean_unsigned_to_nat(1u);
v___x_2092_ = lean_nat_add(v_i_2081_, v___x_2091_);
lean_dec(v_i_2081_);
v_i_2081_ = v___x_2092_;
v_source_2082_ = v_source_2089_;
v_target_2083_ = v_target_2090_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11___redArg(lean_object* v_data_2094_){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v_nbuckets_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2095_ = lean_array_get_size(v_data_2094_);
v___x_2096_ = lean_unsigned_to_nat(2u);
v_nbuckets_2097_ = lean_nat_mul(v___x_2095_, v___x_2096_);
v___x_2098_ = lean_unsigned_to_nat(0u);
v___x_2099_ = lean_box(0);
v___x_2100_ = lean_mk_array(v_nbuckets_2097_, v___x_2099_);
v___x_2101_ = lean_array_propagate_mark(v_data_2094_, v___x_2100_);
v___x_2102_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12___redArg(v___x_2098_, v_data_2094_, v___x_2101_);
return v___x_2102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6___redArg(lean_object* v_m_2103_, lean_object* v_a_2104_, lean_object* v_b_2105_){
_start:
{
lean_object* v_size_2106_; lean_object* v_buckets_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2150_; 
v_size_2106_ = lean_ctor_get(v_m_2103_, 0);
v_buckets_2107_ = lean_ctor_get(v_m_2103_, 1);
v_isSharedCheck_2150_ = !lean_is_exclusive(v_m_2103_);
if (v_isSharedCheck_2150_ == 0)
{
v___x_2109_ = v_m_2103_;
v_isShared_2110_ = v_isSharedCheck_2150_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_buckets_2107_);
lean_inc(v_size_2106_);
lean_dec(v_m_2103_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2150_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v___x_2111_; uint64_t v___x_2112_; uint64_t v___x_2113_; uint64_t v___x_2114_; uint64_t v_fold_2115_; uint64_t v___x_2116_; uint64_t v___x_2117_; uint64_t v___x_2118_; size_t v___x_2119_; size_t v___x_2120_; size_t v___x_2121_; size_t v___x_2122_; size_t v___x_2123_; lean_object* v_bkt_2124_; uint8_t v___x_2125_; 
v___x_2111_ = lean_array_get_size(v_buckets_2107_);
v___x_2112_ = l_Lean_ExprStructEq_hash(v_a_2104_);
v___x_2113_ = 32ULL;
v___x_2114_ = lean_uint64_shift_right(v___x_2112_, v___x_2113_);
v_fold_2115_ = lean_uint64_xor(v___x_2112_, v___x_2114_);
v___x_2116_ = 16ULL;
v___x_2117_ = lean_uint64_shift_right(v_fold_2115_, v___x_2116_);
v___x_2118_ = lean_uint64_xor(v_fold_2115_, v___x_2117_);
v___x_2119_ = lean_uint64_to_usize(v___x_2118_);
v___x_2120_ = lean_usize_of_nat(v___x_2111_);
v___x_2121_ = ((size_t)1ULL);
v___x_2122_ = lean_usize_sub(v___x_2120_, v___x_2121_);
v___x_2123_ = lean_usize_land(v___x_2119_, v___x_2122_);
v_bkt_2124_ = lean_array_uget_borrowed(v_buckets_2107_, v___x_2123_);
v___x_2125_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___redArg(v_a_2104_, v_bkt_2124_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2126_; lean_object* v_size_x27_2127_; lean_object* v___x_2128_; lean_object* v_buckets_x27_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; uint8_t v___x_2135_; 
v___x_2126_ = lean_unsigned_to_nat(1u);
v_size_x27_2127_ = lean_nat_add(v_size_2106_, v___x_2126_);
lean_dec(v_size_2106_);
lean_inc(v_bkt_2124_);
v___x_2128_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2128_, 0, v_a_2104_);
lean_ctor_set(v___x_2128_, 1, v_b_2105_);
lean_ctor_set(v___x_2128_, 2, v_bkt_2124_);
v_buckets_x27_2129_ = lean_array_uset(v_buckets_2107_, v___x_2123_, v___x_2128_);
v___x_2130_ = lean_unsigned_to_nat(4u);
v___x_2131_ = lean_nat_mul(v_size_x27_2127_, v___x_2130_);
v___x_2132_ = lean_unsigned_to_nat(3u);
v___x_2133_ = lean_nat_div(v___x_2131_, v___x_2132_);
lean_dec(v___x_2131_);
v___x_2134_ = lean_array_get_size(v_buckets_x27_2129_);
v___x_2135_ = lean_nat_dec_le(v___x_2133_, v___x_2134_);
lean_dec(v___x_2133_);
if (v___x_2135_ == 0)
{
lean_object* v_val_2136_; lean_object* v___x_2138_; 
v_val_2136_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11___redArg(v_buckets_x27_2129_);
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 1, v_val_2136_);
lean_ctor_set(v___x_2109_, 0, v_size_x27_2127_);
v___x_2138_ = v___x_2109_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v_size_x27_2127_);
lean_ctor_set(v_reuseFailAlloc_2139_, 1, v_val_2136_);
v___x_2138_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
return v___x_2138_;
}
}
else
{
lean_object* v___x_2141_; 
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 1, v_buckets_x27_2129_);
lean_ctor_set(v___x_2109_, 0, v_size_x27_2127_);
v___x_2141_ = v___x_2109_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_size_x27_2127_);
lean_ctor_set(v_reuseFailAlloc_2142_, 1, v_buckets_x27_2129_);
v___x_2141_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
return v___x_2141_;
}
}
}
else
{
lean_object* v___x_2143_; lean_object* v_buckets_x27_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2148_; 
lean_inc(v_bkt_2124_);
v___x_2143_ = lean_box(0);
v_buckets_x27_2144_ = lean_array_uset(v_buckets_2107_, v___x_2123_, v___x_2143_);
v___x_2145_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__12___redArg(v_a_2104_, v_b_2105_, v_bkt_2124_);
v___x_2146_ = lean_array_uset(v_buckets_x27_2144_, v___x_2123_, v___x_2145_);
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 1, v___x_2146_);
v___x_2148_ = v___x_2109_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_size_2106_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v___x_2146_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__2(lean_object* v_a_2151_, lean_object* v_e_2152_, lean_object* v_a_2153_){
_start:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2155_ = lean_st_ref_take(v_a_2151_);
v___x_2156_ = lean_box(0);
v___x_2157_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6___redArg(v___x_2155_, v_e_2152_, v_a_2153_);
v___x_2158_ = lean_st_ref_put(v_a_2151_, v___x_2157_);
return v___x_2156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__2___boxed(lean_object* v_a_2159_, lean_object* v_e_2160_, lean_object* v_a_2161_, lean_object* v___y_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__2(v_a_2159_, v_e_2160_, v_a_2161_);
lean_dec(v_a_2159_);
return v_res_2163_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2164_ = lean_box(0);
v___x_2165_ = l_Lean_interruptExceptionId;
v___x_2166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2166_, 0, v___x_2165_);
lean_ctor_set(v___x_2166_, 1, v___x_2164_);
return v___x_2166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg(){
_start:
{
lean_object* v___x_2168_; uint8_t v_tag_2169_; 
v___x_2168_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___closed__0);
v_tag_2169_ = 1;
struct lean_results_1 _res = {v___x_2168_, v_tag_2169_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg___boxed(lean_object* v___y_2170_){
_start:
{
lean_object* v_res_2171_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg();
v_res_2171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2171_, 0, _res.v0);
}
return v_res_2171_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = l_Lean_maxRecDepthErrorMessage;
v___x_2178_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2177_);
return v___x_2178_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__4(void){
_start:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2179_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__3);
v___x_2180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2179_);
return v___x_2180_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; 
v___x_2181_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__4);
v___x_2182_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__2));
v___x_2183_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2183_, 0, v___x_2182_);
lean_ctor_set(v___x_2183_, 1, v___x_2181_);
return v___x_2183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg(lean_object* v_ref_2184_){
_start:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; uint8_t v_tag_2188_; 
v___x_2186_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___closed__5);
v___x_2187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2187_, 0, v_ref_2184_);
lean_ctor_set(v___x_2187_, 1, v___x_2186_);
v_tag_2188_ = 1;
struct lean_results_1 _res = {v___x_2187_, v_tag_2188_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg___boxed(lean_object* v_ref_2189_, lean_object* v___y_2190_){
_start:
{
lean_object* v_res_2191_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg(v_ref_2189_);
v_res_2191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2191_, 0, _res.v0);
}
return v_res_2191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___redArg(lean_object* v_x_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
lean_object* v___y_2198_; uint8_t v___y_2202_; lean_object* v___y_2203_; uint8_t v___y_2204_; uint8_t v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; uint16_t v___y_2208_; lean_object* v_toCold_2213_; lean_object* v_currRecDepth_2214_; lean_object* v_ref_2215_; uint16_t v_optionFlags_2216_; uint8_t v_suppressElabErrors_2217_; uint8_t v_checkDeprecated_2218_; uint8_t v_isRecordingDeps_2219_; lean_object* v_maxRecDepth_2220_; lean_object* v_cancelTk_x3f_2221_; 
v_toCold_2213_ = lean_ctor_get(v___y_2194_, 0);
v_currRecDepth_2214_ = lean_ctor_get(v___y_2194_, 1);
v_ref_2215_ = lean_ctor_get(v___y_2194_, 2);
v_optionFlags_2216_ = lean_ctor_get_uint16(v___y_2194_, sizeof(void*)*3);
v_suppressElabErrors_2217_ = lean_ctor_get_uint8(v___y_2194_, sizeof(void*)*3 + 2);
v_checkDeprecated_2218_ = lean_ctor_get_uint8(v___y_2194_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2219_ = lean_ctor_get_uint8(v___y_2194_, sizeof(void*)*3 + 4);
v_maxRecDepth_2220_ = lean_ctor_get(v_toCold_2213_, 3);
v_cancelTk_x3f_2221_ = lean_ctor_get(v_toCold_2213_, 10);
if (lean_obj_tag(v_cancelTk_x3f_2221_) == 1)
{
lean_object* v_val_2227_; uint8_t v___x_2228_; 
v_val_2227_ = lean_ctor_get(v_cancelTk_x3f_2221_, 0);
v___x_2228_ = l_IO_CancelToken_isSet(v_val_2227_);
if (v___x_2228_ == 0)
{
goto v___jp_2222_;
}
else
{
lean_object* v___y_2229_; uint8_t v___y_2230_; uint8_t v_tag_2231_; 
lean_dec_ref(v_x_2192_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg();
v___y_2229_ = _res.v0;
v___y_2230_ = _res.v1;
}
v_tag_2231_ = 1;
struct lean_results_1 _res = {v___y_2229_, v_tag_2231_};
return _res;
}
}
else
{
goto v___jp_2222_;
}
v___jp_2197_:
{
if (lean_ptr_tag(v___y_2198_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2198_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2198_);
lean_dec_ref(v___y_2198_);
return _res;
}
else
{
lean_object* v_a_2199_; uint8_t v_tag_2200_; 
v_a_2199_ = lean_ctor_get(v___y_2198_, 0);
lean_inc(v_a_2199_);
lean_dec_ref_known(v___y_2198_, 1);
v_tag_2200_ = 1;
struct lean_results_1 _res = {v_a_2199_, v_tag_2200_};
return _res;
}
}
v___jp_2201_:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2209_ = lean_unsigned_to_nat(1u);
v___x_2210_ = lean_nat_add(v___y_2207_, v___x_2209_);
lean_inc_ref(v___y_2206_);
v___x_2211_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2211_, 0, v___y_2206_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
lean_ctor_set(v___x_2211_, 2, v___y_2203_);
lean_ctor_set_uint16(v___x_2211_, sizeof(void*)*3, v___y_2208_);
lean_ctor_set_uint8(v___x_2211_, sizeof(void*)*3 + 2, v___y_2204_);
lean_ctor_set_uint8(v___x_2211_, sizeof(void*)*3 + 3, v___y_2202_);
lean_ctor_set_uint8(v___x_2211_, sizeof(void*)*3 + 4, v___y_2205_);
lean_inc(v___y_2195_);
lean_inc(v___y_2193_);
v___x_2212_ = lean_apply_4(v_x_2192_, v___y_2193_, v___x_2211_, v___y_2195_, lean_box(0));
v___y_2198_ = v___x_2212_;
goto v___jp_2197_;
}
v___jp_2222_:
{
lean_object* v___x_2223_; uint8_t v___x_2224_; 
v___x_2223_ = lean_unsigned_to_nat(0u);
v___x_2224_ = lean_nat_dec_eq(v_maxRecDepth_2220_, v___x_2223_);
if (v___x_2224_ == 0)
{
uint8_t v___x_2225_; 
v___x_2225_ = lean_nat_dec_eq(v_currRecDepth_2214_, v_maxRecDepth_2220_);
if (v___x_2225_ == 0)
{
lean_inc(v_ref_2215_);
v___y_2202_ = v_checkDeprecated_2218_;
v___y_2203_ = v_ref_2215_;
v___y_2204_ = v_suppressElabErrors_2217_;
v___y_2205_ = v_isRecordingDeps_2219_;
v___y_2206_ = v_toCold_2213_;
v___y_2207_ = v_currRecDepth_2214_;
v___y_2208_ = v_optionFlags_2216_;
goto v___jp_2201_;
}
else
{
lean_object* v___x_2226_; 
lean_dec_ref(v_x_2192_);
lean_inc(v_ref_2215_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg(v_ref_2215_);
v___x_2226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2226_, 0, _res.v0);
}
v___y_2198_ = v___x_2226_;
goto v___jp_2197_;
}
}
else
{
lean_inc(v_ref_2215_);
v___y_2202_ = v_checkDeprecated_2218_;
v___y_2203_ = v_ref_2215_;
v___y_2204_ = v_suppressElabErrors_2217_;
v___y_2205_ = v_isRecordingDeps_2219_;
v___y_2206_ = v_toCold_2213_;
v___y_2207_ = v_currRecDepth_2214_;
v___y_2208_ = v_optionFlags_2216_;
goto v___jp_2201_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___redArg___boxed(lean_object* v_x_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_){
_start:
{
lean_object* v_res_2237_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___redArg(v_x_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
v_res_2237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2237_, 0, _res.v0);
}
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
return v_res_2237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__0(lean_object* v_00_u03b1_2238_, lean_object* v_x_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v___x_2243_; uint8_t v_tag_2244_; 
v___x_2243_ = lean_apply_1(v_x_2239_, lean_box(0));
v_tag_2244_ = 0;
struct lean_results_1 _res = {v___x_2243_, v_tag_2244_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__0___boxed(lean_object* v_00_u03b1_2245_, lean_object* v_x_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_){
_start:
{
lean_object* v_res_2250_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__0(v_00_u03b1_2245_, v_x_2246_, v___y_2247_, v___y_2248_);
v_res_2250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2250_, 0, _res.v0);
}
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
return v_res_2250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_a_2251_, lean_object* v_x_2252_){
_start:
{
if (!lean_is_scalar(v_x_2252_))
{
lean_object* v_key_2254_; lean_object* v_value_2255_; lean_object* v_tail_2256_; uint8_t v___x_2257_; 
v_key_2254_ = lean_ctor_get(v_x_2252_, 0);
v_value_2255_ = lean_ctor_get(v_x_2252_, 1);
v_tail_2256_ = lean_ctor_get(v_x_2252_, 2);
v___x_2257_ = l_Lean_ExprStructEq_beq(v_key_2254_, v_a_2251_);
if (v___x_2257_ == 0)
{
v_x_2252_ = v_tail_2256_;
goto _start;
}
else
{
lean_object* v___x_2259_; 
lean_inc(v_value_2255_);
v___x_2259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2259_, 0, v_value_2255_);
return v___x_2259_;
}
}
else
{
lean_object* v___x_2253_; 
v___x_2253_ = lean_box(0);
return v___x_2253_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_a_2260_, lean_object* v_x_2261_){
_start:
{
lean_object* v_res_2262_; 
v_res_2262_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___redArg(v_a_2260_, v_x_2261_);
lean_dec(v_x_2261_);
lean_dec_ref(v_a_2260_);
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___redArg(lean_object* v_m_2263_, lean_object* v_a_2264_){
_start:
{
lean_object* v_buckets_2265_; lean_object* v___x_2266_; uint64_t v___x_2267_; uint64_t v___x_2268_; uint64_t v___x_2269_; uint64_t v_fold_2270_; uint64_t v___x_2271_; uint64_t v___x_2272_; uint64_t v___x_2273_; size_t v___x_2274_; size_t v___x_2275_; size_t v___x_2276_; size_t v___x_2277_; size_t v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; 
v_buckets_2265_ = lean_ctor_get(v_m_2263_, 1);
v___x_2266_ = lean_array_get_size(v_buckets_2265_);
v___x_2267_ = l_Lean_ExprStructEq_hash(v_a_2264_);
v___x_2268_ = 32ULL;
v___x_2269_ = lean_uint64_shift_right(v___x_2267_, v___x_2268_);
v_fold_2270_ = lean_uint64_xor(v___x_2267_, v___x_2269_);
v___x_2271_ = 16ULL;
v___x_2272_ = lean_uint64_shift_right(v_fold_2270_, v___x_2271_);
v___x_2273_ = lean_uint64_xor(v_fold_2270_, v___x_2272_);
v___x_2274_ = lean_uint64_to_usize(v___x_2273_);
v___x_2275_ = lean_usize_of_nat(v___x_2266_);
v___x_2276_ = ((size_t)1ULL);
v___x_2277_ = lean_usize_sub(v___x_2275_, v___x_2276_);
v___x_2278_ = lean_usize_land(v___x_2274_, v___x_2277_);
v___x_2279_ = lean_array_uget_borrowed(v_buckets_2265_, v___x_2278_);
v___x_2280_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___redArg(v_a_2264_, v___x_2279_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_m_2281_, lean_object* v_a_2282_){
_start:
{
lean_object* v_res_2283_; 
v_res_2283_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___redArg(v_m_2281_, v_a_2282_);
lean_dec_ref(v_a_2282_);
lean_dec_ref(v_m_2281_);
return v_res_2283_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__4(lean_object* v_pre_2285_, lean_object* v_post_2286_, size_t v_sz_2287_, size_t v_i_2288_, lean_object* v_bs_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_){
_start:
{
uint8_t v___x_2294_; 
v___x_2294_ = lean_usize_dec_lt(v_i_2288_, v_sz_2287_);
if (v___x_2294_ == 0)
{
uint8_t v_tag_2295_; 
lean_dec_ref(v_post_2286_);
lean_dec_ref(v_pre_2285_);
v_tag_2295_ = 0;
struct lean_results_1 _res = {v_bs_2289_, v_tag_2295_};
return _res;
}
else
{
lean_object* v_v_2296_; lean_object* v___x_2297_; lean_object* v_bs_x27_2298_; lean_object* v___y_2299_; uint8_t v___y_2300_; 
v_v_2296_ = lean_array_uget(v_bs_2289_, v_i_2288_);
v___x_2297_ = lean_unsigned_to_nat(0u);
v_bs_x27_2298_ = lean_array_uset(v_bs_2289_, v_i_2288_, v___x_2297_);
lean_inc_ref(v_post_2286_);
lean_inc_ref(v_pre_2285_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2285_, v_post_2286_, v_v_2296_, v___y_2290_, v___y_2291_, v___y_2292_);
v___y_2299_ = _res.v0;
v___y_2300_ = _res.v1;
}
if (v___y_2300_ == 0)
{
size_t v___x_2301_; size_t v___x_2302_; lean_object* v___x_2303_; 
v___x_2301_ = ((size_t)1ULL);
v___x_2302_ = lean_usize_add(v_i_2288_, v___x_2301_);
v___x_2303_ = lean_array_uset(v_bs_x27_2298_, v_i_2288_, v___y_2299_);
v_i_2288_ = v___x_2302_;
v_bs_2289_ = v___x_2303_;
goto _start;
}
else
{
uint8_t v_tag_2306_; 
lean_dec_ref(v_bs_x27_2298_);
lean_dec_ref(v_post_2286_);
lean_dec_ref(v_pre_2285_);
v_tag_2306_ = 1;
struct lean_results_1 _res = {v___y_2299_, v_tag_2306_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1(lean_object* v___x_2309_, lean_object* v_pre_2310_, lean_object* v_e_2311_, lean_object* v_post_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_){
_start:
{
lean_object* v___y_2317_; uint8_t v___y_2318_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_2309_, v___y_2314_, v___y_2315_);
v___y_2317_ = _res.v0;
v___y_2318_ = _res.v1;
}
if (v___y_2318_ == 0)
{
lean_object* v___x_2319_; 
lean_dec(v___y_2317_);
lean_inc_ref(v_pre_2310_);
lean_inc(v___y_2315_);
lean_inc_ref(v___y_2314_);
lean_inc_ref(v_e_2311_);
v___x_2319_ = lean_apply_4(v_pre_2310_, v_e_2311_, v___y_2314_, v___y_2315_, lean_box(0));
if (lean_ptr_tag(v___x_2319_) == 0)
{
lean_object* v_a_2320_; lean_object* v___y_2322_; lean_object* v_f_2323_; lean_object* v_args_2324_; lean_object* v___y_2336_; 
v_a_2320_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_a_2320_);
lean_dec_ref_known(v___x_2319_, 1);
switch(lean_obj_tag(v_a_2320_))
{
case 0:
{
lean_object* v_e_2452_; uint8_t v_tag_2453_; 
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_e_2311_);
lean_dec_ref(v_pre_2310_);
v_e_2452_ = lean_ctor_get(v_a_2320_, 0);
lean_inc_ref(v_e_2452_);
lean_dec_ref_known(v_a_2320_, 1);
v_tag_2453_ = 0;
struct lean_results_1 _res = {v_e_2452_, v_tag_2453_};
return _res;
}
case 1:
{
lean_object* v_e_2454_; lean_object* v___y_2455_; uint8_t v___y_2456_; 
lean_dec_ref(v_e_2311_);
v_e_2454_ = lean_ctor_get(v_a_2320_, 0);
lean_inc_ref(v_e_2454_);
lean_dec_ref_known(v_a_2320_, 1);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_e_2454_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2455_ = _res.v0;
v___y_2456_ = _res.v1;
}
if (v___y_2456_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___y_2455_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2455_, v___y_2456_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_2459_; 
v_e_x3f_2459_ = lean_ctor_get(v_a_2320_, 0);
lean_inc(v_e_x3f_2459_);
lean_dec_ref_known(v_a_2320_, 1);
if (!lean_is_scalar(v_e_x3f_2459_))
{
lean_object* v_val_2460_; 
lean_dec_ref(v_e_2311_);
v_val_2460_ = lean_ctor_get(v_e_x3f_2459_, 0);
lean_inc(v_val_2460_);
lean_dec_ref_known(v_e_x3f_2459_, 1);
v___y_2336_ = v_val_2460_;
goto v___jp_2335_;
}
else
{
v___y_2336_ = v_e_2311_;
goto v___jp_2335_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2321_:
{
lean_object* v___y_2325_; uint8_t v___y_2326_; 
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_f_2323_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2325_ = _res.v0;
v___y_2326_ = _res.v1;
}
if (v___y_2326_ == 0)
{
size_t v_sz_2327_; size_t v___x_2328_; lean_object* v___y_2329_; uint8_t v___y_2330_; 
v_sz_2327_ = lean_array_size(v_args_2324_);
v___x_2328_ = ((size_t)0ULL);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__4(v_pre_2310_, v_post_2312_, v_sz_2327_, v___x_2328_, v_args_2324_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2329_ = _res.v0;
v___y_2330_ = _res.v1;
}
if (v___y_2330_ == 0)
{
lean_object* v___x_2331_; 
v___x_2331_ = l_Lean_Expr_updateAppN(v___y_2322_, v___y_2325_, v___y_2329_);
lean_dec(v___y_2329_);
lean_dec_ref(v___y_2322_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2331_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
uint8_t v_tag_2334_; 
lean_dec(v___y_2325_);
lean_dec_ref(v___y_2322_);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
v_tag_2334_ = 1;
struct lean_results_1 _res = {v___y_2329_, v_tag_2334_};
return _res;
}
}
else
{
lean_dec_ref(v_args_2324_);
lean_dec_ref(v___y_2322_);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2325_, v___y_2326_};
return _res;
}
}
v___jp_2335_:
{
switch(lean_ptr_tag(v___y_2336_))
{
case 7:
{
lean_object* v_binderName_2337_; lean_object* v_binderType_2338_; lean_object* v_body_2339_; uint8_t v_binderInfo_2340_; lean_object* v___y_2341_; uint8_t v___y_2342_; 
v_binderName_2337_ = lean_ctor_get(v___y_2336_, 0);
v_binderType_2338_ = lean_ctor_get(v___y_2336_, 1);
v_body_2339_ = lean_ctor_get(v___y_2336_, 2);
v_binderInfo_2340_ = lean_ctor_get_uint8(v___y_2336_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2338_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_binderType_2338_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2341_ = _res.v0;
v___y_2342_ = _res.v1;
}
if (v___y_2342_ == 0)
{
lean_object* v___y_2343_; uint8_t v___y_2344_; 
lean_inc_ref(v_body_2339_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_body_2339_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2343_ = _res.v0;
v___y_2344_ = _res.v1;
}
if (v___y_2344_ == 0)
{
size_t v___x_2345_; size_t v___x_2346_; uint8_t v___x_2347_; 
v___x_2345_ = lean_ptr_addr(v_binderType_2338_);
v___x_2346_ = lean_ptr_addr(v___y_2341_);
v___x_2347_ = lean_usize_dec_eq(v___x_2345_, v___x_2346_);
if (v___x_2347_ == 0)
{
lean_object* v___x_2348_; 
lean_inc(v_binderName_2337_);
lean_dec_ref_known(v___y_2336_, 3);
v___x_2348_ = l_Lean_Expr_forallE___override(v_binderName_2337_, v___y_2341_, v___y_2343_, v_binderInfo_2340_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2348_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
size_t v___x_2351_; size_t v___x_2352_; uint8_t v___x_2353_; 
v___x_2351_ = lean_ptr_addr(v_body_2339_);
v___x_2352_ = lean_ptr_addr(v___y_2343_);
v___x_2353_ = lean_usize_dec_eq(v___x_2351_, v___x_2352_);
if (v___x_2353_ == 0)
{
lean_object* v___x_2354_; 
lean_inc(v_binderName_2337_);
lean_dec_ref_known(v___y_2336_, 3);
v___x_2354_ = l_Lean_Expr_forallE___override(v_binderName_2337_, v___y_2341_, v___y_2343_, v_binderInfo_2340_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2354_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
uint8_t v___x_2357_; 
v___x_2357_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2340_, v_binderInfo_2340_);
if (v___x_2357_ == 0)
{
lean_object* v___x_2358_; 
lean_inc(v_binderName_2337_);
lean_dec_ref_known(v___y_2336_, 3);
v___x_2358_ = l_Lean_Expr_forallE___override(v_binderName_2337_, v___y_2341_, v___y_2343_, v_binderInfo_2340_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2358_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
lean_dec(v___y_2343_);
lean_dec(v___y_2341_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___y_2336_, v___y_2313_, v___y_2314_, v___y_2315_);
}
}
}
}
else
{
lean_dec(v___y_2341_);
lean_dec_ref_known(v___y_2336_, 3);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2343_, v___y_2344_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_2336_, 3);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2341_, v___y_2342_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_2363_; lean_object* v_binderType_2364_; lean_object* v_body_2365_; uint8_t v_binderInfo_2366_; lean_object* v___y_2367_; uint8_t v___y_2368_; 
v_binderName_2363_ = lean_ctor_get(v___y_2336_, 0);
v_binderType_2364_ = lean_ctor_get(v___y_2336_, 1);
v_body_2365_ = lean_ctor_get(v___y_2336_, 2);
v_binderInfo_2366_ = lean_ctor_get_uint8(v___y_2336_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2364_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_binderType_2364_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2367_ = _res.v0;
v___y_2368_ = _res.v1;
}
if (v___y_2368_ == 0)
{
lean_object* v___y_2369_; uint8_t v___y_2370_; 
lean_inc_ref(v_body_2365_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_body_2365_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2369_ = _res.v0;
v___y_2370_ = _res.v1;
}
if (v___y_2370_ == 0)
{
size_t v___x_2371_; size_t v___x_2372_; uint8_t v___x_2373_; 
v___x_2371_ = lean_ptr_addr(v_binderType_2364_);
v___x_2372_ = lean_ptr_addr(v___y_2367_);
v___x_2373_ = lean_usize_dec_eq(v___x_2371_, v___x_2372_);
if (v___x_2373_ == 0)
{
lean_object* v___x_2374_; 
lean_inc(v_binderName_2363_);
lean_dec_ref_known(v___y_2336_, 3);
v___x_2374_ = l_Lean_Expr_lam___override(v_binderName_2363_, v___y_2367_, v___y_2369_, v_binderInfo_2366_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2374_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
size_t v___x_2377_; size_t v___x_2378_; uint8_t v___x_2379_; 
v___x_2377_ = lean_ptr_addr(v_body_2365_);
v___x_2378_ = lean_ptr_addr(v___y_2369_);
v___x_2379_ = lean_usize_dec_eq(v___x_2377_, v___x_2378_);
if (v___x_2379_ == 0)
{
lean_object* v___x_2380_; 
lean_inc(v_binderName_2363_);
lean_dec_ref_known(v___y_2336_, 3);
v___x_2380_ = l_Lean_Expr_lam___override(v_binderName_2363_, v___y_2367_, v___y_2369_, v_binderInfo_2366_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2380_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
uint8_t v___x_2383_; 
v___x_2383_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2366_, v_binderInfo_2366_);
if (v___x_2383_ == 0)
{
lean_object* v___x_2384_; 
lean_inc(v_binderName_2363_);
lean_dec_ref_known(v___y_2336_, 3);
v___x_2384_ = l_Lean_Expr_lam___override(v_binderName_2363_, v___y_2367_, v___y_2369_, v_binderInfo_2366_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2384_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
lean_dec(v___y_2369_);
lean_dec(v___y_2367_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___y_2336_, v___y_2313_, v___y_2314_, v___y_2315_);
}
}
}
}
else
{
lean_dec(v___y_2367_);
lean_dec_ref_known(v___y_2336_, 3);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2369_, v___y_2370_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_2336_, 3);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2367_, v___y_2368_};
return _res;
}
}
case 8:
{
lean_object* v_declName_2389_; lean_object* v_type_2390_; lean_object* v_value_2391_; lean_object* v_body_2392_; uint8_t v_nondep_2393_; lean_object* v___y_2394_; uint8_t v___y_2395_; 
v_declName_2389_ = lean_ctor_get(v___y_2336_, 0);
v_type_2390_ = lean_ctor_get(v___y_2336_, 1);
v_value_2391_ = lean_ctor_get(v___y_2336_, 2);
v_body_2392_ = lean_ctor_get(v___y_2336_, 3);
v_nondep_2393_ = lean_ctor_get_uint8(v___y_2336_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2390_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_type_2390_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2394_ = _res.v0;
v___y_2395_ = _res.v1;
}
if (v___y_2395_ == 0)
{
lean_object* v___y_2396_; uint8_t v___y_2397_; 
lean_inc_ref(v_value_2391_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_value_2391_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2396_ = _res.v0;
v___y_2397_ = _res.v1;
}
if (v___y_2397_ == 0)
{
lean_object* v___y_2398_; uint8_t v___y_2399_; 
lean_inc_ref(v_body_2392_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_body_2392_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2398_ = _res.v0;
v___y_2399_ = _res.v1;
}
if (v___y_2399_ == 0)
{
size_t v___x_2400_; size_t v___x_2401_; uint8_t v___x_2402_; 
v___x_2400_ = lean_ptr_addr(v_type_2390_);
v___x_2401_ = lean_ptr_addr(v___y_2394_);
v___x_2402_ = lean_usize_dec_eq(v___x_2400_, v___x_2401_);
if (v___x_2402_ == 0)
{
lean_object* v___x_2403_; 
lean_inc(v_declName_2389_);
lean_dec_ref_known(v___y_2336_, 4);
v___x_2403_ = l_Lean_Expr_letE___override(v_declName_2389_, v___y_2394_, v___y_2396_, v___y_2398_, v_nondep_2393_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2403_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
size_t v___x_2406_; size_t v___x_2407_; uint8_t v___x_2408_; 
v___x_2406_ = lean_ptr_addr(v_value_2391_);
v___x_2407_ = lean_ptr_addr(v___y_2396_);
v___x_2408_ = lean_usize_dec_eq(v___x_2406_, v___x_2407_);
if (v___x_2408_ == 0)
{
lean_object* v___x_2409_; 
lean_inc(v_declName_2389_);
lean_dec_ref_known(v___y_2336_, 4);
v___x_2409_ = l_Lean_Expr_letE___override(v_declName_2389_, v___y_2394_, v___y_2396_, v___y_2398_, v_nondep_2393_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2409_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
size_t v___x_2412_; size_t v___x_2413_; uint8_t v___x_2414_; 
v___x_2412_ = lean_ptr_addr(v_body_2392_);
v___x_2413_ = lean_ptr_addr(v___y_2398_);
v___x_2414_ = lean_usize_dec_eq(v___x_2412_, v___x_2413_);
if (v___x_2414_ == 0)
{
lean_object* v___x_2415_; 
lean_inc(v_declName_2389_);
lean_dec_ref_known(v___y_2336_, 4);
v___x_2415_ = l_Lean_Expr_letE___override(v_declName_2389_, v___y_2394_, v___y_2396_, v___y_2398_, v_nondep_2393_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2415_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
lean_dec(v___y_2398_);
lean_dec(v___y_2396_);
lean_dec(v___y_2394_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___y_2336_, v___y_2313_, v___y_2314_, v___y_2315_);
}
}
}
}
else
{
lean_dec(v___y_2396_);
lean_dec(v___y_2394_);
lean_dec_ref_known(v___y_2336_, 4);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2398_, v___y_2399_};
return _res;
}
}
else
{
lean_dec(v___y_2394_);
lean_dec_ref_known(v___y_2336_, 4);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2396_, v___y_2397_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_2336_, 4);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2394_, v___y_2395_};
return _res;
}
}
case 5:
{
lean_object* v___x_2420_; uint8_t v___x_2421_; 
v___x_2420_ = l_Lean_Expr_getAppFn(v___y_2336_);
v___x_2421_ = l_Lean_Expr_isApp(v___y_2336_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; 
v___x_2422_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1___closed__0));
v___y_2322_ = v___y_2336_;
v_f_2323_ = v___x_2420_;
v_args_2324_ = v___x_2422_;
goto v___jp_2321_;
}
else
{
lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2423_ = l_Lean_Expr_getAppNumArgs(v___y_2336_);
v___x_2424_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2423_, v___y_2336_);
lean_dec(v___x_2423_);
v___y_2322_ = v___y_2336_;
v_f_2323_ = v___x_2420_;
v_args_2324_ = v___x_2424_;
goto v___jp_2321_;
}
}
case 10:
{
lean_object* v_data_2425_; lean_object* v_expr_2426_; lean_object* v___y_2427_; uint8_t v___y_2428_; 
v_data_2425_ = lean_ctor_get(v___y_2336_, 0);
v_expr_2426_ = lean_ctor_get(v___y_2336_, 1);
lean_inc_ref(v_expr_2426_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_expr_2426_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2427_ = _res.v0;
v___y_2428_ = _res.v1;
}
if (v___y_2428_ == 0)
{
size_t v___x_2429_; size_t v___x_2430_; uint8_t v___x_2431_; 
v___x_2429_ = lean_ptr_addr(v_expr_2426_);
v___x_2430_ = lean_ptr_addr(v___y_2427_);
v___x_2431_ = lean_usize_dec_eq(v___x_2429_, v___x_2430_);
if (v___x_2431_ == 0)
{
lean_object* v___x_2432_; 
lean_inc(v_data_2425_);
lean_dec_ref_known(v___y_2336_, 2);
v___x_2432_ = l_Lean_Expr_mdata___override(v_data_2425_, v___y_2427_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2432_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
lean_dec(v___y_2427_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___y_2336_, v___y_2313_, v___y_2314_, v___y_2315_);
}
}
else
{
lean_dec_ref_known(v___y_2336_, 2);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2427_, v___y_2428_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2437_; lean_object* v_idx_2438_; lean_object* v_struct_2439_; lean_object* v___y_2440_; uint8_t v___y_2441_; 
v_typeName_2437_ = lean_ctor_get(v___y_2336_, 0);
v_idx_2438_ = lean_ctor_get(v___y_2336_, 1);
v_struct_2439_ = lean_ctor_get(v___y_2336_, 2);
lean_inc_ref(v_struct_2439_);
lean_inc_ref(v_post_2312_);
lean_inc_ref(v_pre_2310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2310_, v_post_2312_, v_struct_2439_, v___y_2313_, v___y_2314_, v___y_2315_);
v___y_2440_ = _res.v0;
v___y_2441_ = _res.v1;
}
if (v___y_2441_ == 0)
{
size_t v___x_2442_; size_t v___x_2443_; uint8_t v___x_2444_; 
v___x_2442_ = lean_ptr_addr(v_struct_2439_);
v___x_2443_ = lean_ptr_addr(v___y_2440_);
v___x_2444_ = lean_usize_dec_eq(v___x_2442_, v___x_2443_);
if (v___x_2444_ == 0)
{
lean_object* v___x_2445_; 
lean_inc(v_idx_2438_);
lean_inc(v_typeName_2437_);
lean_dec_ref_known(v___y_2336_, 3);
v___x_2445_ = l_Lean_Expr_proj___override(v_typeName_2437_, v_idx_2438_, v___y_2440_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___x_2445_, v___y_2313_, v___y_2314_, v___y_2315_);
}
else
{
lean_dec(v___y_2440_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___y_2336_, v___y_2313_, v___y_2314_, v___y_2315_);
}
}
else
{
lean_dec_ref_known(v___y_2336_, 3);
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_pre_2310_);
struct lean_results_1 _res = {v___y_2440_, v___y_2441_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2310_, v_post_2312_, v___y_2336_, v___y_2313_, v___y_2314_, v___y_2315_);
}
}
}
}
else
{
lean_object* v_a_2461_; uint8_t v_tag_2462_; 
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_e_2311_);
lean_dec_ref(v_pre_2310_);
v_a_2461_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_a_2461_);
lean_dec_ref_known(v___x_2319_, 1);
v_tag_2462_ = 1;
struct lean_results_1 _res = {v_a_2461_, v_tag_2462_};
return _res;
}
}
else
{
uint8_t v_tag_2463_; 
lean_dec_ref(v_post_2312_);
lean_dec_ref(v_e_2311_);
lean_dec_ref(v_pre_2310_);
v_tag_2463_ = 1;
struct lean_results_1 _res = {v___y_2317_, v_tag_2463_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1___boxed(lean_object* v___x_2464_, lean_object* v_pre_2465_, lean_object* v_e_2466_, lean_object* v_post_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_){
_start:
{
lean_object* v_res_2472_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1(v___x_2464_, v_pre_2465_, v_e_2466_, v_post_2467_, v___y_2468_, v___y_2469_, v___y_2470_);
v_res_2472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2472_, 0, _res.v0);
}
lean_dec(v___y_2470_);
lean_dec_ref(v___y_2469_);
lean_dec(v___y_2468_);
return v_res_2472_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(lean_object* v_pre_2473_, lean_object* v_post_2474_, lean_object* v_e_2475_, lean_object* v_a_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_){
_start:
{
lean_object* v___x_2480_; lean_object* v___y_2481_; uint8_t v___y_2482_; 
lean_inc(v_a_2476_);
v___x_2480_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2480_, 0, lean_box(0));
lean_closure_set(v___x_2480_, 1, lean_box(0));
lean_closure_set(v___x_2480_, 2, v_a_2476_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__0(lean_box(0), v___x_2480_, v___y_2477_, v___y_2478_);
v___y_2481_ = _res.v0;
v___y_2482_ = _res.v1;
}
if (v___y_2482_ == 0)
{
lean_object* v___x_2483_; 
v___x_2483_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___redArg(v___y_2481_, v_e_2475_);
lean_dec(v___y_2481_);
if (!lean_is_scalar(v___x_2483_))
{
lean_object* v_val_2493_; uint8_t v_tag_2494_; 
lean_dec_ref(v_e_2475_);
lean_dec_ref(v_post_2474_);
lean_dec_ref(v_pre_2473_);
v_val_2493_ = lean_ctor_get(v___x_2483_, 0);
lean_inc(v_val_2493_);
lean_dec_ref_known(v___x_2483_, 1);
v_tag_2494_ = 0;
struct lean_results_1 _res = {v_val_2493_, v_tag_2494_};
return _res;
}
else
{
lean_object* v___x_2484_; lean_object* v___f_2485_; lean_object* v___y_2486_; uint8_t v___y_2487_; 
v___x_2484_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___closed__0));
lean_inc_ref(v_e_2475_);
v___f_2485_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__1___boxed), 8, 4);
lean_closure_set(v___f_2485_, 0, v___x_2484_);
lean_closure_set(v___f_2485_, 1, v_pre_2473_);
lean_closure_set(v___f_2485_, 2, v_e_2475_);
lean_closure_set(v___f_2485_, 3, v_post_2474_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___redArg(v___f_2485_, v_a_2476_, v___y_2477_, v___y_2478_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
if (v___y_2487_ == 0)
{
lean_object* v___f_2488_; lean_object* v___y_2489_; uint8_t v___y_2490_; 
lean_inc(v___y_2486_);
lean_inc(v_a_2476_);
v___f_2488_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2488_, 0, v_a_2476_);
lean_closure_set(v___f_2488_, 1, v_e_2475_);
lean_closure_set(v___f_2488_, 2, v___y_2486_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___lam__0(lean_box(0), v___f_2488_, v___y_2477_, v___y_2478_);
v___y_2489_ = _res.v0;
v___y_2490_ = _res.v1;
}
if (v___y_2490_ == 0)
{
uint8_t v_tag_2491_; 
lean_dec(v___y_2489_);
v_tag_2491_ = 0;
struct lean_results_1 _res = {v___y_2486_, v_tag_2491_};
return _res;
}
else
{
uint8_t v_tag_2492_; 
lean_dec(v___y_2486_);
v_tag_2492_ = 1;
struct lean_results_1 _res = {v___y_2489_, v_tag_2492_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2475_);
struct lean_results_1 _res = {v___y_2486_, v___y_2487_};
return _res;
}
}
}
else
{
uint8_t v_tag_2495_; 
lean_dec_ref(v_e_2475_);
lean_dec_ref(v_post_2474_);
lean_dec_ref(v_pre_2473_);
v_tag_2495_ = 1;
struct lean_results_1 _res = {v___y_2481_, v_tag_2495_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(lean_object* v_pre_2496_, lean_object* v_post_2497_, lean_object* v_e_2498_, lean_object* v_a_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_){
_start:
{
lean_object* v___x_2503_; 
lean_inc_ref(v_post_2497_);
lean_inc(v___y_2501_);
lean_inc_ref(v___y_2500_);
lean_inc_ref(v_e_2498_);
v___x_2503_ = lean_apply_4(v_post_2497_, v_e_2498_, v___y_2500_, v___y_2501_, lean_box(0));
if (lean_ptr_tag(v___x_2503_) == 0)
{
lean_object* v_a_2504_; 
v_a_2504_ = lean_ctor_get(v___x_2503_, 0);
lean_inc(v_a_2504_);
lean_dec_ref_known(v___x_2503_, 1);
switch(lean_obj_tag(v_a_2504_))
{
case 0:
{
lean_object* v_e_2505_; uint8_t v_tag_2506_; 
lean_dec_ref(v_e_2498_);
lean_dec_ref(v_post_2497_);
lean_dec_ref(v_pre_2496_);
v_e_2505_ = lean_ctor_get(v_a_2504_, 0);
lean_inc_ref(v_e_2505_);
lean_dec_ref_known(v_a_2504_, 1);
v_tag_2506_ = 0;
struct lean_results_1 _res = {v_e_2505_, v_tag_2506_};
return _res;
}
case 1:
{
lean_object* v_e_2507_; 
lean_dec_ref(v_e_2498_);
v_e_2507_ = lean_ctor_get(v_a_2504_, 0);
lean_inc_ref(v_e_2507_);
lean_dec_ref_known(v_a_2504_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2496_, v_post_2497_, v_e_2507_, v_a_2499_, v___y_2500_, v___y_2501_);
}
case 2:
{
lean_object* v_e_x3f_2510_; 
lean_dec_ref(v_post_2497_);
lean_dec_ref(v_pre_2496_);
v_e_x3f_2510_ = lean_ctor_get(v_a_2504_, 0);
lean_inc(v_e_x3f_2510_);
lean_dec_ref_known(v_a_2504_, 1);
if (!lean_is_scalar(v_e_x3f_2510_))
{
lean_object* v_val_2512_; uint8_t v_tag_2513_; 
lean_dec_ref(v_e_2498_);
v_val_2512_ = lean_ctor_get(v_e_x3f_2510_, 0);
lean_inc(v_val_2512_);
lean_dec_ref_known(v_e_x3f_2510_, 1);
v_tag_2513_ = 0;
struct lean_results_1 _res = {v_val_2512_, v_tag_2513_};
return _res;
}
else
{
uint8_t v_tag_2511_; 
v_tag_2511_ = 0;
struct lean_results_1 _res = {v_e_2498_, v_tag_2511_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_2514_; uint8_t v_tag_2515_; 
lean_dec_ref(v_e_2498_);
lean_dec_ref(v_post_2497_);
lean_dec_ref(v_pre_2496_);
v_a_2514_ = lean_ctor_get(v___x_2503_, 0);
lean_inc(v_a_2514_);
lean_dec_ref_known(v___x_2503_, 1);
v_tag_2515_ = 1;
struct lean_results_1 _res = {v_a_2514_, v_tag_2515_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3___boxed(lean_object* v_pre_2516_, lean_object* v_post_2517_, lean_object* v_e_2518_, lean_object* v_a_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_){
_start:
{
lean_object* v_res_2523_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__3(v_pre_2516_, v_post_2517_, v_e_2518_, v_a_2519_, v___y_2520_, v___y_2521_);
v_res_2523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2523_, 0, _res.v0);
}
lean_dec(v___y_2521_);
lean_dec_ref(v___y_2520_);
lean_dec(v_a_2519_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__4___boxed(lean_object* v_pre_2524_, lean_object* v_post_2525_, lean_object* v_sz_2526_, lean_object* v_i_2527_, lean_object* v_bs_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_){
_start:
{
size_t v_sz_boxed_2533_; size_t v_i_boxed_2534_; lean_object* v_res_2535_; 
v_sz_boxed_2533_ = lean_unbox_usize(v_sz_2526_);
lean_dec(v_sz_2526_);
v_i_boxed_2534_ = lean_unbox_usize(v_i_2527_);
lean_dec(v_i_2527_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__4(v_pre_2524_, v_post_2525_, v_sz_boxed_2533_, v_i_boxed_2534_, v_bs_2528_, v___y_2529_, v___y_2530_, v___y_2531_);
v_res_2535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2535_, 0, _res.v0);
}
lean_dec(v___y_2531_);
lean_dec_ref(v___y_2530_);
lean_dec(v___y_2529_);
return v_res_2535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1___boxed(lean_object* v_pre_2536_, lean_object* v_post_2537_, lean_object* v_e_2538_, lean_object* v_a_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_){
_start:
{
lean_object* v_res_2543_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2536_, v_post_2537_, v_e_2538_, v_a_2539_, v___y_2540_, v___y_2541_);
v_res_2543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2543_, 0, _res.v0);
}
lean_dec(v___y_2541_);
lean_dec_ref(v___y_2540_);
lean_dec(v_a_2539_);
return v_res_2543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___lam__0(lean_object* v_00_u03b1_2544_, lean_object* v_x_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
lean_object* v___x_2549_; uint8_t v_tag_2550_; 
v___x_2549_ = lean_apply_1(v_x_2545_, lean_box(0));
v_tag_2550_ = 0;
struct lean_results_1 _res = {v___x_2549_, v_tag_2550_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___lam__0___boxed(lean_object* v_00_u03b1_2551_, lean_object* v_x_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
lean_object* v_res_2556_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___lam__0(v_00_u03b1_2551_, v_x_2552_, v___y_2553_, v___y_2554_);
v_res_2556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2556_, 0, _res.v0);
}
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
return v_res_2556_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2557_; lean_object* v___x_2558_; 
v___x_2557_ = lean_obj_once(&l_Lean_Expr_checkMaxShared___closed__1, &l_Lean_Expr_checkMaxShared___closed__1_once, _init_l_Lean_Expr_checkMaxShared___closed__1);
v___x_2558_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_2558_, 0, lean_box(0));
lean_closure_set(v___x_2558_, 1, lean_box(0));
lean_closure_set(v___x_2558_, 2, v___x_2557_);
return v___x_2558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1(lean_object* v_input_2559_, lean_object* v_pre_2560_, lean_object* v_post_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_){
_start:
{
lean_object* v___x_2565_; lean_object* v___y_2566_; uint8_t v___y_2567_; lean_object* v___y_2568_; uint8_t v___y_2569_; 
v___x_2565_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___closed__0);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___lam__0(lean_box(0), v___x_2565_, v___y_2562_, v___y_2563_);
v___y_2566_ = _res.v0;
v___y_2567_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1(v_pre_2560_, v_post_2561_, v_input_2559_, v___y_2566_, v___y_2562_, v___y_2563_);
v___y_2568_ = _res.v0;
v___y_2569_ = _res.v1;
}
if (v___y_2569_ == 0)
{
lean_object* v___x_2570_; lean_object* v___y_2571_; uint8_t v___y_2572_; uint8_t v_tag_2573_; 
v___x_2570_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2570_, 0, lean_box(0));
lean_closure_set(v___x_2570_, 1, lean_box(0));
lean_closure_set(v___x_2570_, 2, v___y_2566_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___lam__0(lean_box(0), v___x_2570_, v___y_2562_, v___y_2563_);
v___y_2571_ = _res.v0;
v___y_2572_ = _res.v1;
}
lean_dec(v___y_2571_);
v_tag_2573_ = 0;
struct lean_results_1 _res = {v___y_2568_, v_tag_2573_};
return _res;
}
else
{
lean_dec(v___y_2566_);
struct lean_results_1 _res = {v___y_2568_, v___y_2569_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1___boxed(lean_object* v_input_2574_, lean_object* v_pre_2575_, lean_object* v_post_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
lean_object* v_res_2580_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1(v_input_2574_, v_pre_2575_, v_post_2576_, v___y_2577_, v___y_2578_);
v_res_2580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2580_, 0, _res.v0);
}
lean_dec(v___y_2578_);
lean_dec_ref(v___y_2577_);
return v_res_2580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_normalizeLevels(lean_object* v_e_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_){
_start:
{
uint8_t v___x_2587_; 
v___x_2587_ = l___private_Lean_Meta_Sym_Util_0__Lean_Meta_Sym_levelsAlreadyNormalized(v_e_2583_);
if (v___x_2587_ == 0)
{
lean_object* v_pre_2588_; lean_object* v___f_2589_; 
v_pre_2588_ = ((lean_object*)(l_Lean_Meta_Sym_normalizeLevels___closed__0));
v___f_2589_ = ((lean_object*)(l_Lean_Meta_Sym_normalizeLevels___closed__1));
return l_Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1(v_e_2583_, v_pre_2588_, v___f_2589_, v_a_2584_, v_a_2585_);
}
else
{
uint8_t v_tag_2592_; 
v_tag_2592_ = 0;
struct lean_results_1 _res = {v_e_2583_, v_tag_2592_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_normalizeLevels___boxed(lean_object* v_e_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_){
_start:
{
lean_object* v_res_2597_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_normalizeLevels(v_e_2593_, v_a_2594_, v_a_2595_);
v_res_2597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2597_, 0, _res.v0);
}
lean_dec(v_a_2595_);
lean_dec_ref(v_a_2594_);
return v_res_2597_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2598_, lean_object* v_m_2599_, lean_object* v_a_2600_){
_start:
{
lean_object* v___x_2601_; 
v___x_2601_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___redArg(v_m_2599_, v_a_2600_);
return v___x_2601_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2602_, lean_object* v_m_2603_, lean_object* v_a_2604_){
_start:
{
lean_object* v_res_2605_; 
v_res_2605_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2(v_00_u03b2_2602_, v_m_2603_, v_a_2604_);
lean_dec_ref(v_a_2604_);
lean_dec_ref(v_m_2603_);
return v_res_2605_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7(lean_object* v_00_u03b1_2606_, lean_object* v_ref_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___redArg(v_ref_2607_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2613_, lean_object* v_ref_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_){
_start:
{
lean_object* v_res_2618_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__7(v_00_u03b1_2613_, v_ref_2614_, v___y_2615_, v___y_2616_);
v_res_2618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2618_, 0, _res.v0);
}
lean_dec(v___y_2616_);
lean_dec_ref(v___y_2615_);
return v_res_2618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8(lean_object* v_00_u03b1_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8___boxed(lean_object* v_00_u03b1_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
lean_object* v_res_2629_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5_spec__8(v_00_u03b1_2625_, v___y_2626_, v___y_2627_);
v_res_2629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2629_, 0, _res.v0);
}
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
return v_res_2629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5(lean_object* v_00_u03b1_2630_, lean_object* v_x_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___redArg(v_x_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5___boxed(lean_object* v_00_u03b1_2638_, lean_object* v_x_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_){
_start:
{
lean_object* v_res_2644_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__5(v_00_u03b1_2638_, v_x_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v_res_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2644_, 0, _res.v0);
}
lean_dec(v___y_2642_);
lean_dec_ref(v___y_2641_);
lean_dec(v___y_2640_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6(lean_object* v_00_u03b2_2645_, lean_object* v_m_2646_, lean_object* v_a_2647_, lean_object* v_b_2648_){
_start:
{
lean_object* v___x_2649_; 
v___x_2649_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6___redArg(v_m_2646_, v_a_2647_, v_b_2648_);
return v___x_2649_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2650_, lean_object* v_a_2651_, lean_object* v_x_2652_){
_start:
{
lean_object* v___x_2653_; 
v___x_2653_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___redArg(v_a_2651_, v_x_2652_);
return v___x_2653_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2654_, lean_object* v_a_2655_, lean_object* v_x_2656_){
_start:
{
lean_object* v_res_2657_; 
v_res_2657_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__2_spec__3(v_00_u03b2_2654_, v_a_2655_, v_x_2656_);
lean_dec(v_x_2656_);
lean_dec_ref(v_a_2655_);
return v_res_2657_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10(lean_object* v_00_u03b2_2658_, lean_object* v_a_2659_, lean_object* v_x_2660_){
_start:
{
uint8_t v___x_2661_; 
v___x_2661_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___redArg(v_a_2659_, v_x_2660_);
return v___x_2661_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2662_, lean_object* v_a_2663_, lean_object* v_x_2664_){
_start:
{
uint8_t v_res_2665_; lean_object* v_r_2666_; 
v_res_2665_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__10(v_00_u03b2_2662_, v_a_2663_, v_x_2664_);
lean_dec(v_x_2664_);
lean_dec_ref(v_a_2663_);
v_r_2666_ = lean_box(v_res_2665_);
return v_r_2666_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11(lean_object* v_00_u03b2_2667_, lean_object* v_data_2668_){
_start:
{
lean_object* v___x_2669_; 
v___x_2669_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11___redArg(v_data_2668_);
return v___x_2669_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__12(lean_object* v_00_u03b2_2670_, lean_object* v_a_2671_, lean_object* v_b_2672_, lean_object* v_x_2673_){
_start:
{
lean_object* v___x_2674_; 
v___x_2674_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__12___redArg(v_a_2671_, v_b_2672_, v_x_2673_);
return v___x_2674_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12(lean_object* v_00_u03b2_2675_, lean_object* v_i_2676_, lean_object* v_source_2677_, lean_object* v_target_2678_){
_start:
{
lean_object* v___x_2679_; 
v___x_2679_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12___redArg(v_i_2676_, v_source_2677_, v_target_2678_);
return v___x_2679_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12_spec__13(lean_object* v_00_u03b2_2680_, lean_object* v_x_2681_, lean_object* v_x_2682_){
_start:
{
lean_object* v___x_2683_; 
v___x_2683_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Sym_normalizeLevels_spec__1_spec__1_spec__6_spec__11_spec__12_spec__13___redArg(v_x_2681_, v_x_2682_);
return v___x_2683_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(lean_object* v_declName_2684_, lean_object* v_us_2685_, lean_object* v___y_2686_){
_start:
{
lean_object* v___x_2688_; 
v___x_2688_ = l_Lean_Expr_const___override(v_declName_2684_, v_us_2685_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2688_, v___y_2686_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg___boxed(lean_object* v_declName_2691_, lean_object* v_us_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_){
_start:
{
lean_object* v_res_2695_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(v_declName_2691_, v_us_2692_, v___y_2693_);
v_res_2695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2695_, 0, _res.v0);
}
lean_dec(v___y_2693_);
return v_res_2695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0(lean_object* v_declName_2696_, lean_object* v_us_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(v_declName_2696_, v_us_2697_, v___y_2699_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___boxed(lean_object* v_declName_2707_, lean_object* v_us_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_){
_start:
{
lean_object* v_res_2716_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0(v_declName_2707_, v_us_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_);
v_res_2716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2716_, 0, _res.v0);
}
lean_dec(v___y_2714_);
lean_dec_ref(v___y_2713_);
lean_dec(v___y_2712_);
lean_dec_ref(v___y_2711_);
lean_dec(v___y_2710_);
lean_dec_ref(v___y_2709_);
return v_res_2716_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1(lean_object* v_f_2717_, lean_object* v_a_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v___y_2727_; lean_object* v___x_2731_; uint8_t v_debug_2732_; 
v___x_2731_ = lean_st_ref_get(v___y_2720_);
v_debug_2732_ = lean_ctor_get_uint8(v___x_2731_, sizeof(void*)*13);
lean_dec(v___x_2731_);
if (v_debug_2732_ == 0)
{
v___y_2727_ = v___y_2720_;
goto v___jp_2726_;
}
else
{
lean_object* v___y_2733_; uint8_t v___y_2734_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_2717_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_);
v___y_2733_ = _res.v0;
v___y_2734_ = _res.v1;
}
if (v___y_2734_ == 0)
{
lean_object* v___y_2735_; uint8_t v___y_2736_; 
lean_dec(v___y_2733_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_);
v___y_2735_ = _res.v0;
v___y_2736_ = _res.v1;
}
if (v___y_2736_ == 0)
{
lean_dec(v___y_2735_);
v___y_2727_ = v___y_2720_;
goto v___jp_2726_;
}
else
{
uint8_t v_tag_2737_; 
lean_dec_ref(v_a_2718_);
lean_dec_ref(v_f_2717_);
v_tag_2737_ = 1;
struct lean_results_1 _res = {v___y_2735_, v_tag_2737_};
return _res;
}
}
else
{
uint8_t v_tag_2738_; 
lean_dec_ref(v_a_2718_);
lean_dec_ref(v_f_2717_);
v_tag_2738_ = 1;
struct lean_results_1 _res = {v___y_2733_, v_tag_2738_};
return _res;
}
}
v___jp_2726_:
{
lean_object* v___x_2728_; 
v___x_2728_ = l_Lean_Expr_app___override(v_f_2717_, v_a_2718_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2728_, v___y_2727_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1___boxed(lean_object* v_f_2739_, lean_object* v_a_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_){
_start:
{
lean_object* v_res_2748_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1(v_f_2739_, v_a_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_);
v_res_2748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2748_, 0, _res.v0);
}
lean_dec(v___y_2746_);
lean_dec_ref(v___y_2745_);
lean_dec(v___y_2744_);
lean_dec_ref(v___y_2743_);
lean_dec(v___y_2742_);
lean_dec_ref(v___y_2741_);
return v_res_2748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkNotS(lean_object* v_p_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_){
_start:
{
lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___y_2762_; uint8_t v___y_2763_; 
v___x_2760_ = ((lean_object*)(l_Lean_Meta_Sym_mkNotS___closed__1));
v___x_2761_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(v___x_2760_, v___x_2761_, v_a_2754_);
v___y_2762_ = _res.v0;
v___y_2763_ = _res.v1;
}
if (v___y_2763_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1(v___y_2762_, v_p_2752_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_, v_a_2757_, v_a_2758_);
}
else
{
lean_dec_ref(v_p_2752_);
struct lean_results_1 _res = {v___y_2762_, v___y_2763_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkNotS___boxed(lean_object* v_p_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_){
_start:
{
lean_object* v_res_2774_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_p_2766_, v_a_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_);
v_res_2774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2774_, 0, _res.v0);
}
lean_dec(v_a_2772_);
lean_dec_ref(v_a_2771_);
lean_dec(v_a_2770_);
lean_dec_ref(v_a_2769_);
lean_dec(v_a_2768_);
lean_dec_ref(v_a_2767_);
return v_res_2774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0(lean_object* v_f_2775_, lean_object* v_a_u2081_2776_, lean_object* v_a_u2082_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_){
_start:
{
lean_object* v___y_2785_; uint8_t v___y_2786_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1(v_f_2775_, v_a_u2081_2776_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_);
v___y_2785_ = _res.v0;
v___y_2786_ = _res.v1;
}
if (v___y_2786_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_mkNotS_spec__1(v___y_2785_, v_a_u2082_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_);
}
else
{
lean_dec_ref(v_a_u2082_2777_);
struct lean_results_1 _res = {v___y_2785_, v___y_2786_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0___boxed(lean_object* v_f_2789_, lean_object* v_a_u2081_2790_, lean_object* v_a_u2082_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
lean_object* v_res_2799_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0(v_f_2789_, v_a_u2081_2790_, v_a_u2082_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_);
v_res_2799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2799_, 0, _res.v0);
}
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v___y_2793_);
lean_dec_ref(v___y_2792_);
return v_res_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkAndS(lean_object* v_p_2803_, lean_object* v_q_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_){
_start:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___y_2814_; uint8_t v___y_2815_; 
v___x_2812_ = ((lean_object*)(l_Lean_Meta_Sym_mkAndS___closed__1));
v___x_2813_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(v___x_2812_, v___x_2813_, v_a_2806_);
v___y_2814_ = _res.v0;
v___y_2815_ = _res.v1;
}
if (v___y_2815_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0(v___y_2814_, v_p_2803_, v_q_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_);
}
else
{
lean_dec_ref(v_q_2804_);
lean_dec_ref(v_p_2803_);
struct lean_results_1 _res = {v___y_2814_, v___y_2815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkAndS___boxed(lean_object* v_p_2818_, lean_object* v_q_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_){
_start:
{
lean_object* v_res_2827_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_p_2818_, v_q_2819_, v_a_2820_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_, v_a_2825_);
v_res_2827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2827_, 0, _res.v0);
}
lean_dec(v_a_2825_);
lean_dec_ref(v_a_2824_);
lean_dec(v_a_2823_);
lean_dec_ref(v_a_2822_);
lean_dec(v_a_2821_);
lean_dec_ref(v_a_2820_);
return v_res_2827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkOrS(lean_object* v_p_2831_, lean_object* v_q_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_){
_start:
{
lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___y_2842_; uint8_t v___y_2843_; 
v___x_2840_ = ((lean_object*)(l_Lean_Meta_Sym_mkOrS___closed__1));
v___x_2841_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(v___x_2840_, v___x_2841_, v_a_2834_);
v___y_2842_ = _res.v0;
v___y_2843_ = _res.v1;
}
if (v___y_2843_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0(v___y_2842_, v_p_2831_, v_q_2832_, v_a_2833_, v_a_2834_, v_a_2835_, v_a_2836_, v_a_2837_, v_a_2838_);
}
else
{
lean_dec_ref(v_q_2832_);
lean_dec_ref(v_p_2831_);
struct lean_results_1 _res = {v___y_2842_, v___y_2843_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkOrS___boxed(lean_object* v_p_2846_, lean_object* v_q_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_){
_start:
{
lean_object* v_res_2855_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_p_2846_, v_q_2847_, v_a_2848_, v_a_2849_, v_a_2850_, v_a_2851_, v_a_2852_, v_a_2853_);
v_res_2855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2855_, 0, _res.v0);
}
lean_dec(v_a_2853_);
lean_dec_ref(v_a_2852_);
lean_dec(v_a_2851_);
lean_dec_ref(v_a_2850_);
lean_dec(v_a_2849_);
lean_dec_ref(v_a_2848_);
return v_res_2855_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkExistsS(lean_object* v_u_2859_, lean_object* v_00_u03b1_2860_, lean_object* v_p_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_){
_start:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___y_2872_; uint8_t v___y_2873_; 
v___x_2869_ = ((lean_object*)(l_Lean_Meta_Sym_mkExistsS___closed__1));
v___x_2870_ = lean_box(0);
v___x_2871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2871_, 0, v_u_2859_);
lean_ctor_set(v___x_2871_, 1, v___x_2870_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_mkNotS_spec__0___redArg(v___x_2869_, v___x_2871_, v_a_2863_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
if (v___y_2873_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_mkAndS_spec__0(v___y_2872_, v_00_u03b1_2860_, v_p_2861_, v_a_2862_, v_a_2863_, v_a_2864_, v_a_2865_, v_a_2866_, v_a_2867_);
}
else
{
lean_dec_ref(v_p_2861_);
lean_dec_ref(v_00_u03b1_2860_);
struct lean_results_1 _res = {v___y_2872_, v___y_2873_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkExistsS___boxed(lean_object* v_u_2876_, lean_object* v_00_u03b1_2877_, lean_object* v_p_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_){
_start:
{
lean_object* v_res_2886_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v_u_2876_, v_00_u03b1_2877_, v_p_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_, v_a_2883_, v_a_2884_);
v_res_2886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2886_, 0, _res.v0);
}
lean_dec(v_a_2884_);
lean_dec_ref(v_a_2883_);
lean_dec(v_a_2882_);
lean_dec_ref(v_a_2881_);
lean_dec(v_a_2880_);
lean_dec_ref(v_a_2879_);
return v_res_2886_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_ForEachExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* initialize_Lean_Util_ForEachExpr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Util(builtin);
}
#ifdef __cplusplus
}
#endif
