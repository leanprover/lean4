// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Normalize.AC
// Imports: import Lean.Meta.Tactic.AC.Main public import Lean.Meta.Tactic.BVDecide.Normalize.Basic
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_AC_rewriteUnnormalizedRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Option_merge___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* lean_io_get_num_heartbeats();
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
extern lean_object* l_Lean_checkEmoji;
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instReprExpr_repr(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType(lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMul"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 82, 7, 193, 128, 145, 145, 228)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul(lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul(lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 105, 192, 171, 214, 131, 43, 105)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Meta.Tactic.BVDecide.Normalize.Op.mul"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_neutralElement(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___lam__0(lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "internal error (this is a bug!): index "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__1;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = " out of range, the current state only has "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__3;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " variables:\n\n"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___lam__0___boxed(lean_object*);
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Found binary operation '"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__8;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "', expected '"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "'.Treating as atom."};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__14;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "canonicalizeWithSharing"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "Operations mismatch:\n      the left-hand-side has operation "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\n        "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "\n      but the right-hand-side has operation "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__7;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__9 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__9_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Canonicalizing with respect to operation: '"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__10 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "'."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Failed to recognize operation: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__14 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__14_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__7___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__5___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___boxed(lean_object**);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Canonicalizing: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "BEq"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "beq"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 188, 39, 55, 57, 152, 88, 223)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__1_value),LEAN_SCALAR_PTR_LITERAL(82, 52, 243, 194, 7, 226, 90, 135)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_ac_nf "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__4;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " found `BEq.beq`."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__8;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__9;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " found `Eq`."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__10 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__11;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__0___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "  ==>  "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__1___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "bv_ac_nf"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__1_value),LEAN_SCALAR_PTR_LITERAL(186, 2, 240, 42, 244, 93, 182, 215)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__2_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___boxed(lean_object**);
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType(lean_object* v_w_7_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__2);
v___x_9_ = l_Lean_Expr_app___override(v___x_8_, v_w_7_);
return v___x_9_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_14_ = lean_box(0);
v___x_15_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__1));
v___x_16_ = l_Lean_Expr_const___override(v___x_15_, v___x_14_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul(lean_object* v_w_17_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_18_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul___closed__2);
v___x_19_ = l_Lean_Expr_app___override(v___x_18_, v_w_17_);
return v___x_19_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__3(void){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_26_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__2));
v___x_27_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__1));
v___x_28_ = l_Lean_mkConst(v___x_27_, v___x_26_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul(lean_object* v_w_29_){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_30_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul___closed__3);
lean_inc_ref(v_w_29_);
v___x_31_ = l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType(v_w_29_);
v___x_32_ = l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstMul(v_w_29_);
v___x_33_ = l_Lean_mkAppB(v___x_30_, v___x_31_, v___x_32_);
return v___x_33_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__2(void){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_38_ = lean_box(0);
v___x_39_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__1));
v___x_40_ = l_Lean_mkConst(v___x_39_, v___x_38_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit(lean_object* v_w_41_, lean_object* v_n_42_){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_43_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit___closed__2);
v___x_44_ = l_Lean_mkNatLit(v_n_42_);
v___x_45_ = l_Lean_mkAppB(v___x_43_, v_w_41_, v___x_44_);
return v___x_45_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp_beq(lean_object* v_x_46_, lean_object* v_x_47_){
_start:
{
uint8_t v___x_48_; 
v___x_48_ = lean_expr_eqv(v_x_46_, v_x_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp_beq___boxed(lean_object* v_x_49_, lean_object* v_x_50_){
_start:
{
uint8_t v_res_51_; lean_object* v_r_52_; 
v_res_51_ = l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqOp_beq(v_x_49_, v_x_50_);
lean_dec_ref(v_x_50_);
lean_dec_ref(v_x_49_);
v_r_52_ = lean_box(v_res_51_);
return v_r_52_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__3(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_unsigned_to_nat(2u);
v___x_62_ = lean_nat_to_int(v___x_61_);
return v___x_62_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__4(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = lean_unsigned_to_nat(1u);
v___x_64_ = lean_nat_to_int(v___x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr(lean_object* v_x_65_, lean_object* v_prec_66_){
_start:
{
lean_object* v___y_68_; lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = lean_unsigned_to_nat(1024u);
v___x_78_ = lean_nat_dec_le(v___x_77_, v_prec_66_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; 
v___x_79_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__3);
v___y_68_ = v___x_79_;
goto v___jp_67_;
}
else
{
lean_object* v___x_80_; 
v___x_80_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__4);
v___y_68_ = v___x_80_;
goto v___jp_67_;
}
v___jp_67_:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; uint8_t v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_69_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___closed__2));
v___x_70_ = lean_unsigned_to_nat(1024u);
v___x_71_ = l_Lean_instReprExpr_repr(v_x_65_, v___x_70_);
v___x_72_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_69_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
lean_inc(v___y_68_);
v___x_73_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_73_, 0, v___y_68_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
v___x_74_ = 0;
v___x_75_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_75_, 0, v___x_73_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*1, v___x_74_);
v___x_76_ = l_Repr_addAppParen(v___x_75_, v_prec_66_);
return v___x_76_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr___boxed(lean_object* v_x_81_, lean_object* v_prec_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Lean_Meta_Tactic_BVDecide_Normalize_instReprOp_repr(v_x_81_, v_prec_82_);
lean_dec(v_prec_82_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f(lean_object* v_e_91_){
_start:
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = l_Lean_Expr_cleanupAnnotations(v_e_91_);
v___x_93_ = l_Lean_Expr_isApp(v___x_92_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; 
lean_dec_ref(v___x_92_);
v___x_94_ = lean_box(0);
return v___x_94_;
}
else
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = l_Lean_Expr_appFnCleanup___redArg(v___x_92_);
lean_dec_ref(v___x_92_);
v___x_96_ = l_Lean_Expr_isApp(v___x_95_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; 
lean_dec_ref(v___x_95_);
v___x_97_ = lean_box(0);
return v___x_97_;
}
else
{
lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_98_ = l_Lean_Expr_appFnCleanup___redArg(v___x_95_);
lean_dec_ref(v___x_95_);
v___x_99_ = l_Lean_Expr_isApp(v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; 
lean_dec_ref(v___x_98_);
v___x_100_ = lean_box(0);
return v___x_100_;
}
else
{
lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_101_ = l_Lean_Expr_appFnCleanup___redArg(v___x_98_);
lean_dec_ref(v___x_98_);
v___x_102_ = l_Lean_Expr_isApp(v___x_101_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; 
lean_dec_ref(v___x_101_);
v___x_103_ = lean_box(0);
return v___x_103_;
}
else
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_104_ = l_Lean_Expr_appFnCleanup___redArg(v___x_101_);
v___x_105_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__2));
v___x_106_ = l_Lean_Expr_isConstOf(v___x_104_, v___x_105_);
lean_dec_ref(v___x_104_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; 
lean_dec_ref(v___x_101_);
v___x_107_ = lean_box(0);
return v___x_107_;
}
else
{
lean_object* v_arg_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
v_arg_108_ = lean_ctor_get(v___x_101_, 1);
lean_inc_ref(v_arg_108_);
lean_dec_ref(v___x_101_);
v___x_109_ = l_Lean_Expr_cleanupAnnotations(v_arg_108_);
lean_dec_ref(v_arg_108_);
v___x_110_ = l_Lean_Expr_isApp(v___x_109_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; 
lean_dec_ref(v___x_109_);
v___x_111_ = lean_box(0);
return v___x_111_;
}
else
{
lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
v___x_112_ = l_Lean_Expr_appFnCleanup___redArg(v___x_109_);
v___x_113_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType___closed__1));
v___x_114_ = l_Lean_Expr_isConstOf(v___x_112_, v___x_113_);
lean_dec_ref(v___x_112_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; 
lean_dec_ref(v___x_109_);
v___x_115_ = lean_box(0);
return v___x_115_;
}
else
{
lean_object* v_arg_116_; lean_object* v___x_117_; 
v_arg_116_ = lean_ctor_get(v___x_109_, 1);
lean_inc_ref(v_arg_116_);
lean_dec_ref(v___x_109_);
v___x_117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_117_, 0, v_arg_116_);
return v___x_117_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___boxed(lean_object* v_e_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f(v_e_118_);
lean_dec_ref(v_e_118_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(lean_object* v_x_120_){
_start:
{
if (lean_ptr_tag(v_x_120_) == 5)
{
lean_object* v_fn_121_; 
v_fn_121_ = lean_ctor_get(v_x_120_, 0);
if (lean_ptr_tag(v_fn_121_) == 5)
{
lean_object* v_fn_122_; lean_object* v___x_123_; 
v_fn_122_ = lean_ctor_get(v_fn_121_, 0);
v___x_123_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f(v_fn_122_);
return v___x_123_;
}
else
{
lean_object* v___x_124_; 
v___x_124_ = lean_box(0);
return v___x_124_;
}
}
else
{
lean_object* v___x_125_; 
v___x_125_ = lean_box(0);
return v___x_125_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f___boxed(lean_object* v_x_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(v_x_126_);
lean_dec_ref(v_x_126_);
return v_res_127_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_129_ = l_Lean_Level_ofNat(v___x_128_);
return v___x_129_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__1(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_130_ = lean_box(0);
v___x_131_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0);
v___x_132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
lean_ctor_set(v___x_132_, 1, v___x_130_);
return v___x_132_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__2(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_133_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__1);
v___x_134_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0);
v___x_135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
lean_ctor_set(v___x_135_, 1, v___x_133_);
return v___x_135_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__3(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_136_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__2);
v___x_137_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__0);
v___x_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
lean_ctor_set(v___x_138_, 1, v___x_136_);
return v___x_138_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__4(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__3);
v___x_140_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f___closed__2));
v___x_141_ = l_Lean_mkConst(v___x_140_, v___x_139_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(lean_object* v_x_142_){
_start:
{
lean_object* v_bv_143_; lean_object* v_inst_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
lean_inc_ref(v_x_142_);
v_bv_143_ = l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkType(v_x_142_);
v_inst_144_ = l_Lean_Meta_Tactic_BVDecide_Normalize_BitVec_mkInstHMul(v_x_142_);
v___x_145_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr___closed__4);
lean_inc_ref_n(v_bv_143_, 2);
v___x_146_ = l_Lean_mkApp4(v___x_145_, v_bv_143_, v_bv_143_, v_bv_143_, v_inst_144_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_neutralElement(lean_object* v_x_147_){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_148_ = lean_unsigned_to_nat(1u);
v___x_149_ = l_Lean_Meta_Tactic_BVDecide_Normalize_mkBitVecLit(v_x_147_, v___x_148_);
return v___x_149_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___redArg(lean_object* v_op_x27_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofExpr_x3f(v_op_x27_150_);
if (lean_obj_tag(v___x_151_) == 1)
{
uint8_t v___x_152_; 
lean_dec_ref_known(v___x_151_, 1);
v___x_152_ = 1;
return v___x_152_;
}
else
{
uint8_t v___x_153_; 
lean_dec(v___x_151_);
v___x_153_ = 0;
return v___x_153_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___redArg___boxed(lean_object* v_op_x27_154_){
_start:
{
uint8_t v_res_155_; lean_object* v_r_156_; 
v_res_155_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___redArg(v_op_x27_154_);
lean_dec_ref(v_op_x27_154_);
v_r_156_ = lean_box(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind(lean_object* v_op_157_, lean_object* v_op_x27_158_){
_start:
{
uint8_t v___x_159_; 
v___x_159_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___redArg(v_op_x27_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___boxed(lean_object* v_op_160_, lean_object* v_op_x27_161_){
_start:
{
uint8_t v_res_162_; lean_object* v_r_163_; 
v_res_162_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind(v_op_160_, v_op_x27_161_);
lean_dec_ref(v_op_x27_161_);
lean_dec_ref(v_op_160_);
v_r_163_ = lean_box(v_res_162_);
return v_r_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___lam__0(lean_object* v_op_164_){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_165_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_op_164_);
v___x_166_ = l_Lean_MessageData_ofExpr(v___x_165_);
return v___x_166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg(lean_object* v_x_169_, lean_object* v_s_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
lean_object* v___x_178_; 
lean_inc(v_a_176_);
lean_inc_ref(v_a_175_);
lean_inc(v_a_174_);
lean_inc_ref(v_a_173_);
lean_inc(v_a_172_);
lean_inc_ref(v_a_171_);
v___x_178_ = lean_apply_8(v_x_169_, v_s_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, lean_box(0));
if (lean_ptr_tag(v___x_178_) == 0)
{
lean_object* v_a_179_; lean_object* v_fst_180_; uint8_t v_tag_181_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_178_, 1);
v_fst_180_ = lean_ctor_get(v_a_179_, 0);
lean_inc(v_fst_180_);
lean_dec(v_a_179_);
v_tag_181_ = 0;
struct lean_results_1 _res = {v_fst_180_, v_tag_181_};
return _res;
}
else
{
lean_object* v_a_182_; uint8_t v_tag_183_; 
v_a_182_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_182_);
lean_dec_ref_known(v___x_178_, 1);
v_tag_183_ = 1;
struct lean_results_1 _res = {v_a_182_, v_tag_183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg___boxed(lean_object* v_x_184_, lean_object* v_s_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg(v_x_184_, v_s_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_, v_a_190_, v_a_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27(lean_object* v_00_u03b1_194_, lean_object* v_x_195_, lean_object* v_s_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg(v_x_195_, v_s_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___boxed(lean_object* v_00_u03b1_206_, lean_object* v_x_207_, lean_object* v_s_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27(v_00_u03b1_206_, v_x_207_, v_s_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v_a_214_);
lean_dec_ref(v_a_213_);
lean_dec(v_a_212_);
lean_dec_ref(v_a_211_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__4___redArg(lean_object* v_a_217_, lean_object* v_b_218_, lean_object* v_x_219_){
_start:
{
if (!lean_is_scalar(v_x_219_))
{
lean_object* v_key_220_; lean_object* v_value_221_; lean_object* v_tail_222_; lean_object* v___x_224_; uint8_t v_isShared_225_; uint8_t v_isSharedCheck_234_; 
v_key_220_ = lean_ctor_get(v_x_219_, 0);
v_value_221_ = lean_ctor_get(v_x_219_, 1);
v_tail_222_ = lean_ctor_get(v_x_219_, 2);
v_isSharedCheck_234_ = !lean_is_exclusive(v_x_219_);
if (v_isSharedCheck_234_ == 0)
{
v___x_224_ = v_x_219_;
v_isShared_225_ = v_isSharedCheck_234_;
goto v_resetjp_223_;
}
else
{
lean_inc(v_tail_222_);
lean_inc(v_value_221_);
lean_inc(v_key_220_);
lean_dec(v_x_219_);
v___x_224_ = lean_box(0);
v_isShared_225_ = v_isSharedCheck_234_;
goto v_resetjp_223_;
}
v_resetjp_223_:
{
uint8_t v___x_226_; 
v___x_226_ = lean_expr_eqv(v_key_220_, v_a_217_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_227_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__4___redArg(v_a_217_, v_b_218_, v_tail_222_);
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 2, v___x_227_);
v___x_229_ = v___x_224_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v_key_220_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v_value_221_);
lean_ctor_set(v_reuseFailAlloc_230_, 2, v___x_227_);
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
lean_object* v___x_232_; 
lean_dec(v_value_221_);
lean_dec(v_key_220_);
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 1, v_b_218_);
lean_ctor_set(v___x_224_, 0, v_a_217_);
v___x_232_ = v___x_224_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_a_217_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v_b_218_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v_tail_222_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
else
{
lean_dec(v_b_218_);
lean_dec_ref(v_a_217_);
return v_x_219_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___redArg(lean_object* v_a_235_, lean_object* v_x_236_){
_start:
{
if (!lean_is_scalar(v_x_236_))
{
lean_object* v_key_238_; lean_object* v_tail_239_; uint8_t v___x_240_; 
v_key_238_ = lean_ctor_get(v_x_236_, 0);
v_tail_239_ = lean_ctor_get(v_x_236_, 2);
v___x_240_ = lean_expr_eqv(v_key_238_, v_a_235_);
if (v___x_240_ == 0)
{
v_x_236_ = v_tail_239_;
goto _start;
}
else
{
return v___x_240_;
}
}
else
{
uint8_t v___x_237_; 
v___x_237_ = 0;
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___redArg___boxed(lean_object* v_a_242_, lean_object* v_x_243_){
_start:
{
uint8_t v_res_244_; lean_object* v_r_245_; 
v_res_244_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___redArg(v_a_242_, v_x_243_);
lean_dec(v_x_243_);
lean_dec_ref(v_a_242_);
v_r_245_ = lean_box(v_res_244_);
return v_r_245_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
if (!lean_is_scalar(v_x_247_))
{
lean_object* v_key_248_; lean_object* v_value_249_; lean_object* v_tail_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_273_; 
v_key_248_ = lean_ctor_get(v_x_247_, 0);
v_value_249_ = lean_ctor_get(v_x_247_, 1);
v_tail_250_ = lean_ctor_get(v_x_247_, 2);
v_isSharedCheck_273_ = !lean_is_exclusive(v_x_247_);
if (v_isSharedCheck_273_ == 0)
{
v___x_252_ = v_x_247_;
v_isShared_253_ = v_isSharedCheck_273_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_tail_250_);
lean_inc(v_value_249_);
lean_inc(v_key_248_);
lean_dec(v_x_247_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_273_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; uint64_t v___x_255_; uint64_t v___x_256_; uint64_t v___x_257_; uint64_t v_fold_258_; uint64_t v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; size_t v___x_262_; size_t v___x_263_; size_t v___x_264_; size_t v___x_265_; size_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_254_ = lean_array_get_size(v_x_246_);
v___x_255_ = l_Lean_Expr_hash(v_key_248_);
v___x_256_ = 32ULL;
v___x_257_ = lean_uint64_shift_right(v___x_255_, v___x_256_);
v_fold_258_ = lean_uint64_xor(v___x_255_, v___x_257_);
v___x_259_ = 16ULL;
v___x_260_ = lean_uint64_shift_right(v_fold_258_, v___x_259_);
v___x_261_ = lean_uint64_xor(v_fold_258_, v___x_260_);
v___x_262_ = lean_uint64_to_usize(v___x_261_);
v___x_263_ = lean_usize_of_nat(v___x_254_);
v___x_264_ = ((size_t)1ULL);
v___x_265_ = lean_usize_sub(v___x_263_, v___x_264_);
v___x_266_ = lean_usize_land(v___x_262_, v___x_265_);
v___x_267_ = lean_array_uget_borrowed(v_x_246_, v___x_266_);
lean_inc(v___x_267_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 2, v___x_267_);
v___x_269_ = v___x_252_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v_key_248_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_value_249_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v___x_267_);
v___x_269_ = v_reuseFailAlloc_272_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_270_; 
v___x_270_ = lean_array_uset(v_x_246_, v___x_266_, v___x_269_);
v_x_246_ = v___x_270_;
v_x_247_ = v_tail_250_;
goto _start;
}
}
}
else
{
return v_x_246_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4___redArg(lean_object* v_i_274_, lean_object* v_source_275_, lean_object* v_target_276_){
_start:
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = lean_array_get_size(v_source_275_);
v___x_278_ = lean_nat_dec_lt(v_i_274_, v___x_277_);
if (v___x_278_ == 0)
{
lean_dec_ref(v_source_275_);
lean_dec(v_i_274_);
return v_target_276_;
}
else
{
lean_object* v_xs_279_; lean_object* v_es_280_; lean_object* v___x_281_; lean_object* v_source_282_; lean_object* v_target_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v_xs_279_ = lean_ensure_exclusive_array(v_source_275_);
v_es_280_ = lean_array_fget_borrowed(v_xs_279_, v_i_274_);
v___x_281_ = lean_box(0);
v_source_282_ = lean_array_fset_exclusive_no_dec(v_xs_279_, v_i_274_, v___x_281_);
v_target_283_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4_spec__5___redArg(v_target_276_, v_es_280_);
v___x_284_ = lean_unsigned_to_nat(1u);
v___x_285_ = lean_nat_add(v_i_274_, v___x_284_);
lean_dec(v_i_274_);
v_i_274_ = v___x_285_;
v_source_275_ = v_source_282_;
v_target_276_ = v_target_283_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3___redArg(lean_object* v_data_287_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v_nbuckets_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_288_ = lean_array_get_size(v_data_287_);
v___x_289_ = lean_unsigned_to_nat(2u);
v_nbuckets_290_ = lean_nat_mul(v___x_288_, v___x_289_);
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = lean_box(0);
v___x_293_ = lean_mk_array(v_nbuckets_290_, v___x_292_);
v___x_294_ = lean_array_propagate_mark(v_data_287_, v___x_293_);
v___x_295_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4___redArg(v___x_291_, v_data_287_, v___x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1___redArg(lean_object* v_m_296_, lean_object* v_a_297_, lean_object* v_b_298_){
_start:
{
lean_object* v_size_299_; lean_object* v_buckets_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_343_; 
v_size_299_ = lean_ctor_get(v_m_296_, 0);
v_buckets_300_ = lean_ctor_get(v_m_296_, 1);
v_isSharedCheck_343_ = !lean_is_exclusive(v_m_296_);
if (v_isSharedCheck_343_ == 0)
{
v___x_302_ = v_m_296_;
v_isShared_303_ = v_isSharedCheck_343_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_buckets_300_);
lean_inc(v_size_299_);
lean_dec(v_m_296_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_343_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; uint64_t v_fold_308_; uint64_t v___x_309_; uint64_t v___x_310_; uint64_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; lean_object* v_bkt_317_; uint8_t v___x_318_; 
v___x_304_ = lean_array_get_size(v_buckets_300_);
v___x_305_ = l_Lean_Expr_hash(v_a_297_);
v___x_306_ = 32ULL;
v___x_307_ = lean_uint64_shift_right(v___x_305_, v___x_306_);
v_fold_308_ = lean_uint64_xor(v___x_305_, v___x_307_);
v___x_309_ = 16ULL;
v___x_310_ = lean_uint64_shift_right(v_fold_308_, v___x_309_);
v___x_311_ = lean_uint64_xor(v_fold_308_, v___x_310_);
v___x_312_ = lean_uint64_to_usize(v___x_311_);
v___x_313_ = lean_usize_of_nat(v___x_304_);
v___x_314_ = ((size_t)1ULL);
v___x_315_ = lean_usize_sub(v___x_313_, v___x_314_);
v___x_316_ = lean_usize_land(v___x_312_, v___x_315_);
v_bkt_317_ = lean_array_uget_borrowed(v_buckets_300_, v___x_316_);
v___x_318_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___redArg(v_a_297_, v_bkt_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; lean_object* v_size_x27_320_; lean_object* v___x_321_; lean_object* v_buckets_x27_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_319_ = lean_unsigned_to_nat(1u);
v_size_x27_320_ = lean_nat_add(v_size_299_, v___x_319_);
lean_dec(v_size_299_);
lean_inc(v_bkt_317_);
v___x_321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_321_, 0, v_a_297_);
lean_ctor_set(v___x_321_, 1, v_b_298_);
lean_ctor_set(v___x_321_, 2, v_bkt_317_);
v_buckets_x27_322_ = lean_array_uset(v_buckets_300_, v___x_316_, v___x_321_);
v___x_323_ = lean_unsigned_to_nat(4u);
v___x_324_ = lean_nat_mul(v_size_x27_320_, v___x_323_);
v___x_325_ = lean_unsigned_to_nat(3u);
v___x_326_ = lean_nat_div(v___x_324_, v___x_325_);
lean_dec(v___x_324_);
v___x_327_ = lean_array_get_size(v_buckets_x27_322_);
v___x_328_ = lean_nat_dec_le(v___x_326_, v___x_327_);
lean_dec(v___x_326_);
if (v___x_328_ == 0)
{
lean_object* v_val_329_; lean_object* v___x_331_; 
v_val_329_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3___redArg(v_buckets_x27_322_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v_val_329_);
lean_ctor_set(v___x_302_, 0, v_size_x27_320_);
v___x_331_ = v___x_302_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_size_x27_320_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_val_329_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
return v___x_331_;
}
}
else
{
lean_object* v___x_334_; 
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v_buckets_x27_322_);
lean_ctor_set(v___x_302_, 0, v_size_x27_320_);
v___x_334_ = v___x_302_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_size_x27_320_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_buckets_x27_322_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
else
{
lean_object* v___x_336_; lean_object* v_buckets_x27_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_341_; 
lean_inc(v_bkt_317_);
v___x_336_ = lean_box(0);
v_buckets_x27_337_ = lean_array_uset(v_buckets_300_, v___x_316_, v___x_336_);
v___x_338_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__4___redArg(v_a_297_, v_b_298_, v_bkt_317_);
v___x_339_ = lean_array_uset(v_buckets_x27_337_, v___x_316_, v___x_338_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v___x_339_);
v___x_341_ = v___x_302_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v_size_299_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v___x_339_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___redArg(lean_object* v_a_344_, lean_object* v_x_345_){
_start:
{
if (!lean_is_scalar(v_x_345_))
{
lean_object* v_key_347_; lean_object* v_value_348_; lean_object* v_tail_349_; uint8_t v___x_350_; 
v_key_347_ = lean_ctor_get(v_x_345_, 0);
v_value_348_ = lean_ctor_get(v_x_345_, 1);
v_tail_349_ = lean_ctor_get(v_x_345_, 2);
v___x_350_ = lean_expr_eqv(v_key_347_, v_a_344_);
if (v___x_350_ == 0)
{
v_x_345_ = v_tail_349_;
goto _start;
}
else
{
lean_object* v___x_352_; 
lean_inc(v_value_348_);
v___x_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_352_, 0, v_value_348_);
return v___x_352_;
}
}
else
{
lean_object* v___x_346_; 
v___x_346_ = lean_box(0);
return v___x_346_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___redArg___boxed(lean_object* v_a_353_, lean_object* v_x_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___redArg(v_a_353_, v_x_354_);
lean_dec(v_x_354_);
lean_dec_ref(v_a_353_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___redArg(lean_object* v_m_356_, lean_object* v_a_357_){
_start:
{
lean_object* v_buckets_358_; lean_object* v___x_359_; uint64_t v___x_360_; uint64_t v___x_361_; uint64_t v___x_362_; uint64_t v_fold_363_; uint64_t v___x_364_; uint64_t v___x_365_; uint64_t v___x_366_; size_t v___x_367_; size_t v___x_368_; size_t v___x_369_; size_t v___x_370_; size_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v_buckets_358_ = lean_ctor_get(v_m_356_, 1);
v___x_359_ = lean_array_get_size(v_buckets_358_);
v___x_360_ = l_Lean_Expr_hash(v_a_357_);
v___x_361_ = 32ULL;
v___x_362_ = lean_uint64_shift_right(v___x_360_, v___x_361_);
v_fold_363_ = lean_uint64_xor(v___x_360_, v___x_362_);
v___x_364_ = 16ULL;
v___x_365_ = lean_uint64_shift_right(v_fold_363_, v___x_364_);
v___x_366_ = lean_uint64_xor(v_fold_363_, v___x_365_);
v___x_367_ = lean_uint64_to_usize(v___x_366_);
v___x_368_ = lean_usize_of_nat(v___x_359_);
v___x_369_ = ((size_t)1ULL);
v___x_370_ = lean_usize_sub(v___x_368_, v___x_369_);
v___x_371_ = lean_usize_land(v___x_367_, v___x_370_);
v___x_372_ = lean_array_uget_borrowed(v_buckets_358_, v___x_371_);
v___x_373_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___redArg(v_a_357_, v___x_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___redArg___boxed(lean_object* v_m_374_, lean_object* v_a_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___redArg(v_m_374_, v_a_375_);
lean_dec_ref(v_a_375_);
lean_dec_ref(v_m_374_);
return v_res_376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___redArg(lean_object* v_e_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_op_380_; lean_object* v_exprToVarIndex_381_; lean_object* v_varToExpr_382_; lean_object* v___x_383_; 
v_op_380_ = lean_ctor_get(v_a_378_, 0);
v_exprToVarIndex_381_ = lean_ctor_get(v_a_378_, 1);
v_varToExpr_382_ = lean_ctor_get(v_a_378_, 2);
v___x_383_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___redArg(v_exprToVarIndex_381_, v_e_377_);
if (!lean_is_scalar(v___x_383_))
{
lean_object* v_val_399_; lean_object* v___x_400_; uint8_t v_tag_401_; 
lean_dec_ref(v_e_377_);
v_val_399_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_val_399_);
lean_dec_ref_known(v___x_383_, 1);
v___x_400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_400_, 0, v_val_399_);
lean_ctor_set(v___x_400_, 1, v_a_378_);
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
else
{
lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_395_; 
lean_inc_ref(v_varToExpr_382_);
lean_inc_ref(v_exprToVarIndex_381_);
lean_inc_ref(v_op_380_);
v_isSharedCheck_395_ = !lean_is_exclusive(v_a_378_);
if (v_isSharedCheck_395_ == 0)
{
lean_object* v_unused_396_; lean_object* v_unused_397_; lean_object* v_unused_398_; 
v_unused_396_ = lean_ctor_get(v_a_378_, 2);
lean_dec(v_unused_396_);
v_unused_397_ = lean_ctor_get(v_a_378_, 1);
lean_dec(v_unused_397_);
v_unused_398_ = lean_ctor_get(v_a_378_, 0);
lean_dec(v_unused_398_);
v___x_385_ = v_a_378_;
v_isShared_386_ = v_isSharedCheck_395_;
goto v_resetjp_384_;
}
else
{
lean_dec(v_a_378_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_395_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v_size_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_391_; 
v_size_387_ = lean_ctor_get(v_exprToVarIndex_381_, 0);
lean_inc_n(v_size_387_, 2);
lean_inc_ref(v_e_377_);
v___x_388_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1___redArg(v_exprToVarIndex_381_, v_e_377_, v_size_387_);
v___x_389_ = lean_array_push(v_varToExpr_382_, v_e_377_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 2, v___x_389_);
lean_ctor_set(v___x_385_, 1, v___x_388_);
v___x_391_ = v___x_385_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v_op_380_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_394_, 2, v___x_389_);
v___x_391_ = v_reuseFailAlloc_394_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
lean_object* v___x_392_; uint8_t v_tag_393_; 
v___x_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_392_, 0, v_size_387_);
lean_ctor_set(v___x_392_, 1, v___x_391_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___redArg___boxed(lean_object* v_e_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___redArg(v_e_402_, v_a_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar(lean_object* v_e_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___redArg(v_e_406_, v_a_407_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___boxed(lean_object* v_e_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_){
_start:
{
lean_object* v_res_426_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar(v_e_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_);
v_res_426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_426_, 0, _res.v0);
}
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0(lean_object* v_00_u03b2_427_, lean_object* v_m_428_, lean_object* v_a_429_){
_start:
{
lean_object* v___x_430_; 
v___x_430_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___redArg(v_m_428_, v_a_429_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0___boxed(lean_object* v_00_u03b2_431_, lean_object* v_m_432_, lean_object* v_a_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0(v_00_u03b2_431_, v_m_432_, v_a_433_);
lean_dec_ref(v_a_433_);
lean_dec_ref(v_m_432_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1(lean_object* v_00_u03b2_435_, lean_object* v_m_436_, lean_object* v_a_437_, lean_object* v_b_438_){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1___redArg(v_m_436_, v_a_437_, v_b_438_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0(lean_object* v_00_u03b2_440_, lean_object* v_a_441_, lean_object* v_x_442_){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___redArg(v_a_441_, v_x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_444_, lean_object* v_a_445_, lean_object* v_x_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__0_spec__0(v_00_u03b2_444_, v_a_445_, v_x_446_);
lean_dec(v_x_446_);
lean_dec_ref(v_a_445_);
return v_res_447_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2(lean_object* v_00_u03b2_448_, lean_object* v_a_449_, lean_object* v_x_450_){
_start:
{
uint8_t v___x_451_; 
v___x_451_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___redArg(v_a_449_, v_x_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2___boxed(lean_object* v_00_u03b2_452_, lean_object* v_a_453_, lean_object* v_x_454_){
_start:
{
uint8_t v_res_455_; lean_object* v_r_456_; 
v_res_455_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__2(v_00_u03b2_452_, v_a_453_, v_x_454_);
lean_dec(v_x_454_);
lean_dec_ref(v_a_453_);
v_r_456_ = lean_box(v_res_455_);
return v_r_456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3(lean_object* v_00_u03b2_457_, lean_object* v_data_458_){
_start:
{
lean_object* v___x_459_; 
v___x_459_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3___redArg(v_data_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__4(lean_object* v_00_u03b2_460_, lean_object* v_a_461_, lean_object* v_b_462_, lean_object* v_x_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__4___redArg(v_a_461_, v_b_462_, v_x_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_465_, lean_object* v_i_466_, lean_object* v_source_467_, lean_object* v_target_468_){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4___redArg(v_i_466_, v_source_467_, v_target_468_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_470_, lean_object* v_x_471_, lean_object* v_x_472_){
_start:
{
lean_object* v___x_473_; 
v___x_473_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar_spec__1_spec__3_spec__4_spec__5___redArg(v_x_471_, v_x_472_);
return v___x_473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(lean_object* v_msgData_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
lean_object* v___x_480_; lean_object* v_env_481_; uint8_t v___x_482_; lean_object* v_env_483_; lean_object* v___x_484_; lean_object* v_toCold_485_; lean_object* v_mctx_486_; lean_object* v_lctx_487_; lean_object* v_options_488_; lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v_tag_491_; 
v___x_480_ = lean_st_ref_get(v___y_478_);
v_env_481_ = lean_ctor_get(v___x_480_, 0);
lean_inc_ref(v_env_481_);
lean_dec(v___x_480_);
v___x_482_ = 0;
v_env_483_ = l_Lean_Environment_setRecordingDeps(v_env_481_, v___x_482_);
v___x_484_ = lean_st_ref_get(v___y_476_);
v_toCold_485_ = lean_ctor_get(v___y_477_, 0);
v_mctx_486_ = lean_ctor_get(v___x_484_, 0);
lean_inc_ref(v_mctx_486_);
lean_dec(v___x_484_);
v_lctx_487_ = lean_ctor_get(v___y_475_, 2);
v_options_488_ = lean_ctor_get(v_toCold_485_, 2);
lean_inc_ref(v_options_488_);
lean_inc_ref(v_lctx_487_);
v___x_489_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_489_, 0, v_env_483_);
lean_ctor_set(v___x_489_, 1, v_mctx_486_);
lean_ctor_set(v___x_489_, 2, v_lctx_487_);
lean_ctor_set(v___x_489_, 3, v_options_488_);
v___x_490_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_490_, 0, v___x_489_);
lean_ctor_set(v___x_490_, 1, v_msgData_474_);
v_tag_491_ = 0;
struct lean_results_1 _res = {v___x_490_, v_tag_491_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1___boxed(lean_object* v_msgData_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v_res_498_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(v_msgData_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
return v_res_498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___redArg(lean_object* v_msg_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
lean_object* v_ref_505_; lean_object* v___y_506_; uint8_t v___y_507_; lean_object* v___x_508_; uint8_t v_tag_509_; 
v_ref_505_ = lean_ctor_get(v___y_502_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(v_msg_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
lean_inc(v_ref_505_);
v___x_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_508_, 0, v_ref_505_);
lean_ctor_set(v___x_508_, 1, v___y_506_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___x_508_, v_tag_509_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___redArg___boxed(lean_object* v_msg_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_){
_start:
{
lean_object* v_res_516_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___redArg(v_msg_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_);
v_res_516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_516_, 0, _res.v0);
}
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__0(lean_object* v_a_517_, lean_object* v_a_518_){
_start:
{
if (!lean_is_scalar(v_a_517_))
{
lean_object* v_head_520_; lean_object* v_tail_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_530_; 
v_head_520_ = lean_ctor_get(v_a_517_, 0);
v_tail_521_ = lean_ctor_get(v_a_517_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v_a_517_);
if (v_isSharedCheck_530_ == 0)
{
v___x_523_ = v_a_517_;
v_isShared_524_ = v_isSharedCheck_530_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_tail_521_);
lean_inc(v_head_520_);
lean_dec(v_a_517_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_530_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_525_ = l_Lean_MessageData_ofExpr(v_head_520_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v_a_518_);
lean_ctor_set(v___x_523_, 0, v___x_525_);
v___x_527_ = v___x_523_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_a_518_);
v___x_527_ = v_reuseFailAlloc_529_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
v_a_517_ = v_tail_521_;
v_a_518_ = v___x_527_;
goto _start;
}
}
}
else
{
lean_object* v___x_519_; 
v___x_519_ = l_List_reverse___redArg(v_a_518_);
return v___x_519_;
}
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__1(void){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_532_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__0));
v___x_533_ = l_Lean_stringToMessageData(v___x_532_);
return v___x_533_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__3(void){
_start:
{
lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_535_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__2));
v___x_536_ = l_Lean_stringToMessageData(v___x_535_);
return v___x_536_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__5(void){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__4));
v___x_539_ = l_Lean_stringToMessageData(v___x_538_);
return v___x_539_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr(lean_object* v_idx_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_varToExpr_549_; lean_object* v___x_550_; uint8_t v___x_551_; 
v_varToExpr_549_ = lean_ctor_get(v_a_541_, 2);
v___x_550_ = lean_array_get_size(v_varToExpr_549_);
v___x_551_ = lean_nat_dec_lt(v_idx_540_, v___x_550_);
if (v___x_551_ == 0)
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
lean_inc_ref(v_varToExpr_549_);
lean_dec_ref(v_a_541_);
v___x_552_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__1);
v___x_553_ = l_Nat_reprFast(v_idx_540_);
v___x_554_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
v___x_555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_555_, 0, v___x_554_);
v___x_556_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_556_, 0, v___x_552_);
lean_ctor_set(v___x_556_, 1, v___x_555_);
v___x_557_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__3);
v___x_558_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_558_, 0, v___x_556_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
v___x_559_ = l_Nat_reprFast(v___x_550_);
v___x_560_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
v___x_561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_561_, 0, v___x_560_);
v___x_562_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_558_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
v___x_563_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__5, &l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___closed__5);
v___x_564_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_562_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
v___x_565_ = lean_array_to_list(v_varToExpr_549_);
v___x_566_ = lean_box(0);
v___x_567_ = l_List_mapTR_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__0(v___x_565_, v___x_566_);
v___x_568_ = l_Lean_MessageData_ofList(v___x_567_);
v___x_569_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_564_);
lean_ctor_set(v___x_569_, 1, v___x_568_);
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___redArg(v___x_569_, v_a_544_, v_a_545_, v_a_546_, v_a_547_);
}
else
{
lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v_tag_574_; 
v___x_572_ = lean_array_fget(v_varToExpr_549_, v_idx_540_);
v___x_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_573_, 0, v___x_572_);
lean_ctor_set(v___x_573_, 1, v_a_541_);
v_tag_574_ = 0;
struct lean_results_1 _res = {v___x_573_, v_tag_574_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr___boxed(lean_object* v_idx_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v_res_584_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr(v_idx_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_);
v_res_584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_584_, 0, _res.v0);
}
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
lean_dec(v_a_580_);
lean_dec_ref(v_a_579_);
lean_dec(v_a_578_);
lean_dec_ref(v_a_577_);
lean_dec(v_idx_575_);
return v_res_584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1(lean_object* v_00_u03b1_585_, lean_object* v_msg_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___redArg(v_msg_586_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1___boxed(lean_object* v_00_u03b1_597_, lean_object* v_msg_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1(v_00_u03b1_597_, v_msg_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec_ref(v___y_599_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___lam__0(lean_object* v_c_608_){
_start:
{
lean_object* v___y_610_; 
if (!lean_is_scalar(v_c_608_))
{
lean_object* v_val_615_; 
v_val_615_ = lean_ctor_get(v_c_608_, 0);
v___y_610_ = v_val_615_;
goto v___jp_609_;
}
else
{
lean_object* v___x_614_; 
v___x_614_ = lean_unsigned_to_nat(0u);
v___y_610_ = v___x_614_;
goto v___jp_609_;
}
v___jp_609_:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_611_ = lean_unsigned_to_nat(1u);
v___x_612_ = lean_nat_add(v___y_610_, v___x_611_);
v___x_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
return v___x_613_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___lam__0___boxed(lean_object* v_c_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___lam__0(v_c_616_);
lean_dec(v_c_616_);
return v_res_617_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = lean_box(0);
v___x_619_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___lam__0(v___x_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2(lean_object* v_a_620_, lean_object* v_x_621_){
_start:
{
if (!lean_is_scalar(v_x_621_))
{
lean_object* v_key_625_; lean_object* v_value_626_; lean_object* v_tail_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_642_; 
v_key_625_ = lean_ctor_get(v_x_621_, 0);
v_value_626_ = lean_ctor_get(v_x_621_, 1);
v_tail_627_ = lean_ctor_get(v_x_621_, 2);
v_isSharedCheck_642_ = !lean_is_exclusive(v_x_621_);
if (v_isSharedCheck_642_ == 0)
{
v___x_629_ = v_x_621_;
v_isShared_630_ = v_isSharedCheck_642_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_tail_627_);
lean_inc(v_value_626_);
lean_inc(v_key_625_);
lean_dec(v_x_621_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_642_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
uint8_t v___x_631_; 
v___x_631_ = lean_nat_dec_eq(v_key_625_, v_a_620_);
if (v___x_631_ == 0)
{
lean_object* v_tail_632_; lean_object* v___x_634_; 
v_tail_632_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2(v_a_620_, v_tail_627_);
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 2, v_tail_632_);
v___x_634_ = v___x_629_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v_key_625_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_value_626_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v_tail_632_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
else
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v_val_638_; lean_object* v___x_640_; 
lean_dec(v_key_625_);
v___x_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_636_, 0, v_value_626_);
v___x_637_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___lam__0(v___x_636_);
lean_dec_ref_known(v___x_636_, 1);
v_val_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_val_638_);
lean_dec(v___x_637_);
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 1, v_val_638_);
lean_ctor_set(v___x_629_, 0, v_a_620_);
v___x_640_ = v___x_629_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_a_620_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_val_638_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_tail_627_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
}
else
{
lean_object* v___x_622_; lean_object* v_val_623_; lean_object* v___x_624_; 
v___x_622_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___closed__0, &l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2___closed__0);
v_val_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_val_623_);
v___x_624_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_624_, 0, v_a_620_);
lean_ctor_set(v___x_624_, 1, v_val_623_);
lean_ctor_set(v___x_624_, 2, v_x_621_);
return v___x_624_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_643_, lean_object* v_x_644_){
_start:
{
if (!lean_is_scalar(v_x_644_))
{
lean_object* v_key_645_; lean_object* v_value_646_; lean_object* v_tail_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_670_; 
v_key_645_ = lean_ctor_get(v_x_644_, 0);
v_value_646_ = lean_ctor_get(v_x_644_, 1);
v_tail_647_ = lean_ctor_get(v_x_644_, 2);
v_isSharedCheck_670_ = !lean_is_exclusive(v_x_644_);
if (v_isSharedCheck_670_ == 0)
{
v___x_649_ = v_x_644_;
v_isShared_650_ = v_isSharedCheck_670_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_tail_647_);
lean_inc(v_value_646_);
lean_inc(v_key_645_);
lean_dec(v_x_644_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_670_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_651_; uint64_t v___x_652_; uint64_t v___x_653_; uint64_t v___x_654_; uint64_t v_fold_655_; uint64_t v___x_656_; uint64_t v___x_657_; uint64_t v___x_658_; size_t v___x_659_; size_t v___x_660_; size_t v___x_661_; size_t v___x_662_; size_t v___x_663_; lean_object* v___x_664_; lean_object* v___x_666_; 
v___x_651_ = lean_array_get_size(v_x_643_);
v___x_652_ = lean_uint64_of_nat(v_key_645_);
v___x_653_ = 32ULL;
v___x_654_ = lean_uint64_shift_right(v___x_652_, v___x_653_);
v_fold_655_ = lean_uint64_xor(v___x_652_, v___x_654_);
v___x_656_ = 16ULL;
v___x_657_ = lean_uint64_shift_right(v_fold_655_, v___x_656_);
v___x_658_ = lean_uint64_xor(v_fold_655_, v___x_657_);
v___x_659_ = lean_uint64_to_usize(v___x_658_);
v___x_660_ = lean_usize_of_nat(v___x_651_);
v___x_661_ = ((size_t)1ULL);
v___x_662_ = lean_usize_sub(v___x_660_, v___x_661_);
v___x_663_ = lean_usize_land(v___x_659_, v___x_662_);
v___x_664_ = lean_array_uget_borrowed(v_x_643_, v___x_663_);
lean_inc(v___x_664_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 2, v___x_664_);
v___x_666_ = v___x_649_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_key_645_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_value_646_);
lean_ctor_set(v_reuseFailAlloc_669_, 2, v___x_664_);
v___x_666_ = v_reuseFailAlloc_669_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
lean_object* v___x_667_; 
v___x_667_ = lean_array_uset(v_x_643_, v___x_663_, v___x_666_);
v_x_643_ = v___x_667_;
v_x_644_ = v_tail_647_;
goto _start;
}
}
}
else
{
return v_x_643_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2___redArg(lean_object* v_i_671_, lean_object* v_source_672_, lean_object* v_target_673_){
_start:
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = lean_array_get_size(v_source_672_);
v___x_675_ = lean_nat_dec_lt(v_i_671_, v___x_674_);
if (v___x_675_ == 0)
{
lean_dec_ref(v_source_672_);
lean_dec(v_i_671_);
return v_target_673_;
}
else
{
lean_object* v_xs_676_; lean_object* v_es_677_; lean_object* v___x_678_; lean_object* v_source_679_; lean_object* v_target_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v_xs_676_ = lean_ensure_exclusive_array(v_source_672_);
v_es_677_ = lean_array_fget_borrowed(v_xs_676_, v_i_671_);
v___x_678_ = lean_box(0);
v_source_679_ = lean_array_fset_exclusive_no_dec(v_xs_676_, v_i_671_, v___x_678_);
v_target_680_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2_spec__3___redArg(v_target_673_, v_es_677_);
v___x_681_ = lean_unsigned_to_nat(1u);
v___x_682_ = lean_nat_add(v_i_671_, v___x_681_);
lean_dec(v_i_671_);
v_i_671_ = v___x_682_;
v_source_672_ = v_source_679_;
v_target_673_ = v_target_680_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1___redArg(lean_object* v_data_684_){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v_nbuckets_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_685_ = lean_array_get_size(v_data_684_);
v___x_686_ = lean_unsigned_to_nat(2u);
v_nbuckets_687_ = lean_nat_mul(v___x_685_, v___x_686_);
v___x_688_ = lean_unsigned_to_nat(0u);
v___x_689_ = lean_box(0);
v___x_690_ = lean_mk_array(v_nbuckets_687_, v___x_689_);
v___x_691_ = lean_array_propagate_mark(v_data_684_, v___x_690_);
v___x_692_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2___redArg(v___x_688_, v_data_684_, v___x_691_);
return v___x_692_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(lean_object* v_a_693_, lean_object* v_x_694_){
_start:
{
if (!lean_is_scalar(v_x_694_))
{
lean_object* v_key_696_; lean_object* v_tail_697_; uint8_t v___x_698_; 
v_key_696_ = lean_ctor_get(v_x_694_, 0);
v_tail_697_ = lean_ctor_get(v_x_694_, 2);
v___x_698_ = lean_nat_dec_eq(v_key_696_, v_a_693_);
if (v___x_698_ == 0)
{
v_x_694_ = v_tail_697_;
goto _start;
}
else
{
return v___x_698_;
}
}
else
{
uint8_t v___x_695_; 
v___x_695_ = 0;
return v___x_695_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg___boxed(lean_object* v_a_700_, lean_object* v_x_701_){
_start:
{
uint8_t v_res_702_; lean_object* v_r_703_; 
v_res_702_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(v_a_700_, v_x_701_);
lean_dec(v_x_701_);
lean_dec(v_a_700_);
v_r_703_ = lean_box(v_res_702_);
return v_r_703_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0(lean_object* v_m_704_, lean_object* v_a_705_){
_start:
{
lean_object* v_size_706_; lean_object* v_buckets_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_755_; 
v_size_706_ = lean_ctor_get(v_m_704_, 0);
v_buckets_707_ = lean_ctor_get(v_m_704_, 1);
v_isSharedCheck_755_ = !lean_is_exclusive(v_m_704_);
if (v_isSharedCheck_755_ == 0)
{
v___x_709_ = v_m_704_;
v_isShared_710_ = v_isSharedCheck_755_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_buckets_707_);
lean_inc(v_size_706_);
lean_dec(v_m_704_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_755_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_711_; uint64_t v___x_712_; uint64_t v___x_713_; uint64_t v___x_714_; uint64_t v_fold_715_; uint64_t v___x_716_; uint64_t v___x_717_; uint64_t v___x_718_; size_t v___x_719_; size_t v___x_720_; size_t v___x_721_; size_t v___x_722_; size_t v___x_723_; lean_object* v_bkt_724_; uint8_t v___x_725_; 
v___x_711_ = lean_array_get_size(v_buckets_707_);
v___x_712_ = lean_uint64_of_nat(v_a_705_);
v___x_713_ = 32ULL;
v___x_714_ = lean_uint64_shift_right(v___x_712_, v___x_713_);
v_fold_715_ = lean_uint64_xor(v___x_712_, v___x_714_);
v___x_716_ = 16ULL;
v___x_717_ = lean_uint64_shift_right(v_fold_715_, v___x_716_);
v___x_718_ = lean_uint64_xor(v_fold_715_, v___x_717_);
v___x_719_ = lean_uint64_to_usize(v___x_718_);
v___x_720_ = lean_usize_of_nat(v___x_711_);
v___x_721_ = ((size_t)1ULL);
v___x_722_ = lean_usize_sub(v___x_720_, v___x_721_);
v___x_723_ = lean_usize_land(v___x_719_, v___x_722_);
v_bkt_724_ = lean_array_uget_borrowed(v_buckets_707_, v___x_723_);
v___x_725_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(v_a_705_, v_bkt_724_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; lean_object* v_size_x27_727_; lean_object* v___x_728_; lean_object* v_buckets_x27_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v___x_726_ = lean_unsigned_to_nat(1u);
v_size_x27_727_ = lean_nat_add(v_size_706_, v___x_726_);
lean_dec(v_size_706_);
lean_inc(v_bkt_724_);
v___x_728_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_728_, 0, v_a_705_);
lean_ctor_set(v___x_728_, 1, v___x_726_);
lean_ctor_set(v___x_728_, 2, v_bkt_724_);
v_buckets_x27_729_ = lean_array_uset(v_buckets_707_, v___x_723_, v___x_728_);
v___x_730_ = lean_unsigned_to_nat(4u);
v___x_731_ = lean_nat_mul(v_size_x27_727_, v___x_730_);
v___x_732_ = lean_unsigned_to_nat(3u);
v___x_733_ = lean_nat_div(v___x_731_, v___x_732_);
lean_dec(v___x_731_);
v___x_734_ = lean_array_get_size(v_buckets_x27_729_);
v___x_735_ = lean_nat_dec_le(v___x_733_, v___x_734_);
lean_dec(v___x_733_);
if (v___x_735_ == 0)
{
lean_object* v_val_736_; lean_object* v___x_738_; 
v_val_736_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1___redArg(v_buckets_x27_729_);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v_val_736_);
lean_ctor_set(v___x_709_, 0, v_size_x27_727_);
v___x_738_ = v___x_709_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_size_x27_727_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_val_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
else
{
lean_object* v___x_741_; 
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v_buckets_x27_729_);
lean_ctor_set(v___x_709_, 0, v_size_x27_727_);
v___x_741_ = v___x_709_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_size_x27_727_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_buckets_x27_729_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
else
{
lean_object* v___x_743_; lean_object* v_buckets_x27_744_; lean_object* v_bkt_x27_745_; lean_object* v___y_747_; uint8_t v___x_752_; 
lean_inc(v_bkt_724_);
v___x_743_ = lean_box(0);
v_buckets_x27_744_ = lean_array_uset(v_buckets_707_, v___x_723_, v___x_743_);
lean_inc(v_a_705_);
v_bkt_x27_745_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__2(v_a_705_, v_bkt_724_);
v___x_752_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(v_a_705_, v_bkt_x27_745_);
lean_dec(v_a_705_);
if (v___x_752_ == 0)
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = lean_unsigned_to_nat(1u);
v___x_754_ = lean_nat_sub(v_size_706_, v___x_753_);
lean_dec(v_size_706_);
v___y_747_ = v___x_754_;
goto v___jp_746_;
}
else
{
v___y_747_ = v_size_706_;
goto v___jp_746_;
}
v___jp_746_:
{
lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_748_ = lean_array_uset(v_buckets_x27_744_, v___x_723_, v_bkt_x27_745_);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v___x_748_);
lean_ctor_set(v___x_709_, 0, v___y_747_);
v___x_750_ = v___x_709_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___y_747_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v___x_748_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(lean_object* v_coeff_756_, lean_object* v_e_757_, lean_object* v_a_758_){
_start:
{
lean_object* v___y_760_; uint8_t v___y_761_; lean_object* v_fst_762_; lean_object* v_snd_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_772_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_exprToVar___redArg(v_e_757_, v_a_758_);
v___y_760_ = _res.v0;
v___y_761_ = _res.v1;
}
v_fst_762_ = lean_ctor_get(v___y_760_, 0);
v_snd_763_ = lean_ctor_get(v___y_760_, 1);
v_isSharedCheck_772_ = !lean_is_exclusive(v___y_760_);
if (v_isSharedCheck_772_ == 0)
{
v___x_765_ = v___y_760_;
v_isShared_766_ = v_isSharedCheck_772_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_snd_763_);
lean_inc(v_fst_762_);
lean_dec(v___y_760_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_772_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; lean_object* v___x_769_; 
v___x_767_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0(v_coeff_756_, v_fst_762_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v___x_767_);
v___x_769_ = v___x_765_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_snd_763_);
v___x_769_ = v_reuseFailAlloc_771_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
uint8_t v_tag_770_; 
v_tag_770_ = 0;
struct lean_results_1 _res = {v___x_769_, v_tag_770_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg___boxed(lean_object* v_coeff_773_, lean_object* v_e_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(v_coeff_773_, v_e_774_, v_a_775_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar(lean_object* v_coeff_778_, lean_object* v_e_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(v_coeff_778_, v_e_779_, v_a_780_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___boxed(lean_object* v_coeff_790_, lean_object* v_e_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v_res_800_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar(v_coeff_790_, v_e_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_, v_a_797_, v_a_798_);
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
lean_dec(v_a_798_);
lean_dec_ref(v_a_797_);
lean_dec(v_a_796_);
lean_dec_ref(v_a_795_);
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
return v_res_800_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0(lean_object* v_00_u03b2_801_, lean_object* v_a_802_, lean_object* v_x_803_){
_start:
{
uint8_t v___x_804_; 
v___x_804_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(v_a_802_, v_x_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_805_, lean_object* v_a_806_, lean_object* v_x_807_){
_start:
{
uint8_t v_res_808_; lean_object* v_r_809_; 
v_res_808_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0(v_00_u03b2_805_, v_a_806_, v_x_807_);
lean_dec(v_x_807_);
lean_dec(v_a_806_);
v_r_809_ = lean_box(v_res_808_);
return v_r_809_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1(lean_object* v_00_u03b2_810_, lean_object* v_data_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1___redArg(v_data_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_813_, lean_object* v_i_814_, lean_object* v_source_815_, lean_object* v_target_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2___redArg(v_i_814_, v_source_815_, v_target_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_818_, lean_object* v_x_819_, lean_object* v_x_820_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1_spec__2_spec__3___redArg(v_x_819_, v_x_820_);
return v___x_821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg(lean_object* v_cls_825_, lean_object* v_msg_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
lean_object* v_ref_833_; lean_object* v___y_834_; uint8_t v___y_835_; lean_object* v___x_836_; lean_object* v_traceState_837_; lean_object* v_env_838_; lean_object* v_nextMacroScope_839_; lean_object* v_ngen_840_; lean_object* v_auxDeclNGen_841_; lean_object* v_cache_842_; lean_object* v_recordedDeps_843_; lean_object* v_messages_844_; lean_object* v_infoState_845_; lean_object* v_snapshotTasks_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_875_; 
v_ref_833_ = lean_ctor_get(v___y_830_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(v_msg_826_, v___y_828_, v___y_829_, v___y_830_, v___y_831_);
v___y_834_ = _res.v0;
v___y_835_ = _res.v1;
}
v___x_836_ = lean_st_ref_take(v___y_831_);
v_traceState_837_ = lean_ctor_get(v___x_836_, 4);
v_env_838_ = lean_ctor_get(v___x_836_, 0);
v_nextMacroScope_839_ = lean_ctor_get(v___x_836_, 1);
v_ngen_840_ = lean_ctor_get(v___x_836_, 2);
v_auxDeclNGen_841_ = lean_ctor_get(v___x_836_, 3);
v_cache_842_ = lean_ctor_get(v___x_836_, 5);
v_recordedDeps_843_ = lean_ctor_get(v___x_836_, 6);
v_messages_844_ = lean_ctor_get(v___x_836_, 7);
v_infoState_845_ = lean_ctor_get(v___x_836_, 8);
v_snapshotTasks_846_ = lean_ctor_get(v___x_836_, 9);
v_isSharedCheck_875_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_875_ == 0)
{
v___x_848_ = v___x_836_;
v_isShared_849_ = v_isSharedCheck_875_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_snapshotTasks_846_);
lean_inc(v_infoState_845_);
lean_inc(v_messages_844_);
lean_inc(v_recordedDeps_843_);
lean_inc(v_cache_842_);
lean_inc(v_traceState_837_);
lean_inc(v_auxDeclNGen_841_);
lean_inc(v_ngen_840_);
lean_inc(v_nextMacroScope_839_);
lean_inc(v_env_838_);
lean_dec(v___x_836_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_875_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
uint64_t v_tid_850_; lean_object* v_traces_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_874_; 
v_tid_850_ = lean_ctor_get_uint64(v_traceState_837_, sizeof(void*)*1);
v_traces_851_ = lean_ctor_get(v_traceState_837_, 0);
v_isSharedCheck_874_ = !lean_is_exclusive(v_traceState_837_);
if (v_isSharedCheck_874_ == 0)
{
v___x_853_ = v_traceState_837_;
v_isShared_854_ = v_isSharedCheck_874_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_traces_851_);
lean_dec(v_traceState_837_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_874_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_855_; lean_object* v___x_856_; double v___x_857_; uint8_t v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_866_; 
v___x_855_ = lean_box(0);
v___x_856_ = lean_box(0);
v___x_857_ = lean_float_of_bits(0ULL);
v___x_858_ = 0;
v___x_859_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__0));
v___x_860_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_860_, 0, v_cls_825_);
lean_ctor_set(v___x_860_, 1, v___x_856_);
lean_ctor_set(v___x_860_, 2, v___x_859_);
lean_ctor_set_float(v___x_860_, sizeof(void*)*3, v___x_857_);
lean_ctor_set_float(v___x_860_, sizeof(void*)*3 + 8, v___x_857_);
lean_ctor_set_uint8(v___x_860_, sizeof(void*)*3 + 16, v___x_858_);
v___x_861_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__1));
v___x_862_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_862_, 0, v___x_860_);
lean_ctor_set(v___x_862_, 1, v___y_834_);
lean_ctor_set(v___x_862_, 2, v___x_861_);
lean_inc(v_ref_833_);
v___x_863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_863_, 0, v_ref_833_);
lean_ctor_set(v___x_863_, 1, v___x_862_);
v___x_864_ = l_Lean_PersistentArray_push___redArg(v_traces_851_, v___x_863_);
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 0, v___x_864_);
v___x_866_ = v___x_853_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v___x_864_);
lean_ctor_set_uint64(v_reuseFailAlloc_873_, sizeof(void*)*1, v_tid_850_);
v___x_866_ = v_reuseFailAlloc_873_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_868_; 
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 4, v___x_866_);
v___x_868_ = v___x_848_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_env_838_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v_nextMacroScope_839_);
lean_ctor_set(v_reuseFailAlloc_872_, 2, v_ngen_840_);
lean_ctor_set(v_reuseFailAlloc_872_, 3, v_auxDeclNGen_841_);
lean_ctor_set(v_reuseFailAlloc_872_, 4, v___x_866_);
lean_ctor_set(v_reuseFailAlloc_872_, 5, v_cache_842_);
lean_ctor_set(v_reuseFailAlloc_872_, 6, v_recordedDeps_843_);
lean_ctor_set(v_reuseFailAlloc_872_, 7, v_messages_844_);
lean_ctor_set(v_reuseFailAlloc_872_, 8, v_infoState_845_);
lean_ctor_set(v_reuseFailAlloc_872_, 9, v_snapshotTasks_846_);
v___x_868_ = v_reuseFailAlloc_872_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v_tag_871_; 
v___x_869_ = lean_st_ref_put(v___y_831_, v___x_868_);
v___x_870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_870_, 0, v___x_855_);
lean_ctor_set(v___x_870_, 1, v___y_827_);
v_tag_871_ = 0;
struct lean_results_1 _res = {v___x_870_, v_tag_871_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___boxed(lean_object* v_cls_876_, lean_object* v_msg_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_){
_start:
{
lean_object* v_res_884_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg(v_cls_876_, v_msg_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_);
v_res_884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_884_, 0, _res.v0);
}
lean_dec(v___y_882_);
lean_dec_ref(v___y_881_);
lean_dec(v___y_880_);
lean_dec_ref(v___y_879_);
return v_res_884_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6(void){
_start:
{
lean_object* v_cls_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v_cls_895_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3));
v___x_896_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__5));
v___x_897_ = l_Lean_Name_append(v___x_896_, v_cls_895_);
return v___x_897_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__8(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_899_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__7));
v___x_900_ = l_Lean_stringToMessageData(v___x_899_);
return v___x_900_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__10(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__9));
v___x_903_ = l_Lean_stringToMessageData(v___x_902_);
return v___x_903_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__12(void){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__11));
v___x_906_ = l_Lean_stringToMessageData(v___x_905_);
return v___x_906_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__14(void){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_908_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__13));
v___x_909_ = l_Lean_stringToMessageData(v___x_908_);
return v___x_909_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go(lean_object* v_op_910_, lean_object* v_coeff_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
if (lean_ptr_tag(v_a_912_) == 5)
{
lean_object* v_fn_921_; 
v_fn_921_ = lean_ctor_get(v_a_912_, 0);
if (lean_ptr_tag(v_fn_921_) == 5)
{
lean_object* v_arg_922_; lean_object* v_fn_923_; lean_object* v_arg_924_; uint8_t v___x_925_; 
v_arg_922_ = lean_ctor_get(v_a_912_, 1);
v_fn_923_ = lean_ctor_get(v_fn_921_, 0);
v_arg_924_ = lean_ctor_get(v_fn_921_, 1);
v___x_925_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_isSameKind___redArg(v_fn_923_);
if (v___x_925_ == 0)
{
lean_object* v_toCold_926_; lean_object* v_options_927_; uint8_t v_hasTrace_928_; 
v_toCold_926_ = lean_ctor_get(v_a_918_, 0);
v_options_927_ = lean_ctor_get(v_toCold_926_, 2);
v_hasTrace_928_ = lean_ctor_get_uint8(v_options_927_, sizeof(void*)*1);
if (v_hasTrace_928_ == 0)
{
lean_dec_ref(v_op_910_);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(v_coeff_911_, v_a_912_, v_a_913_);
}
else
{
lean_object* v_inheritedTraceOptions_931_; lean_object* v_cls_932_; lean_object* v___x_933_; uint8_t v___x_934_; 
v_inheritedTraceOptions_931_ = lean_ctor_get(v_toCold_926_, 11);
v_cls_932_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3));
v___x_933_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6);
v___x_934_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_931_, v_options_927_, v___x_933_);
if (v___x_934_ == 0)
{
lean_dec_ref(v_op_910_);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(v_coeff_911_, v_a_912_, v_a_913_);
}
else
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___y_954_; uint8_t v___y_955_; 
v___x_937_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__8, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__8_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__8);
lean_inc_ref(v_fn_923_);
v___x_938_ = l_Lean_MessageData_ofExpr(v_fn_923_);
v___x_939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_939_, 0, v___x_937_);
lean_ctor_set(v___x_939_, 1, v___x_938_);
v___x_940_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__10);
v___x_941_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_939_);
lean_ctor_set(v___x_941_, 1, v___x_940_);
lean_inc_ref(v_arg_924_);
v___x_942_ = l_Lean_MessageData_ofExpr(v_arg_924_);
v___x_943_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_943_, 0, v___x_941_);
lean_ctor_set(v___x_943_, 1, v___x_942_);
v___x_944_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
lean_ctor_set(v___x_944_, 1, v___x_940_);
lean_inc_ref(v_arg_922_);
v___x_945_ = l_Lean_MessageData_ofExpr(v_arg_922_);
v___x_946_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_946_, 0, v___x_944_);
lean_ctor_set(v___x_946_, 1, v___x_945_);
v___x_947_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__12, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__12_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__12);
v___x_948_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_948_, 0, v___x_946_);
lean_ctor_set(v___x_948_, 1, v___x_947_);
v___x_949_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_op_910_);
v___x_950_ = l_Lean_MessageData_ofExpr(v___x_949_);
v___x_951_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_951_, 0, v___x_948_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
v___x_952_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__14, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__14_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__14);
v___x_953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_953_, 0, v___x_951_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg(v_cls_932_, v___x_953_, v_a_913_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
v___y_954_ = _res.v0;
v___y_955_ = _res.v1;
}
if (v___y_955_ == 0)
{
lean_object* v_snd_956_; 
v_snd_956_ = lean_ctor_get(v___y_954_, 1);
lean_inc(v_snd_956_);
lean_dec(v___y_954_);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(v_coeff_911_, v_a_912_, v_snd_956_);
}
else
{
uint8_t v_tag_959_; 
lean_dec_ref_known(v_a_912_, 2);
lean_dec_ref(v_coeff_911_);
v_tag_959_ = 1;
struct lean_results_1 _res = {v___y_954_, v_tag_959_};
return _res;
}
}
}
}
else
{
lean_object* v___y_960_; uint8_t v___y_961_; 
lean_inc_ref(v_arg_924_);
lean_inc_ref(v_arg_922_);
lean_dec_ref_known(v_a_912_, 2);
lean_inc_ref(v_op_910_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go(v_op_910_, v_coeff_911_, v_arg_924_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
lean_object* v_fst_962_; lean_object* v_snd_963_; 
v_fst_962_ = lean_ctor_get(v___y_960_, 0);
lean_inc(v_fst_962_);
v_snd_963_ = lean_ctor_get(v___y_960_, 1);
lean_inc(v_snd_963_);
lean_dec(v___y_960_);
v_coeff_911_ = v_fst_962_;
v_a_912_ = v_arg_922_;
v_a_913_ = v_snd_963_;
goto _start;
}
else
{
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_op_910_);
struct lean_results_1 _res = {v___y_960_, v___y_961_};
return _res;
}
}
}
else
{
lean_dec_ref(v_op_910_);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(v_coeff_911_, v_a_912_, v_a_913_);
}
}
else
{
lean_dec_ref(v_op_910_);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar___redArg(v_coeff_911_, v_a_912_, v_a_913_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___boxed(lean_object* v_op_970_, lean_object* v_coeff_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
lean_object* v_res_981_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go(v_op_970_, v_coeff_971_, v_a_972_, v_a_973_, v_a_974_, v_a_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_);
v_res_981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_981_, 0, _res.v0);
}
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
lean_dec(v_a_977_);
lean_dec_ref(v_a_976_);
lean_dec(v_a_975_);
lean_dec_ref(v_a_974_);
return v_res_981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0(lean_object* v_cls_982_, lean_object* v_msg_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg(v_cls_982_, v_msg_983_, v___y_984_, v___y_987_, v___y_988_, v___y_989_, v___y_990_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___boxed(lean_object* v_cls_994_, lean_object* v_msg_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_){
_start:
{
lean_object* v_res_1004_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0(v_cls_994_, v_msg_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_);
v_res_1004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1004_, 0, _res.v0);
}
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
return v_res_1004_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0(void){
_start:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1005_ = lean_box(0);
v___x_1006_ = lean_unsigned_to_nat(16u);
v___x_1007_ = lean_mk_array(v___x_1006_, v___x_1005_);
return v___x_1007_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1(void){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1008_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0);
v___x_1009_ = lean_unsigned_to_nat(0u);
v___x_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v___x_1008_);
return v___x_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients(lean_object* v_op_1011_, lean_object* v_e_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go(v_op_1011_, v___x_1021_, v_e_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___boxed(lean_object* v_op_1024_, lean_object* v_e_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v_res_1034_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients(v_op_1024_, v_e_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_);
v_res_1034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1034_, 0, _res.v0);
}
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
lean_dec(v_a_1030_);
lean_dec_ref(v_a_1029_);
lean_dec(v_a_1028_);
lean_dec_ref(v_a_1027_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___redArg(lean_object* v_a_1035_, lean_object* v_x_1036_){
_start:
{
if (!lean_is_scalar(v_x_1036_))
{
lean_object* v_key_1038_; lean_object* v_value_1039_; lean_object* v_tail_1040_; uint8_t v___x_1041_; 
v_key_1038_ = lean_ctor_get(v_x_1036_, 0);
v_value_1039_ = lean_ctor_get(v_x_1036_, 1);
v_tail_1040_ = lean_ctor_get(v_x_1036_, 2);
v___x_1041_ = lean_nat_dec_eq(v_key_1038_, v_a_1035_);
if (v___x_1041_ == 0)
{
v_x_1036_ = v_tail_1040_;
goto _start;
}
else
{
lean_object* v___x_1043_; 
lean_inc(v_value_1039_);
v___x_1043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1043_, 0, v_value_1039_);
return v___x_1043_;
}
}
else
{
lean_object* v___x_1037_; 
v___x_1037_ = lean_box(0);
return v___x_1037_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___redArg___boxed(lean_object* v_a_1044_, lean_object* v_x_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___redArg(v_a_1044_, v_x_1045_);
lean_dec(v_x_1045_);
lean_dec(v_a_1044_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___redArg(lean_object* v_m_1047_, lean_object* v_a_1048_){
_start:
{
lean_object* v_buckets_1049_; lean_object* v___x_1050_; uint64_t v___x_1051_; uint64_t v___x_1052_; uint64_t v___x_1053_; uint64_t v_fold_1054_; uint64_t v___x_1055_; uint64_t v___x_1056_; uint64_t v___x_1057_; size_t v___x_1058_; size_t v___x_1059_; size_t v___x_1060_; size_t v___x_1061_; size_t v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v_buckets_1049_ = lean_ctor_get(v_m_1047_, 1);
v___x_1050_ = lean_array_get_size(v_buckets_1049_);
v___x_1051_ = lean_uint64_of_nat(v_a_1048_);
v___x_1052_ = 32ULL;
v___x_1053_ = lean_uint64_shift_right(v___x_1051_, v___x_1052_);
v_fold_1054_ = lean_uint64_xor(v___x_1051_, v___x_1053_);
v___x_1055_ = 16ULL;
v___x_1056_ = lean_uint64_shift_right(v_fold_1054_, v___x_1055_);
v___x_1057_ = lean_uint64_xor(v_fold_1054_, v___x_1056_);
v___x_1058_ = lean_uint64_to_usize(v___x_1057_);
v___x_1059_ = lean_usize_of_nat(v___x_1050_);
v___x_1060_ = ((size_t)1ULL);
v___x_1061_ = lean_usize_sub(v___x_1059_, v___x_1060_);
v___x_1062_ = lean_usize_land(v___x_1058_, v___x_1061_);
v___x_1063_ = lean_array_uget_borrowed(v_buckets_1049_, v___x_1062_);
v___x_1064_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___redArg(v_a_1048_, v___x_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___redArg___boxed(lean_object* v_m_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___redArg(v_m_1065_, v_a_1066_);
lean_dec(v_a_1066_);
lean_dec_ref(v_m_1065_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3_spec__5___redArg(lean_object* v_a_1068_, lean_object* v_b_1069_, lean_object* v_x_1070_){
_start:
{
if (!lean_is_scalar(v_x_1070_))
{
lean_object* v_key_1071_; lean_object* v_value_1072_; lean_object* v_tail_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1085_; 
v_key_1071_ = lean_ctor_get(v_x_1070_, 0);
v_value_1072_ = lean_ctor_get(v_x_1070_, 1);
v_tail_1073_ = lean_ctor_get(v_x_1070_, 2);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_x_1070_);
if (v_isSharedCheck_1085_ == 0)
{
v___x_1075_ = v_x_1070_;
v_isShared_1076_ = v_isSharedCheck_1085_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_tail_1073_);
lean_inc(v_value_1072_);
lean_inc(v_key_1071_);
lean_dec(v_x_1070_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1085_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
uint8_t v___x_1077_; 
v___x_1077_ = lean_nat_dec_eq(v_key_1071_, v_a_1068_);
if (v___x_1077_ == 0)
{
lean_object* v___x_1078_; lean_object* v___x_1080_; 
v___x_1078_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3_spec__5___redArg(v_a_1068_, v_b_1069_, v_tail_1073_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 2, v___x_1078_);
v___x_1080_ = v___x_1075_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v_key_1071_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v_value_1072_);
lean_ctor_set(v_reuseFailAlloc_1081_, 2, v___x_1078_);
v___x_1080_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
return v___x_1080_;
}
}
else
{
lean_object* v___x_1083_; 
lean_dec(v_value_1072_);
lean_dec(v_key_1071_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 1, v_b_1069_);
lean_ctor_set(v___x_1075_, 0, v_a_1068_);
v___x_1083_ = v___x_1075_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v_a_1068_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_b_1069_);
lean_ctor_set(v_reuseFailAlloc_1084_, 2, v_tail_1073_);
v___x_1083_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
return v___x_1083_;
}
}
}
}
else
{
lean_dec(v_b_1069_);
lean_dec(v_a_1068_);
return v_x_1070_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3___redArg(lean_object* v_m_1086_, lean_object* v_a_1087_, lean_object* v_b_1088_){
_start:
{
lean_object* v_size_1089_; lean_object* v_buckets_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1133_; 
v_size_1089_ = lean_ctor_get(v_m_1086_, 0);
v_buckets_1090_ = lean_ctor_get(v_m_1086_, 1);
v_isSharedCheck_1133_ = !lean_is_exclusive(v_m_1086_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1092_ = v_m_1086_;
v_isShared_1093_ = v_isSharedCheck_1133_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_buckets_1090_);
lean_inc(v_size_1089_);
lean_dec(v_m_1086_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1133_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1094_; uint64_t v___x_1095_; uint64_t v___x_1096_; uint64_t v___x_1097_; uint64_t v_fold_1098_; uint64_t v___x_1099_; uint64_t v___x_1100_; uint64_t v___x_1101_; size_t v___x_1102_; size_t v___x_1103_; size_t v___x_1104_; size_t v___x_1105_; size_t v___x_1106_; lean_object* v_bkt_1107_; uint8_t v___x_1108_; 
v___x_1094_ = lean_array_get_size(v_buckets_1090_);
v___x_1095_ = lean_uint64_of_nat(v_a_1087_);
v___x_1096_ = 32ULL;
v___x_1097_ = lean_uint64_shift_right(v___x_1095_, v___x_1096_);
v_fold_1098_ = lean_uint64_xor(v___x_1095_, v___x_1097_);
v___x_1099_ = 16ULL;
v___x_1100_ = lean_uint64_shift_right(v_fold_1098_, v___x_1099_);
v___x_1101_ = lean_uint64_xor(v_fold_1098_, v___x_1100_);
v___x_1102_ = lean_uint64_to_usize(v___x_1101_);
v___x_1103_ = lean_usize_of_nat(v___x_1094_);
v___x_1104_ = ((size_t)1ULL);
v___x_1105_ = lean_usize_sub(v___x_1103_, v___x_1104_);
v___x_1106_ = lean_usize_land(v___x_1102_, v___x_1105_);
v_bkt_1107_ = lean_array_uget_borrowed(v_buckets_1090_, v___x_1106_);
v___x_1108_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(v_a_1087_, v_bkt_1107_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v_size_x27_1110_; lean_object* v___x_1111_; lean_object* v_buckets_x27_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1109_ = lean_unsigned_to_nat(1u);
v_size_x27_1110_ = lean_nat_add(v_size_1089_, v___x_1109_);
lean_dec(v_size_1089_);
lean_inc(v_bkt_1107_);
v___x_1111_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1111_, 0, v_a_1087_);
lean_ctor_set(v___x_1111_, 1, v_b_1088_);
lean_ctor_set(v___x_1111_, 2, v_bkt_1107_);
v_buckets_x27_1112_ = lean_array_uset(v_buckets_1090_, v___x_1106_, v___x_1111_);
v___x_1113_ = lean_unsigned_to_nat(4u);
v___x_1114_ = lean_nat_mul(v_size_x27_1110_, v___x_1113_);
v___x_1115_ = lean_unsigned_to_nat(3u);
v___x_1116_ = lean_nat_div(v___x_1114_, v___x_1115_);
lean_dec(v___x_1114_);
v___x_1117_ = lean_array_get_size(v_buckets_x27_1112_);
v___x_1118_ = lean_nat_dec_le(v___x_1116_, v___x_1117_);
lean_dec(v___x_1116_);
if (v___x_1118_ == 0)
{
lean_object* v_val_1119_; lean_object* v___x_1121_; 
v_val_1119_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__1___redArg(v_buckets_x27_1112_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 1, v_val_1119_);
lean_ctor_set(v___x_1092_, 0, v_size_x27_1110_);
v___x_1121_ = v___x_1092_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v_size_x27_1110_);
lean_ctor_set(v_reuseFailAlloc_1122_, 1, v_val_1119_);
v___x_1121_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
return v___x_1121_;
}
}
else
{
lean_object* v___x_1124_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 1, v_buckets_x27_1112_);
lean_ctor_set(v___x_1092_, 0, v_size_x27_1110_);
v___x_1124_ = v___x_1092_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_size_x27_1110_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_buckets_x27_1112_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
else
{
lean_object* v___x_1126_; lean_object* v_buckets_x27_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1131_; 
lean_inc(v_bkt_1107_);
v___x_1126_ = lean_box(0);
v_buckets_x27_1127_ = lean_array_uset(v_buckets_1090_, v___x_1106_, v___x_1126_);
v___x_1128_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3_spec__5___redArg(v_a_1087_, v_b_1088_, v_bkt_1107_);
v___x_1129_ = lean_array_uset(v_buckets_x27_1127_, v___x_1106_, v___x_1128_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 1, v___x_1129_);
v___x_1131_ = v___x_1092_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_size_1089_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__5(lean_object* v_snd_1134_, lean_object* v_x_1135_, lean_object* v_x_1136_){
_start:
{
if (!lean_is_scalar(v_x_1136_))
{
lean_object* v_key_1137_; lean_object* v_value_1138_; lean_object* v_tail_1139_; lean_object* v___y_1141_; lean_object* v___x_1144_; 
v_key_1137_ = lean_ctor_get(v_x_1136_, 0);
lean_inc(v_key_1137_);
v_value_1138_ = lean_ctor_get(v_x_1136_, 1);
lean_inc(v_value_1138_);
v_tail_1139_ = lean_ctor_get(v_x_1136_, 2);
lean_inc(v_tail_1139_);
lean_dec_ref_known(v_x_1136_, 3);
v___x_1144_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___redArg(v_snd_1134_, v_key_1137_);
if (lean_obj_tag(v___x_1144_) == 1)
{
lean_object* v_val_1145_; uint8_t v___x_1146_; 
v_val_1145_ = lean_ctor_get(v___x_1144_, 0);
lean_inc(v_val_1145_);
lean_dec_ref_known(v___x_1144_, 1);
v___x_1146_ = lean_nat_dec_le(v_value_1138_, v_val_1145_);
if (v___x_1146_ == 0)
{
lean_dec(v_value_1138_);
v___y_1141_ = v_val_1145_;
goto v___jp_1140_;
}
else
{
lean_dec(v_val_1145_);
v___y_1141_ = v_value_1138_;
goto v___jp_1140_;
}
}
else
{
lean_dec(v___x_1144_);
lean_dec(v_value_1138_);
lean_dec(v_key_1137_);
v_x_1136_ = v_tail_1139_;
goto _start;
}
v___jp_1140_:
{
lean_object* v___x_1142_; 
v___x_1142_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3___redArg(v_x_1135_, v_key_1137_, v___y_1141_);
v_x_1135_ = v___x_1142_;
v_x_1136_ = v_tail_1139_;
goto _start;
}
}
else
{
return v_x_1135_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__5___boxed(lean_object* v_snd_1148_, lean_object* v_x_1149_, lean_object* v_x_1150_){
_start:
{
lean_object* v_res_1151_; 
v_res_1151_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__5(v_snd_1148_, v_x_1149_, v_x_1150_);
lean_dec_ref(v_snd_1148_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__6(lean_object* v_snd_1152_, lean_object* v_as_1153_, size_t v_i_1154_, size_t v_stop_1155_, lean_object* v_b_1156_){
_start:
{
uint8_t v___x_1157_; 
v___x_1157_ = lean_usize_dec_eq(v_i_1154_, v_stop_1155_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1158_; lean_object* v___x_1159_; size_t v___x_1160_; size_t v___x_1161_; 
v___x_1158_ = lean_array_uget_borrowed(v_as_1153_, v_i_1154_);
lean_inc(v___x_1158_);
v___x_1159_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__5(v_snd_1152_, v_b_1156_, v___x_1158_);
v___x_1160_ = ((size_t)1ULL);
v___x_1161_ = lean_usize_add(v_i_1154_, v___x_1160_);
v_i_1154_ = v___x_1161_;
v_b_1156_ = v___x_1159_;
goto _start;
}
else
{
return v_b_1156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__6___boxed(lean_object* v_snd_1163_, lean_object* v_as_1164_, lean_object* v_i_1165_, lean_object* v_stop_1166_, lean_object* v_b_1167_){
_start:
{
size_t v_i_boxed_1168_; size_t v_stop_boxed_1169_; lean_object* v_res_1170_; 
v_i_boxed_1168_ = lean_unbox_usize(v_i_1165_);
lean_dec(v_i_1165_);
v_stop_boxed_1169_ = lean_unbox_usize(v_stop_1166_);
lean_dec(v_stop_1166_);
v_res_1170_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__6(v_snd_1163_, v_as_1164_, v_i_boxed_1168_, v_stop_boxed_1169_, v_b_1167_);
lean_dec_ref(v_as_1164_);
lean_dec_ref(v_snd_1163_);
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0_spec__0(lean_object* v_commonCnt_1171_, lean_object* v_a_1172_, lean_object* v_x_1173_){
_start:
{
if (!lean_is_scalar(v_x_1173_))
{
lean_object* v_key_1174_; lean_object* v_value_1175_; lean_object* v_tail_1176_; lean_object* v___x_1178_; uint8_t v_isShared_1179_; uint8_t v_isSharedCheck_1189_; 
v_key_1174_ = lean_ctor_get(v_x_1173_, 0);
v_value_1175_ = lean_ctor_get(v_x_1173_, 1);
v_tail_1176_ = lean_ctor_get(v_x_1173_, 2);
v_isSharedCheck_1189_ = !lean_is_exclusive(v_x_1173_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1178_ = v_x_1173_;
v_isShared_1179_ = v_isSharedCheck_1189_;
goto v_resetjp_1177_;
}
else
{
lean_inc(v_tail_1176_);
lean_inc(v_value_1175_);
lean_inc(v_key_1174_);
lean_dec(v_x_1173_);
v___x_1178_ = lean_box(0);
v_isShared_1179_ = v_isSharedCheck_1189_;
goto v_resetjp_1177_;
}
v_resetjp_1177_:
{
uint8_t v___x_1180_; 
v___x_1180_ = lean_nat_dec_eq(v_key_1174_, v_a_1172_);
if (v___x_1180_ == 0)
{
lean_object* v___x_1181_; lean_object* v___x_1183_; 
v___x_1181_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0_spec__0(v_commonCnt_1171_, v_a_1172_, v_tail_1176_);
if (v_isShared_1179_ == 0)
{
lean_ctor_set(v___x_1178_, 2, v___x_1181_);
v___x_1183_ = v___x_1178_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_key_1174_);
lean_ctor_set(v_reuseFailAlloc_1184_, 1, v_value_1175_);
lean_ctor_set(v_reuseFailAlloc_1184_, 2, v___x_1181_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
return v___x_1183_;
}
}
else
{
lean_object* v___x_1185_; lean_object* v___x_1187_; 
lean_dec(v_key_1174_);
v___x_1185_ = lean_nat_sub(v_value_1175_, v_commonCnt_1171_);
lean_dec(v_value_1175_);
if (v_isShared_1179_ == 0)
{
lean_ctor_set(v___x_1178_, 1, v___x_1185_);
lean_ctor_set(v___x_1178_, 0, v_a_1172_);
v___x_1187_ = v___x_1178_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_a_1172_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v___x_1185_);
lean_ctor_set(v_reuseFailAlloc_1188_, 2, v_tail_1176_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
return v___x_1187_;
}
}
}
}
else
{
lean_dec(v_a_1172_);
return v_x_1173_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0_spec__0___boxed(lean_object* v_commonCnt_1190_, lean_object* v_a_1191_, lean_object* v_x_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0_spec__0(v_commonCnt_1190_, v_a_1191_, v_x_1192_);
lean_dec(v_commonCnt_1190_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0(lean_object* v_commonCnt_1194_, lean_object* v_m_1195_, lean_object* v_a_1196_){
_start:
{
lean_object* v_size_1197_; lean_object* v_buckets_1198_; lean_object* v___x_1199_; uint64_t v___x_1200_; uint64_t v___x_1201_; uint64_t v___x_1202_; uint64_t v_fold_1203_; uint64_t v___x_1204_; uint64_t v___x_1205_; uint64_t v___x_1206_; size_t v___x_1207_; size_t v___x_1208_; size_t v___x_1209_; size_t v___x_1210_; size_t v___x_1211_; lean_object* v_bucket_1212_; uint8_t v___x_1213_; 
v_size_1197_ = lean_ctor_get(v_m_1195_, 0);
v_buckets_1198_ = lean_ctor_get(v_m_1195_, 1);
v___x_1199_ = lean_array_get_size(v_buckets_1198_);
v___x_1200_ = lean_uint64_of_nat(v_a_1196_);
v___x_1201_ = 32ULL;
v___x_1202_ = lean_uint64_shift_right(v___x_1200_, v___x_1201_);
v_fold_1203_ = lean_uint64_xor(v___x_1200_, v___x_1202_);
v___x_1204_ = 16ULL;
v___x_1205_ = lean_uint64_shift_right(v_fold_1203_, v___x_1204_);
v___x_1206_ = lean_uint64_xor(v_fold_1203_, v___x_1205_);
v___x_1207_ = lean_uint64_to_usize(v___x_1206_);
v___x_1208_ = lean_usize_of_nat(v___x_1199_);
v___x_1209_ = ((size_t)1ULL);
v___x_1210_ = lean_usize_sub(v___x_1208_, v___x_1209_);
v___x_1211_ = lean_usize_land(v___x_1207_, v___x_1210_);
v_bucket_1212_ = lean_array_uget_borrowed(v_buckets_1198_, v___x_1211_);
v___x_1213_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_incrVar_spec__0_spec__0___redArg(v_a_1196_, v_bucket_1212_);
if (v___x_1213_ == 0)
{
lean_dec(v_a_1196_);
return v_m_1195_;
}
else
{
lean_object* v___x_1215_; uint8_t v_isShared_1216_; uint8_t v_isSharedCheck_1224_; 
lean_inc(v_bucket_1212_);
lean_inc_ref(v_buckets_1198_);
lean_inc(v_size_1197_);
v_isSharedCheck_1224_ = !lean_is_exclusive(v_m_1195_);
if (v_isSharedCheck_1224_ == 0)
{
lean_object* v_unused_1225_; lean_object* v_unused_1226_; 
v_unused_1225_ = lean_ctor_get(v_m_1195_, 1);
lean_dec(v_unused_1225_);
v_unused_1226_ = lean_ctor_get(v_m_1195_, 0);
lean_dec(v_unused_1226_);
v___x_1215_ = v_m_1195_;
v_isShared_1216_ = v_isSharedCheck_1224_;
goto v_resetjp_1214_;
}
else
{
lean_dec(v_m_1195_);
v___x_1215_ = lean_box(0);
v_isShared_1216_ = v_isSharedCheck_1224_;
goto v_resetjp_1214_;
}
v_resetjp_1214_:
{
lean_object* v___x_1217_; lean_object* v_buckets_1218_; lean_object* v_bucket_1219_; lean_object* v___x_1220_; lean_object* v___x_1222_; 
v___x_1217_ = lean_box(0);
v_buckets_1218_ = lean_array_uset(v_buckets_1198_, v___x_1211_, v___x_1217_);
v_bucket_1219_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0_spec__0(v_commonCnt_1194_, v_a_1196_, v_bucket_1212_);
v___x_1220_ = lean_array_uset(v_buckets_1218_, v___x_1211_, v_bucket_1219_);
if (v_isShared_1216_ == 0)
{
lean_ctor_set(v___x_1215_, 1, v___x_1220_);
v___x_1222_ = v___x_1215_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_size_1197_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v___x_1220_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0___boxed(lean_object* v_commonCnt_1227_, lean_object* v_m_1228_, lean_object* v_a_1229_){
_start:
{
lean_object* v_res_1230_; 
v_res_1230_ = l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0(v_commonCnt_1227_, v_m_1228_, v_a_1229_);
lean_dec(v_commonCnt_1227_);
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__1_spec__2(lean_object* v_x_1231_, lean_object* v_x_1232_){
_start:
{
if (!lean_is_scalar(v_x_1232_))
{
lean_object* v_key_1233_; lean_object* v_value_1234_; lean_object* v_tail_1235_; lean_object* v___x_1236_; 
v_key_1233_ = lean_ctor_get(v_x_1232_, 0);
lean_inc(v_key_1233_);
v_value_1234_ = lean_ctor_get(v_x_1232_, 1);
lean_inc(v_value_1234_);
v_tail_1235_ = lean_ctor_get(v_x_1232_, 2);
lean_inc(v_tail_1235_);
lean_dec_ref_known(v_x_1232_, 3);
v___x_1236_ = l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0(v_value_1234_, v_x_1231_, v_key_1233_);
lean_dec(v_value_1234_);
v_x_1231_ = v___x_1236_;
v_x_1232_ = v_tail_1235_;
goto _start;
}
else
{
return v_x_1231_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__1(lean_object* v_x_1238_, lean_object* v_x_1239_){
_start:
{
if (!lean_is_scalar(v_x_1239_))
{
lean_object* v_key_1240_; lean_object* v_value_1241_; lean_object* v_tail_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; 
v_key_1240_ = lean_ctor_get(v_x_1239_, 0);
lean_inc(v_key_1240_);
v_value_1241_ = lean_ctor_get(v_x_1239_, 1);
lean_inc(v_value_1241_);
v_tail_1242_ = lean_ctor_get(v_x_1239_, 2);
lean_inc(v_tail_1242_);
lean_dec_ref_known(v_x_1239_, 3);
v___x_1243_ = l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__0(v_value_1241_, v_x_1238_, v_key_1240_);
lean_dec(v_value_1241_);
v___x_1244_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__1_spec__2(v___x_1243_, v_tail_1242_);
return v___x_1244_;
}
else
{
return v_x_1238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__2(lean_object* v_as_1245_, size_t v_i_1246_, size_t v_stop_1247_, lean_object* v_b_1248_){
_start:
{
uint8_t v___x_1249_; 
v___x_1249_ = lean_usize_dec_eq(v_i_1246_, v_stop_1247_);
if (v___x_1249_ == 0)
{
lean_object* v___x_1250_; lean_object* v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; 
v___x_1250_ = lean_array_uget_borrowed(v_as_1245_, v_i_1246_);
lean_inc(v___x_1250_);
v___x_1251_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__1(v_b_1248_, v___x_1250_);
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_i_1246_, v___x_1252_);
v_i_1246_ = v___x_1253_;
v_b_1248_ = v___x_1251_;
goto _start;
}
else
{
return v_b_1248_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__2___boxed(lean_object* v_as_1255_, lean_object* v_i_1256_, lean_object* v_stop_1257_, lean_object* v_b_1258_){
_start:
{
size_t v_i_boxed_1259_; size_t v_stop_boxed_1260_; lean_object* v_res_1261_; 
v_i_boxed_1259_ = lean_unbox_usize(v_i_1256_);
lean_dec(v_i_1256_);
v_stop_boxed_1260_ = lean_unbox_usize(v_stop_1257_);
lean_dec(v_stop_1257_);
v_res_1261_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__2(v_as_1255_, v_i_boxed_1259_, v_stop_boxed_1260_, v_b_1258_);
lean_dec_ref(v_as_1255_);
return v_res_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___redArg(lean_object* v_x_1262_, lean_object* v_y_1263_, lean_object* v_a_1264_){
_start:
{
lean_object* v___y_1267_; lean_object* v_fst_1268_; lean_object* v_snd_1269_; lean_object* v_size_1273_; lean_object* v_buckets_1274_; lean_object* v_size_1275_; lean_object* v_buckets_1276_; lean_object* v___y_1278_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v_buckets_1285_; lean_object* v___y_1286_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v_buckets_1297_; lean_object* v_fst_1305_; lean_object* v_buckets_1306_; lean_object* v_snd_1307_; uint8_t v___x_1317_; 
v_size_1273_ = lean_ctor_get(v_y_1263_, 0);
lean_inc(v_size_1273_);
v_buckets_1274_ = lean_ctor_get(v_y_1263_, 1);
v_size_1275_ = lean_ctor_get(v_x_1262_, 0);
lean_inc(v_size_1275_);
v_buckets_1276_ = lean_ctor_get(v_x_1262_, 1);
v___x_1317_ = lean_nat_dec_lt(v_size_1273_, v_size_1275_);
if (v___x_1317_ == 0)
{
lean_inc_ref(v_buckets_1276_);
v_fst_1305_ = v_x_1262_;
v_buckets_1306_ = v_buckets_1276_;
v_snd_1307_ = v_y_1263_;
goto v___jp_1304_;
}
else
{
lean_inc_ref(v_buckets_1274_);
v_fst_1305_ = v_y_1263_;
v_buckets_1306_ = v_buckets_1274_;
v_snd_1307_ = v_x_1262_;
goto v___jp_1304_;
}
v___jp_1266_:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; uint8_t v_tag_1272_; 
v___x_1270_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1270_, 0, v___y_1267_);
lean_ctor_set(v___x_1270_, 1, v_fst_1268_);
lean_ctor_set(v___x_1270_, 2, v_snd_1269_);
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v_a_1264_);
v_tag_1272_ = 0;
struct lean_results_1 _res = {v___x_1271_, v_tag_1272_};
return _res;
}
v___jp_1277_:
{
uint8_t v___x_1281_; 
v___x_1281_ = lean_nat_dec_lt(v_size_1273_, v_size_1275_);
lean_dec(v_size_1275_);
lean_dec(v_size_1273_);
if (v___x_1281_ == 0)
{
v___y_1267_ = v___y_1278_;
v_fst_1268_ = v___y_1279_;
v_snd_1269_ = v___y_1280_;
goto v___jp_1266_;
}
else
{
v___y_1267_ = v___y_1278_;
v_fst_1268_ = v___y_1280_;
v_snd_1269_ = v___y_1279_;
goto v___jp_1266_;
}
}
v___jp_1282_:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1287_ = lean_unsigned_to_nat(0u);
v___x_1288_ = lean_array_get_size(v_buckets_1285_);
v___x_1289_ = lean_nat_dec_lt(v___x_1287_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_dec_ref(v_buckets_1285_);
v___y_1278_ = v___y_1284_;
v___y_1279_ = v___y_1286_;
v___y_1280_ = v___y_1283_;
goto v___jp_1277_;
}
else
{
size_t v___x_1290_; size_t v___x_1291_; lean_object* v___x_1292_; 
v___x_1290_ = ((size_t)0ULL);
v___x_1291_ = lean_usize_of_nat(v___x_1288_);
v___x_1292_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__2(v_buckets_1285_, v___x_1290_, v___x_1291_, v___y_1283_);
lean_dec_ref(v_buckets_1285_);
v___y_1278_ = v___y_1284_;
v___y_1279_ = v___y_1286_;
v___y_1280_ = v___x_1292_;
goto v___jp_1277_;
}
}
v___jp_1293_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; 
v___x_1298_ = lean_unsigned_to_nat(0u);
v___x_1299_ = lean_array_get_size(v_buckets_1297_);
v___x_1300_ = lean_nat_dec_lt(v___x_1298_, v___x_1299_);
if (v___x_1300_ == 0)
{
v___y_1283_ = v___y_1295_;
v___y_1284_ = v___y_1296_;
v_buckets_1285_ = v_buckets_1297_;
v___y_1286_ = v___y_1294_;
goto v___jp_1282_;
}
else
{
size_t v___x_1301_; size_t v___x_1302_; lean_object* v___x_1303_; 
v___x_1301_ = ((size_t)0ULL);
v___x_1302_ = lean_usize_of_nat(v___x_1299_);
v___x_1303_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__2(v_buckets_1297_, v___x_1301_, v___x_1302_, v___y_1294_);
v___y_1283_ = v___y_1295_;
v___y_1284_ = v___y_1296_;
v_buckets_1285_ = v_buckets_1297_;
v___y_1286_ = v___x_1303_;
goto v___jp_1282_;
}
}
v___jp_1304_:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v___x_1312_; 
v___x_1308_ = lean_unsigned_to_nat(0u);
v___x_1309_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__0);
v___x_1310_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients___closed__1);
v___x_1311_ = lean_array_get_size(v_buckets_1306_);
v___x_1312_ = lean_nat_dec_lt(v___x_1308_, v___x_1311_);
if (v___x_1312_ == 0)
{
lean_dec_ref(v_buckets_1306_);
v___y_1294_ = v_fst_1305_;
v___y_1295_ = v_snd_1307_;
v___y_1296_ = v___x_1310_;
v_buckets_1297_ = v___x_1309_;
goto v___jp_1293_;
}
else
{
size_t v___x_1313_; size_t v___x_1314_; lean_object* v___x_1315_; lean_object* v_buckets_1316_; 
v___x_1313_ = ((size_t)0ULL);
v___x_1314_ = lean_usize_of_nat(v___x_1311_);
v___x_1315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__6(v_snd_1307_, v_buckets_1306_, v___x_1313_, v___x_1314_, v___x_1310_);
lean_dec_ref(v_buckets_1306_);
v_buckets_1316_ = lean_ctor_get(v___x_1315_, 1);
lean_inc_ref(v_buckets_1316_);
v___y_1294_ = v_fst_1305_;
v___y_1295_ = v_snd_1307_;
v___y_1296_ = v___x_1315_;
v_buckets_1297_ = v_buckets_1316_;
goto v___jp_1293_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___redArg___boxed(lean_object* v_x_1318_, lean_object* v_y_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_){
_start:
{
lean_object* v_res_1322_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___redArg(v_x_1318_, v_y_1319_, v_a_1320_);
v_res_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1322_, 0, _res.v0);
}
return v_res_1322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute(lean_object* v_x_1323_, lean_object* v_y_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___redArg(v_x_1323_, v_y_1324_, v_a_1325_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___boxed(lean_object* v_x_1335_, lean_object* v_y_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_){
_start:
{
lean_object* v_res_1345_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute(v_x_1335_, v_y_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_);
v_res_1345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1345_, 0, _res.v0);
}
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec(v_a_1341_);
lean_dec_ref(v_a_1340_);
lean_dec(v_a_1339_);
lean_dec_ref(v_a_1338_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3(lean_object* v_00_u03b2_1346_, lean_object* v_m_1347_, lean_object* v_a_1348_, lean_object* v_b_1349_){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3___redArg(v_m_1347_, v_a_1348_, v_b_1349_);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4(lean_object* v_00_u03b2_1351_, lean_object* v_m_1352_, lean_object* v_a_1353_){
_start:
{
lean_object* v___x_1354_; 
v___x_1354_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___redArg(v_m_1352_, v_a_1353_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4___boxed(lean_object* v_00_u03b2_1355_, lean_object* v_m_1356_, lean_object* v_a_1357_){
_start:
{
lean_object* v_res_1358_; 
v_res_1358_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4(v_00_u03b2_1355_, v_m_1356_, v_a_1357_);
lean_dec(v_a_1357_);
lean_dec_ref(v_m_1356_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3_spec__5(lean_object* v_00_u03b2_1359_, lean_object* v_a_1360_, lean_object* v_b_1361_, lean_object* v_x_1362_){
_start:
{
lean_object* v___x_1363_; 
v___x_1363_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__3_spec__5___redArg(v_a_1360_, v_b_1361_, v_x_1362_);
return v___x_1363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7(lean_object* v_00_u03b2_1364_, lean_object* v_a_1365_, lean_object* v_x_1366_){
_start:
{
lean_object* v___x_1367_; 
v___x_1367_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___redArg(v_a_1365_, v_x_1366_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7___boxed(lean_object* v_00_u03b2_1368_, lean_object* v_a_1369_, lean_object* v_x_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute_spec__4_spec__7(v_00_u03b2_1368_, v_a_1369_, v_x_1370_);
lean_dec(v_x_1370_);
lean_dec(v_a_1369_);
return v_res_1371_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0(lean_object* v_x1_1372_, lean_object* v_x2_1373_){
_start:
{
lean_object* v_fst_1374_; lean_object* v_fst_1375_; uint8_t v___x_1376_; 
v_fst_1374_ = lean_ctor_get(v_x1_1372_, 0);
v_fst_1375_ = lean_ctor_get(v_x2_1373_, 0);
v___x_1376_ = lean_nat_dec_lt(v_fst_1374_, v_fst_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0___boxed(lean_object* v_x1_1377_, lean_object* v_x2_1378_){
_start:
{
uint8_t v_res_1379_; lean_object* v_r_1380_; 
v_res_1379_ = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0(v_x1_1377_, v_x2_1378_);
lean_dec_ref(v_x2_1378_);
lean_dec_ref(v_x1_1377_);
v_r_1380_ = lean_box(v_res_1379_);
return v_r_1380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__3(lean_object* v_x_1381_, lean_object* v_x_1382_){
_start:
{
if (!lean_is_scalar(v_x_1382_))
{
lean_object* v_key_1383_; lean_object* v_value_1384_; lean_object* v_tail_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v_key_1383_ = lean_ctor_get(v_x_1382_, 0);
v_value_1384_ = lean_ctor_get(v_x_1382_, 1);
v_tail_1385_ = lean_ctor_get(v_x_1382_, 2);
lean_inc(v_value_1384_);
lean_inc(v_key_1383_);
v___x_1386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1386_, 0, v_key_1383_);
lean_ctor_set(v___x_1386_, 1, v_value_1384_);
v___x_1387_ = lean_array_push(v_x_1381_, v___x_1386_);
v_x_1381_ = v___x_1387_;
v_x_1382_ = v_tail_1385_;
goto _start;
}
else
{
return v_x_1381_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__3___boxed(lean_object* v_x_1389_, lean_object* v_x_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__3(v_x_1389_, v_x_1390_);
lean_dec(v_x_1390_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__4(lean_object* v_as_1392_, size_t v_i_1393_, size_t v_stop_1394_, lean_object* v_b_1395_){
_start:
{
uint8_t v___x_1396_; 
v___x_1396_ = lean_usize_dec_eq(v_i_1393_, v_stop_1394_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; lean_object* v___x_1398_; size_t v___x_1399_; size_t v___x_1400_; 
v___x_1397_ = lean_array_uget_borrowed(v_as_1392_, v_i_1393_);
v___x_1398_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__3(v_b_1395_, v___x_1397_);
v___x_1399_ = ((size_t)1ULL);
v___x_1400_ = lean_usize_add(v_i_1393_, v___x_1399_);
v_i_1393_ = v___x_1400_;
v_b_1395_ = v___x_1398_;
goto _start;
}
else
{
return v_b_1395_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__4___boxed(lean_object* v_as_1402_, lean_object* v_i_1403_, lean_object* v_stop_1404_, lean_object* v_b_1405_){
_start:
{
size_t v_i_boxed_1406_; size_t v_stop_boxed_1407_; lean_object* v_res_1408_; 
v_i_boxed_1406_ = lean_unbox_usize(v_i_1403_);
lean_dec(v_i_1403_);
v_stop_boxed_1407_ = lean_unbox_usize(v_stop_1404_);
lean_dec(v_stop_1404_);
v_res_1408_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__4(v_as_1402_, v_i_boxed_1406_, v_stop_boxed_1407_, v_b_1405_);
lean_dec_ref(v_as_1402_);
return v_res_1408_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___redArg(lean_object* v_upperBound_1409_, lean_object* v___x_1410_, lean_object* v_op_1411_, lean_object* v_a_1412_, lean_object* v_b_1413_, lean_object* v___y_1414_){
_start:
{
lean_object* v___y_1417_; uint8_t v___x_1422_; 
v___x_1422_ = lean_nat_dec_lt(v_a_1412_, v_upperBound_1409_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; uint8_t v_tag_1424_; 
lean_dec(v_a_1412_);
lean_dec_ref(v_op_1411_);
lean_dec_ref(v___x_1410_);
v___x_1423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1423_, 0, v_b_1413_);
lean_ctor_set(v___x_1423_, 1, v___y_1414_);
v_tag_1424_ = 0;
struct lean_results_1 _res = {v___x_1423_, v_tag_1424_};
return _res;
}
else
{
if (!lean_is_scalar(v_b_1413_))
{
lean_object* v_val_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1435_; 
v_val_1426_ = lean_ctor_get(v_b_1413_, 0);
v_isSharedCheck_1435_ = !lean_is_exclusive(v_b_1413_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1428_ = v_b_1413_;
v_isShared_1429_ = v_isSharedCheck_1435_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_val_1426_);
lean_dec(v_b_1413_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1435_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1433_; 
lean_inc_ref(v_op_1411_);
v___x_1430_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_op_1411_);
lean_inc_ref(v___x_1410_);
v___x_1431_ = l_Lean_mkAppB(v___x_1430_, v_val_1426_, v___x_1410_);
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 0, v___x_1431_);
v___x_1433_ = v___x_1428_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1431_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
v___y_1417_ = v___x_1433_;
goto v___jp_1416_;
}
}
}
else
{
lean_object* v___x_1425_; 
lean_inc_ref(v___x_1410_);
v___x_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1410_);
v___y_1417_ = v___x_1425_;
goto v___jp_1416_;
}
}
v___jp_1416_:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = lean_unsigned_to_nat(1u);
v___x_1419_ = lean_nat_add(v_a_1412_, v___x_1418_);
lean_dec(v_a_1412_);
v_a_1412_ = v___x_1419_;
v_b_1413_ = v___y_1417_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___redArg___boxed(lean_object* v_upperBound_1436_, lean_object* v___x_1437_, lean_object* v_op_1438_, lean_object* v_a_1439_, lean_object* v_b_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
lean_object* v_res_1443_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___redArg(v_upperBound_1436_, v___x_1437_, v_op_1438_, v_a_1439_, v_b_1440_, v___y_1441_);
v_res_1443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1443_, 0, _res.v0);
}
lean_dec(v_upperBound_1436_);
return v_res_1443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__1(lean_object* v_op_1444_, lean_object* v_as_1445_, size_t v_sz_1446_, size_t v_i_1447_, lean_object* v_b_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_){
_start:
{
uint8_t v___x_1457_; 
v___x_1457_ = lean_usize_dec_lt(v_i_1447_, v_sz_1446_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; uint8_t v_tag_1459_; 
lean_dec_ref(v_op_1444_);
v___x_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1458_, 0, v_b_1448_);
lean_ctor_set(v___x_1458_, 1, v___y_1449_);
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1459_};
return _res;
}
else
{
lean_object* v_a_1460_; lean_object* v_fst_1461_; lean_object* v_snd_1462_; lean_object* v_varToExpr_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___y_1467_; uint8_t v___y_1468_; 
v_a_1460_ = lean_array_uget_borrowed(v_as_1445_, v_i_1447_);
v_fst_1461_ = lean_ctor_get(v_a_1460_, 0);
v_snd_1462_ = lean_ctor_get(v_a_1460_, 1);
v_varToExpr_1463_ = lean_ctor_get(v___y_1449_, 2);
v___x_1464_ = l_Lean_instInhabitedExpr;
v___x_1465_ = lean_unsigned_to_nat(0u);
v___x_1466_ = lean_array_get(v___x_1464_, v_varToExpr_1463_, v_fst_1461_);
lean_inc_ref(v_op_1444_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___redArg(v_snd_1462_, v___x_1466_, v_op_1444_, v___x_1465_, v_b_1448_, v___y_1449_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
lean_object* v_fst_1469_; lean_object* v_snd_1470_; size_t v___x_1471_; size_t v___x_1472_; 
v_fst_1469_ = lean_ctor_get(v___y_1467_, 0);
lean_inc(v_fst_1469_);
v_snd_1470_ = lean_ctor_get(v___y_1467_, 1);
lean_inc(v_snd_1470_);
lean_dec(v___y_1467_);
v___x_1471_ = ((size_t)1ULL);
v___x_1472_ = lean_usize_add(v_i_1447_, v___x_1471_);
v_i_1447_ = v___x_1472_;
v_b_1448_ = v_fst_1469_;
v___y_1449_ = v_snd_1470_;
goto _start;
}
else
{
lean_dec_ref(v_op_1444_);
struct lean_results_1 _res = {v___y_1467_, v___y_1468_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__1___boxed(lean_object* v_op_1475_, lean_object* v_as_1476_, lean_object* v_sz_1477_, lean_object* v_i_1478_, lean_object* v_b_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
size_t v_sz_boxed_1488_; size_t v_i_boxed_1489_; lean_object* v_res_1490_; 
v_sz_boxed_1488_ = lean_unbox_usize(v_sz_1477_);
lean_dec(v_sz_1477_);
v_i_boxed_1489_ = lean_unbox_usize(v_i_1478_);
lean_dec(v_i_1478_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__1(v_op_1475_, v_as_1476_, v_sz_boxed_1488_, v_i_boxed_1489_, v_b_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
v_res_1490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1490_, 0, _res.v0);
}
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec_ref(v_as_1476_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg(lean_object* v_as_1491_, size_t v_lo_1492_, size_t v_hi_1493_, size_t v_i_1494_, size_t v_k_1495_){
_start:
{
uint8_t v___x_1496_; 
v___x_1496_ = lean_usize_dec_lt(v_k_1495_, v_hi_1493_);
if (v___x_1496_ == 0)
{
uint8_t v___x_1497_; 
v___x_1497_ = lean_usize_dec_eq(v_lo_1492_, v_hi_1493_);
if (v___x_1497_ == 0)
{
lean_object* v_as_1498_; uint8_t v___x_1499_; 
v_as_1498_ = lean_array_uswap(v_as_1491_, v_i_1494_, v_hi_1493_);
v___x_1499_ = lean_usize_dec_le(v_hi_1493_, v_i_1494_);
if (v___x_1499_ == 0)
{
lean_object* v___x_1500_; size_t v___x_1501_; size_t v___x_1502_; 
v___x_1500_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg(v_as_1498_, v_lo_1492_, v_i_1494_, v_lo_1492_, v_lo_1492_);
v___x_1501_ = ((size_t)1ULL);
v___x_1502_ = lean_usize_add(v_i_1494_, v___x_1501_);
v_as_1491_ = v___x_1500_;
v_lo_1492_ = v___x_1502_;
v_i_1494_ = v___x_1502_;
v_k_1495_ = v___x_1502_;
goto _start;
}
else
{
return v_as_1498_;
}
}
else
{
return v_as_1491_;
}
}
else
{
lean_object* v___y_1505_; uint8_t v___x_1517_; 
v___x_1517_ = lean_usize_dec_eq(v_k_1495_, v_lo_1492_);
if (v___x_1517_ == 0)
{
v___y_1505_ = v_as_1491_;
goto v___jp_1504_;
}
else
{
size_t v___x_1518_; size_t v___x_1519_; size_t v___x_1520_; size_t v_mid_1521_; lean_object* v___y_1523_; lean_object* v___y_1529_; lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1518_ = lean_usize_sub(v_hi_1493_, v_lo_1492_);
v___x_1519_ = ((size_t)1ULL);
v___x_1520_ = lean_usize_shift_right(v___x_1518_, v___x_1519_);
v_mid_1521_ = lean_usize_add(v_lo_1492_, v___x_1520_);
v___x_1534_ = lean_array_uget_borrowed(v_as_1491_, v_mid_1521_);
v___x_1535_ = lean_array_uget_borrowed(v_as_1491_, v_lo_1492_);
v___x_1536_ = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0(v___x_1534_, v___x_1535_);
if (v___x_1536_ == 0)
{
v___y_1529_ = v_as_1491_;
goto v___jp_1528_;
}
else
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_array_uswap(v_as_1491_, v_lo_1492_, v_mid_1521_);
v___y_1529_ = v___x_1537_;
goto v___jp_1528_;
}
v___jp_1522_:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; uint8_t v___x_1526_; 
v___x_1524_ = lean_array_uget_borrowed(v___y_1523_, v_mid_1521_);
v___x_1525_ = lean_array_uget_borrowed(v___y_1523_, v_hi_1493_);
v___x_1526_ = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0(v___x_1524_, v___x_1525_);
if (v___x_1526_ == 0)
{
v___y_1505_ = v___y_1523_;
goto v___jp_1504_;
}
else
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_array_uswap(v___y_1523_, v_mid_1521_, v_hi_1493_);
v___y_1505_ = v___x_1527_;
goto v___jp_1504_;
}
}
v___jp_1528_:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1530_ = lean_array_uget_borrowed(v___y_1529_, v_hi_1493_);
v___x_1531_ = lean_array_uget_borrowed(v___y_1529_, v_lo_1492_);
v___x_1532_ = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0(v___x_1530_, v___x_1531_);
if (v___x_1532_ == 0)
{
v___y_1523_ = v___y_1529_;
goto v___jp_1522_;
}
else
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_array_uswap(v___y_1529_, v_lo_1492_, v_hi_1493_);
v___y_1523_ = v___x_1533_;
goto v___jp_1522_;
}
}
}
v___jp_1504_:
{
lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1506_ = lean_array_uget_borrowed(v___y_1505_, v_k_1495_);
v___x_1507_ = lean_array_uget_borrowed(v___y_1505_, v_hi_1493_);
v___x_1508_ = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___lam__0(v___x_1506_, v___x_1507_);
if (v___x_1508_ == 0)
{
size_t v___x_1509_; size_t v___x_1510_; 
v___x_1509_ = ((size_t)1ULL);
v___x_1510_ = lean_usize_add(v_k_1495_, v___x_1509_);
v_as_1491_ = v___y_1505_;
v_k_1495_ = v___x_1510_;
goto _start;
}
else
{
lean_object* v___x_1512_; size_t v___x_1513_; size_t v___x_1514_; size_t v___x_1515_; 
v___x_1512_ = lean_array_uswap(v___y_1505_, v_i_1494_, v_k_1495_);
v___x_1513_ = ((size_t)1ULL);
v___x_1514_ = lean_usize_add(v_i_1494_, v___x_1513_);
v___x_1515_ = lean_usize_add(v_k_1495_, v___x_1513_);
v_as_1491_ = v___x_1512_;
v_i_1494_ = v___x_1514_;
v_k_1495_ = v___x_1515_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg___boxed(lean_object* v_as_1538_, lean_object* v_lo_1539_, lean_object* v_hi_1540_, lean_object* v_i_1541_, lean_object* v_k_1542_){
_start:
{
size_t v_lo_boxed_1543_; size_t v_hi_boxed_1544_; size_t v_i_boxed_1545_; size_t v_k_boxed_1546_; lean_object* v_res_1547_; 
v_lo_boxed_1543_ = lean_unbox_usize(v_lo_1539_);
lean_dec(v_lo_1539_);
v_hi_boxed_1544_ = lean_unbox_usize(v_hi_1540_);
lean_dec(v_hi_1540_);
v_i_boxed_1545_ = lean_unbox_usize(v_i_1541_);
lean_dec(v_i_1541_);
v_k_boxed_1546_ = lean_unbox_usize(v_k_1542_);
lean_dec(v_k_1542_);
v_res_1547_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg(v_as_1538_, v_lo_boxed_1543_, v_hi_boxed_1544_, v_i_boxed_1545_, v_k_boxed_1546_);
return v_res_1547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr(lean_object* v_coeff_1549_, lean_object* v_op_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_){
_start:
{
lean_object* v___y_1560_; lean_object* v_size_1566_; lean_object* v_buckets_1567_; lean_object* v___f_1568_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1588_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; uint8_t v___x_1598_; 
v_size_1566_ = lean_ctor_get(v_coeff_1549_, 0);
v_buckets_1567_ = lean_ctor_get(v_coeff_1549_, 1);
v___f_1568_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___closed__0));
v___x_1595_ = lean_mk_empty_array_with_capacity(v_size_1566_);
v___x_1596_ = lean_unsigned_to_nat(0u);
v___x_1597_ = lean_array_get_size(v_buckets_1567_);
v___x_1598_ = lean_nat_dec_lt(v___x_1596_, v___x_1597_);
if (v___x_1598_ == 0)
{
v___y_1588_ = v___x_1595_;
goto v___jp_1587_;
}
else
{
size_t v___x_1599_; size_t v___x_1600_; lean_object* v___x_1601_; 
v___x_1599_ = ((size_t)0ULL);
v___x_1600_ = lean_usize_of_nat(v___x_1597_);
v___x_1601_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__4(v_buckets_1567_, v___x_1599_, v___x_1600_, v___x_1595_);
v___y_1588_ = v___x_1601_;
goto v___jp_1587_;
}
v___jp_1559_:
{
lean_object* v_acc_1561_; size_t v_sz_1562_; size_t v___x_1563_; lean_object* v___y_1564_; uint8_t v___y_1565_; 
v_acc_1561_ = lean_box(0);
v_sz_1562_ = lean_array_size(v___y_1560_);
v___x_1563_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__1(v_op_1550_, v___y_1560_, v_sz_1562_, v___x_1563_, v_acc_1561_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_);
v___y_1564_ = _res.v0;
v___y_1565_ = _res.v1;
}
lean_dec_ref(v___y_1560_);
struct lean_results_1 _res = {v___y_1564_, v___y_1565_};
return _res;
}
v___jp_1569_:
{
size_t v___x_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v___x_1574_ = lean_usize_of_nat(v___y_1571_);
v___x_1575_ = lean_usize_to_nat(v___x_1574_);
v___x_1576_ = lean_nat_dec_eq(v___x_1575_, v___y_1571_);
lean_dec(v___x_1575_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; 
v___x_1577_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1568_, v___y_1571_, v___y_1572_, v___y_1570_, v___y_1573_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1573_);
lean_dec(v___y_1571_);
v___y_1560_ = v___x_1577_;
goto v___jp_1559_;
}
else
{
size_t v_lo_1578_; size_t v_hi_1579_; lean_object* v___x_1580_; 
lean_dec(v___y_1571_);
v_lo_1578_ = lean_usize_of_nat(v___y_1570_);
lean_dec(v___y_1570_);
v_hi_1579_ = lean_usize_of_nat(v___y_1573_);
lean_dec(v___y_1573_);
v___x_1580_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg(v___y_1572_, v_lo_1578_, v_hi_1579_, v_lo_1578_, v_lo_1578_);
v___y_1560_ = v___x_1580_;
goto v___jp_1559_;
}
}
v___jp_1581_:
{
uint8_t v___x_1586_; 
v___x_1586_ = lean_nat_dec_le(v___y_1585_, v___y_1582_);
if (v___x_1586_ == 0)
{
lean_dec(v___y_1582_);
lean_inc(v___y_1585_);
v___y_1570_ = v___y_1585_;
v___y_1571_ = v___y_1583_;
v___y_1572_ = v___y_1584_;
v___y_1573_ = v___y_1585_;
goto v___jp_1569_;
}
else
{
v___y_1570_ = v___y_1585_;
v___y_1571_ = v___y_1583_;
v___y_1572_ = v___y_1584_;
v___y_1573_ = v___y_1582_;
goto v___jp_1569_;
}
}
v___jp_1587_:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; uint8_t v___x_1591_; 
v___x_1589_ = lean_array_get_size(v___y_1588_);
v___x_1590_ = lean_unsigned_to_nat(0u);
v___x_1591_ = lean_nat_dec_eq(v___x_1589_, v___x_1590_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v___x_1592_ = lean_unsigned_to_nat(1u);
v___x_1593_ = lean_nat_sub(v___x_1589_, v___x_1592_);
v___x_1594_ = lean_nat_dec_le(v___x_1590_, v___x_1593_);
if (v___x_1594_ == 0)
{
lean_inc(v___x_1593_);
v___y_1582_ = v___x_1593_;
v___y_1583_ = v___x_1589_;
v___y_1584_ = v___y_1588_;
v___y_1585_ = v___x_1593_;
goto v___jp_1581_;
}
else
{
v___y_1582_ = v___x_1593_;
v___y_1583_ = v___x_1589_;
v___y_1584_ = v___y_1588_;
v___y_1585_ = v___x_1590_;
goto v___jp_1581_;
}
}
else
{
v___y_1560_ = v___y_1588_;
goto v___jp_1559_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr___boxed(lean_object* v_coeff_1602_, lean_object* v_op_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_){
_start:
{
lean_object* v_res_1612_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr(v_coeff_1602_, v_op_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_);
v_res_1612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1612_, 0, _res.v0);
}
lean_dec(v_a_1610_);
lean_dec_ref(v_a_1609_);
lean_dec(v_a_1608_);
lean_dec_ref(v_a_1607_);
lean_dec(v_a_1606_);
lean_dec_ref(v_a_1605_);
lean_dec_ref(v_coeff_1602_);
return v_res_1612_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0(lean_object* v_upperBound_1613_, lean_object* v___x_1614_, lean_object* v_op_1615_, lean_object* v_inst_1616_, lean_object* v_R_1617_, lean_object* v_a_1618_, lean_object* v_b_1619_, lean_object* v_c_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___redArg(v_upperBound_1613_, v___x_1614_, v_op_1615_, v_a_1618_, v_b_1619_, v___y_1621_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0___boxed(lean_object* v_upperBound_1631_, lean_object* v___x_1632_, lean_object* v_op_1633_, lean_object* v_inst_1634_, lean_object* v_R_1635_, lean_object* v_a_1636_, lean_object* v_b_1637_, lean_object* v_c_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
lean_object* v_res_1647_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__0(v_upperBound_1631_, v___x_1632_, v_op_1633_, v_inst_1634_, v_R_1635_, v_a_1636_, v_b_1637_, v_c_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
v_res_1647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1647_, 0, _res.v0);
}
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v_upperBound_1631_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2(lean_object* v_n_1648_, lean_object* v_as_1649_, size_t v_lo_1650_, size_t v_hi_1651_, size_t v_i_1652_, size_t v_k_1653_, lean_object* v_hli_1654_, lean_object* v_hik_1655_, lean_object* v_hkh_1656_, lean_object* v_hhn_1657_){
_start:
{
lean_object* v___x_1658_; 
v___x_1658_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___redArg(v_as_1649_, v_lo_1650_, v_hi_1651_, v_i_1652_, v_k_1653_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2___boxed(lean_object* v_n_1659_, lean_object* v_as_1660_, lean_object* v_lo_1661_, lean_object* v_hi_1662_, lean_object* v_i_1663_, lean_object* v_k_1664_, lean_object* v_hli_1665_, lean_object* v_hik_1666_, lean_object* v_hkh_1667_, lean_object* v_hhn_1668_){
_start:
{
size_t v_lo_boxed_1669_; size_t v_hi_boxed_1670_; size_t v_i_boxed_1671_; size_t v_k_boxed_1672_; lean_object* v_res_1673_; 
v_lo_boxed_1669_ = lean_unbox_usize(v_lo_1661_);
lean_dec(v_lo_1661_);
v_hi_boxed_1670_ = lean_unbox_usize(v_hi_1662_);
lean_dec(v_hi_1662_);
v_i_boxed_1671_ = lean_unbox_usize(v_i_1663_);
lean_dec(v_i_1663_);
v_k_boxed_1672_ = lean_unbox_usize(v_k_1664_);
lean_dec(v_k_1664_);
v_res_1673_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr_spec__2(v_n_1659_, v_as_1660_, v_lo_boxed_1669_, v_hi_boxed_1670_, v_i_boxed_1671_, v_k_boxed_1672_, v_hli_1665_, v_hik_1666_, v_hkh_1667_, v_hhn_1668_);
lean_dec(v_n_1659_);
return v_res_1673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___redArg(lean_object* v_e_1674_, lean_object* v___y_1675_){
_start:
{
uint8_t v___x_1677_; 
v___x_1677_ = l_Lean_Expr_hasMVar(v_e_1674_);
if (v___x_1677_ == 0)
{
uint8_t v_tag_1678_; 
v_tag_1678_ = 0;
struct lean_results_1 _res = {v_e_1674_, v_tag_1678_};
return _res;
}
else
{
lean_object* v___x_1679_; lean_object* v_mctx_1680_; lean_object* v___x_1681_; lean_object* v_fst_1682_; lean_object* v_snd_1683_; lean_object* v___x_1684_; lean_object* v_cache_1685_; lean_object* v_zetaDeltaFVarIds_1686_; lean_object* v_postponed_1687_; lean_object* v_diag_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1697_; 
v___x_1679_ = lean_st_ref_get(v___y_1675_);
v_mctx_1680_ = lean_ctor_get(v___x_1679_, 0);
lean_inc_ref(v_mctx_1680_);
lean_dec(v___x_1679_);
v___x_1681_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1674_, v_mctx_1680_);
v_fst_1682_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_fst_1682_);
v_snd_1683_ = lean_ctor_get(v___x_1681_, 1);
lean_inc(v_snd_1683_);
lean_dec_ref(v___x_1681_);
v___x_1684_ = lean_st_ref_take(v___y_1675_);
v_cache_1685_ = lean_ctor_get(v___x_1684_, 1);
v_zetaDeltaFVarIds_1686_ = lean_ctor_get(v___x_1684_, 2);
v_postponed_1687_ = lean_ctor_get(v___x_1684_, 3);
v_diag_1688_ = lean_ctor_get(v___x_1684_, 4);
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1684_);
if (v_isSharedCheck_1697_ == 0)
{
lean_object* v_unused_1698_; 
v_unused_1698_ = lean_ctor_get(v___x_1684_, 0);
lean_dec(v_unused_1698_);
v___x_1690_ = v___x_1684_;
v_isShared_1691_ = v_isSharedCheck_1697_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_diag_1688_);
lean_inc(v_postponed_1687_);
lean_inc(v_zetaDeltaFVarIds_1686_);
lean_inc(v_cache_1685_);
lean_dec(v___x_1684_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1697_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1693_; 
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 0, v_snd_1683_);
v___x_1693_ = v___x_1690_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_snd_1683_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_cache_1685_);
lean_ctor_set(v_reuseFailAlloc_1696_, 2, v_zetaDeltaFVarIds_1686_);
lean_ctor_set(v_reuseFailAlloc_1696_, 3, v_postponed_1687_);
lean_ctor_set(v_reuseFailAlloc_1696_, 4, v_diag_1688_);
v___x_1693_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
lean_object* v___x_1694_; uint8_t v_tag_1695_; 
v___x_1694_ = lean_st_ref_put(v___y_1675_, v___x_1693_);
v_tag_1695_ = 0;
struct lean_results_1 _res = {v_fst_1682_, v_tag_1695_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___redArg___boxed(lean_object* v_e_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
lean_object* v_res_1702_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___redArg(v_e_1699_, v___y_1700_);
v_res_1702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1702_, 0, _res.v0);
}
lean_dec(v___y_1700_);
return v_res_1702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0(lean_object* v_e_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___redArg(v_e_1703_, v___y_1705_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___boxed(lean_object* v_e_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
lean_object* v_res_1717_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0(v_e_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_);
v_res_1717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1717_, 0, _res.v0);
}
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
return v_res_1717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC(lean_object* v_x_1718_, lean_object* v_y_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_){
_start:
{
lean_object* v___y_1725_; uint8_t v___y_1726_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_x_1718_, v_y_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
if (v___y_1726_ == 0)
{
lean_object* v___x_1727_; uint8_t v___x_1728_; lean_object* v___x_1729_; lean_object* v___y_1730_; uint8_t v___y_1731_; 
v___x_1727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1727_, 0, v___y_1725_);
v___x_1728_ = 0;
v___x_1729_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1727_, v___x_1728_, v___x_1729_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v___x_1732_; lean_object* v___y_1733_; uint8_t v___y_1734_; 
v___x_1732_ = l_Lean_Expr_mvarId_x21(v___y_1730_);
{
struct lean_results_1 _res = l_Lean_Meta_AC_rewriteUnnormalizedRefl(v___x_1732_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_);
v___y_1733_ = _res.v0;
v___y_1734_ = _res.v1;
}
if (v___y_1734_ == 0)
{
lean_dec(v___y_1733_);
return l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC_spec__0___redArg(v___y_1730_, v_a_1721_);
}
else
{
uint8_t v_tag_1737_; 
lean_dec(v___y_1730_);
v_tag_1737_ = 1;
struct lean_results_1 _res = {v___y_1733_, v_tag_1737_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1730_, v___y_1731_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1725_, v___y_1726_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC___boxed(lean_object* v_x_1738_, lean_object* v_y_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v_res_1745_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC(v_x_1738_, v_y_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_);
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
lean_dec(v_a_1743_);
lean_dec_ref(v_a_1742_);
lean_dec(v_a_1741_);
lean_dec_ref(v_a_1740_);
return v_res_1745_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1746_ = lean_unsigned_to_nat(32u);
v___x_1747_ = lean_mk_empty_array_with_capacity(v___x_1746_);
v___x_1748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1747_);
return v___x_1748_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1749_ = ((size_t)5ULL);
v___x_1750_ = lean_unsigned_to_nat(0u);
v___x_1751_ = lean_unsigned_to_nat(32u);
v___x_1752_ = lean_mk_empty_array_with_capacity(v___x_1751_);
v___x_1753_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__0);
v___x_1754_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1754_, 0, v___x_1753_);
lean_ctor_set(v___x_1754_, 1, v___x_1752_);
lean_ctor_set(v___x_1754_, 2, v___x_1750_);
lean_ctor_set(v___x_1754_, 3, v___x_1750_);
lean_ctor_set_usize(v___x_1754_, 4, v___x_1749_);
return v___x_1754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg(lean_object* v___y_1755_){
_start:
{
lean_object* v___x_1757_; lean_object* v_traceState_1758_; lean_object* v_traces_1759_; lean_object* v___x_1760_; lean_object* v_traceState_1761_; lean_object* v_env_1762_; lean_object* v_nextMacroScope_1763_; lean_object* v_ngen_1764_; lean_object* v_auxDeclNGen_1765_; lean_object* v_cache_1766_; lean_object* v_recordedDeps_1767_; lean_object* v_messages_1768_; lean_object* v_infoState_1769_; lean_object* v_snapshotTasks_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1789_; 
v___x_1757_ = lean_st_ref_get(v___y_1755_);
v_traceState_1758_ = lean_ctor_get(v___x_1757_, 4);
lean_inc_ref(v_traceState_1758_);
lean_dec(v___x_1757_);
v_traces_1759_ = lean_ctor_get(v_traceState_1758_, 0);
lean_inc_ref(v_traces_1759_);
lean_dec_ref(v_traceState_1758_);
v___x_1760_ = lean_st_ref_take(v___y_1755_);
v_traceState_1761_ = lean_ctor_get(v___x_1760_, 4);
v_env_1762_ = lean_ctor_get(v___x_1760_, 0);
v_nextMacroScope_1763_ = lean_ctor_get(v___x_1760_, 1);
v_ngen_1764_ = lean_ctor_get(v___x_1760_, 2);
v_auxDeclNGen_1765_ = lean_ctor_get(v___x_1760_, 3);
v_cache_1766_ = lean_ctor_get(v___x_1760_, 5);
v_recordedDeps_1767_ = lean_ctor_get(v___x_1760_, 6);
v_messages_1768_ = lean_ctor_get(v___x_1760_, 7);
v_infoState_1769_ = lean_ctor_get(v___x_1760_, 8);
v_snapshotTasks_1770_ = lean_ctor_get(v___x_1760_, 9);
v_isSharedCheck_1789_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1772_ = v___x_1760_;
v_isShared_1773_ = v_isSharedCheck_1789_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_snapshotTasks_1770_);
lean_inc(v_infoState_1769_);
lean_inc(v_messages_1768_);
lean_inc(v_recordedDeps_1767_);
lean_inc(v_cache_1766_);
lean_inc(v_traceState_1761_);
lean_inc(v_auxDeclNGen_1765_);
lean_inc(v_ngen_1764_);
lean_inc(v_nextMacroScope_1763_);
lean_inc(v_env_1762_);
lean_dec(v___x_1760_);
v___x_1772_ = lean_box(0);
v_isShared_1773_ = v_isSharedCheck_1789_;
goto v_resetjp_1771_;
}
v_resetjp_1771_:
{
uint64_t v_tid_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1787_; 
v_tid_1774_ = lean_ctor_get_uint64(v_traceState_1761_, sizeof(void*)*1);
v_isSharedCheck_1787_ = !lean_is_exclusive(v_traceState_1761_);
if (v_isSharedCheck_1787_ == 0)
{
lean_object* v_unused_1788_; 
v_unused_1788_ = lean_ctor_get(v_traceState_1761_, 0);
lean_dec(v_unused_1788_);
v___x_1776_ = v_traceState_1761_;
v_isShared_1777_ = v_isSharedCheck_1787_;
goto v_resetjp_1775_;
}
else
{
lean_dec(v_traceState_1761_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1787_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1778_; lean_object* v___x_1780_; 
v___x_1778_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___closed__1);
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 0, v___x_1778_);
v___x_1780_ = v___x_1776_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1778_);
lean_ctor_set_uint64(v_reuseFailAlloc_1786_, sizeof(void*)*1, v_tid_1774_);
v___x_1780_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
lean_object* v___x_1782_; 
if (v_isShared_1773_ == 0)
{
lean_ctor_set(v___x_1772_, 4, v___x_1780_);
v___x_1782_ = v___x_1772_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_env_1762_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_nextMacroScope_1763_);
lean_ctor_set(v_reuseFailAlloc_1785_, 2, v_ngen_1764_);
lean_ctor_set(v_reuseFailAlloc_1785_, 3, v_auxDeclNGen_1765_);
lean_ctor_set(v_reuseFailAlloc_1785_, 4, v___x_1780_);
lean_ctor_set(v_reuseFailAlloc_1785_, 5, v_cache_1766_);
lean_ctor_set(v_reuseFailAlloc_1785_, 6, v_recordedDeps_1767_);
lean_ctor_set(v_reuseFailAlloc_1785_, 7, v_messages_1768_);
lean_ctor_set(v_reuseFailAlloc_1785_, 8, v_infoState_1769_);
lean_ctor_set(v_reuseFailAlloc_1785_, 9, v_snapshotTasks_1770_);
v___x_1782_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
lean_object* v___x_1783_; uint8_t v_tag_1784_; 
v___x_1783_ = lean_st_ref_put(v___y_1755_, v___x_1782_);
v_tag_1784_ = 0;
struct lean_results_1 _res = {v_traces_1759_, v_tag_1784_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg___boxed(lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
lean_object* v_res_1792_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg(v___y_1790_);
v_res_1792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1792_, 0, _res.v0);
}
lean_dec(v___y_1790_);
return v_res_1792_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1(lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg(v___y_1801_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___boxed(lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_){
_start:
{
lean_object* v_res_1815_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1(v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v_res_1815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1815_, 0, _res.v0);
}
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec(v___y_1805_);
return v_res_1815_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2(lean_object* v_opts_1816_, lean_object* v_opt_1817_){
_start:
{
lean_object* v_name_1818_; lean_object* v_defValue_1819_; lean_object* v_map_1820_; lean_object* v___x_1821_; 
v_name_1818_ = lean_ctor_get(v_opt_1817_, 0);
v_defValue_1819_ = lean_ctor_get(v_opt_1817_, 1);
v_map_1820_ = lean_ctor_get(v_opts_1816_, 0);
v___x_1821_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1820_, v_name_1818_);
if (!lean_is_scalar(v___x_1821_))
{
lean_object* v_val_1823_; 
v_val_1823_ = lean_ctor_get(v___x_1821_, 0);
lean_inc(v_val_1823_);
lean_dec_ref_known(v___x_1821_, 1);
if (lean_obj_tag(v_val_1823_) == 1)
{
uint8_t v_v_1824_; 
v_v_1824_ = lean_ctor_get_uint8(v_val_1823_, 0);
lean_dec_ref_known(v_val_1823_, 0);
return v_v_1824_;
}
else
{
uint8_t v___x_1825_; 
lean_dec(v_val_1823_);
v___x_1825_ = lean_unbox(v_defValue_1819_);
return v___x_1825_;
}
}
else
{
uint8_t v___x_1822_; 
v___x_1822_ = lean_unbox(v_defValue_1819_);
return v___x_1822_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2___boxed(lean_object* v_opts_1826_, lean_object* v_opt_1827_){
_start:
{
uint8_t v_res_1828_; lean_object* v_r_1829_; 
v_res_1828_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2(v_opts_1826_, v_opt_1827_);
lean_dec_ref(v_opt_1827_);
lean_dec_ref(v_opts_1826_);
v_r_1829_ = lean_box(v_res_1828_);
return v_r_1829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(lean_object* v_cls_1830_, lean_object* v_____do__lift_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
lean_object* v_toCold_1842_; lean_object* v_options_1843_; uint8_t v_hasTrace_1844_; 
v_toCold_1842_ = lean_ctor_get(v___y_1839_, 0);
v_options_1843_ = lean_ctor_get(v_toCold_1842_, 2);
v_hasTrace_1844_ = lean_ctor_get_uint8(v_options_1843_, sizeof(void*)*1);
if (v_hasTrace_1844_ == 0)
{
uint8_t v_tag_1845_; lean_object* v___x_1846_; 
lean_dec(v_cls_1830_);
v_tag_1845_ = 0;
v___x_1846_ = lean_box(v_hasTrace_1844_);
struct lean_results_1 _res = {v___x_1846_, v_tag_1845_};
return _res;
}
else
{
lean_object* v___x_1847_; lean_object* v___x_1848_; uint8_t v___x_1849_; uint8_t v_tag_1850_; lean_object* v___x_1851_; 
v___x_1847_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__5));
v___x_1848_ = l_Lean_Name_append(v___x_1847_, v_cls_1830_);
v___x_1849_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_1831_, v_options_1843_, v___x_1848_);
lean_dec(v___x_1848_);
v_tag_1850_ = 0;
v___x_1851_ = lean_box(v___x_1849_);
struct lean_results_1 _res = {v___x_1851_, v_tag_1850_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0___boxed(lean_object* v_cls_1852_, lean_object* v_____do__lift_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_){
_start:
{
lean_object* v_res_1864_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_1852_, v_____do__lift_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_);
v_res_1864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1864_, 0, _res.v0);
}
lean_dec(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v___y_1860_);
lean_dec_ref(v___y_1859_);
lean_dec(v___y_1858_);
lean_dec_ref(v___y_1857_);
lean_dec(v___y_1856_);
lean_dec_ref(v___y_1855_);
lean_dec(v___y_1854_);
lean_dec_ref(v_____do__lift_1853_);
return v_res_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__1(lean_object* v___x_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Lean_mkAppB(v___x_1865_, v___y_1866_, v___y_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2(lean_object* v_val_1869_, lean_object* v_lhs_1870_, lean_object* v_rhs_1871_, lean_object* v_P_1872_, uint8_t v___x_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_){
_start:
{
lean_object* v___y_1882_; uint8_t v___y_1883_; 
lean_inc_ref(v_lhs_1870_);
lean_inc_ref(v_val_1869_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients(v_val_1869_, v_lhs_1870_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1882_ = _res.v0;
v___y_1883_ = _res.v1;
}
if (v___y_1883_ == 0)
{
lean_object* v_fst_1884_; lean_object* v_snd_1885_; lean_object* v___y_1886_; uint8_t v___y_1887_; 
v_fst_1884_ = lean_ctor_get(v___y_1882_, 0);
lean_inc(v_fst_1884_);
v_snd_1885_ = lean_ctor_get(v___y_1882_, 1);
lean_inc(v_snd_1885_);
lean_dec(v___y_1882_);
lean_inc_ref(v_rhs_1871_);
lean_inc_ref(v_val_1869_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients(v_val_1869_, v_rhs_1871_, v_snd_1885_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
lean_object* v_fst_1888_; lean_object* v_snd_1889_; lean_object* v___y_1890_; uint8_t v___y_1891_; lean_object* v_fst_1892_; lean_object* v_snd_1893_; lean_object* v_common_1894_; lean_object* v_x_1895_; lean_object* v_y_1896_; lean_object* v___y_1897_; uint8_t v___y_1898_; 
v_fst_1888_ = lean_ctor_get(v___y_1886_, 0);
lean_inc(v_fst_1888_);
v_snd_1889_ = lean_ctor_get(v___y_1886_, 1);
lean_inc(v_snd_1889_);
lean_dec(v___y_1886_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_SharedCoefficients_compute___redArg(v_fst_1884_, v_fst_1888_, v_snd_1889_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
v_fst_1892_ = lean_ctor_get(v___y_1890_, 0);
lean_inc(v_fst_1892_);
v_snd_1893_ = lean_ctor_get(v___y_1890_, 1);
lean_inc(v_snd_1893_);
lean_dec(v___y_1890_);
v_common_1894_ = lean_ctor_get(v_fst_1892_, 0);
lean_inc_ref(v_common_1894_);
v_x_1895_ = lean_ctor_get(v_fst_1892_, 1);
lean_inc_ref(v_x_1895_);
v_y_1896_ = lean_ctor_get(v_fst_1892_, 2);
lean_inc_ref(v_y_1896_);
lean_dec(v_fst_1892_);
lean_inc_ref(v_val_1869_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr(v_common_1894_, v_val_1869_, v_snd_1893_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
lean_dec_ref(v_common_1894_);
if (v___y_1898_ == 0)
{
lean_object* v_fst_1899_; lean_object* v_snd_1900_; lean_object* v___y_1901_; uint8_t v___y_1902_; 
v_fst_1899_ = lean_ctor_get(v___y_1897_, 0);
lean_inc(v_fst_1899_);
v_snd_1900_ = lean_ctor_get(v___y_1897_, 1);
lean_inc(v_snd_1900_);
lean_dec(v___y_1897_);
lean_inc_ref(v_val_1869_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr(v_x_1895_, v_val_1869_, v_snd_1900_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1901_ = _res.v0;
v___y_1902_ = _res.v1;
}
lean_dec_ref(v_x_1895_);
if (v___y_1902_ == 0)
{
lean_object* v_fst_1903_; lean_object* v_snd_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
v_fst_1903_ = lean_ctor_get(v___y_1901_, 0);
lean_inc(v_fst_1903_);
v_snd_1904_ = lean_ctor_get(v___y_1901_, 1);
lean_inc(v_snd_1904_);
lean_dec(v___y_1901_);
lean_inc_ref(v_val_1869_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_CoefficientsMap_toExpr(v_y_1896_, v_val_1869_, v_snd_1904_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
lean_dec_ref(v_y_1896_);
if (v___y_1906_ == 0)
{
lean_object* v_fst_1907_; lean_object* v_snd_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1944_; 
v_fst_1907_ = lean_ctor_get(v___y_1905_, 0);
v_snd_1908_ = lean_ctor_get(v___y_1905_, 1);
v_isSharedCheck_1944_ = !lean_is_exclusive(v___y_1905_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1910_ = v___y_1905_;
v_isShared_1911_ = v_isSharedCheck_1944_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_snd_1908_);
lean_inc(v_fst_1907_);
lean_dec(v___y_1905_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1944_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___y_1913_; lean_object* v___y_1914_; lean_object* v___x_1934_; lean_object* v___f_1935_; lean_object* v___y_1937_; lean_object* v___x_1941_; 
lean_inc_ref(v_val_1869_);
v___x_1934_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_1869_);
v___f_1935_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__1), 3, 1);
lean_closure_set(v___f_1935_, 0, v___x_1934_);
lean_inc(v_fst_1899_);
lean_inc_ref(v___f_1935_);
v___x_1941_ = l_Option_merge___redArg(v___f_1935_, v_fst_1899_, v_fst_1903_);
if (!lean_is_scalar(v___x_1941_))
{
lean_object* v_val_1943_; 
v_val_1943_ = lean_ctor_get(v___x_1941_, 0);
lean_inc(v_val_1943_);
lean_dec_ref_known(v___x_1941_, 1);
v___y_1937_ = v_val_1943_;
goto v___jp_1936_;
}
else
{
lean_object* v___x_1942_; 
lean_inc_ref(v_val_1869_);
v___x_1942_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_neutralElement(v_val_1869_);
v___y_1937_ = v___x_1942_;
goto v___jp_1936_;
}
v___jp_1912_:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
lean_inc_ref(v_P_1872_);
v___x_1915_ = l_Lean_mkAppB(v_P_1872_, v_lhs_1870_, v_rhs_1871_);
v___x_1916_ = l_Lean_mkAppB(v_P_1872_, v___y_1913_, v___y_1914_);
v___x_1917_ = lean_expr_eqv(v___x_1915_, v___x_1916_);
if (v___x_1917_ == 0)
{
lean_object* v___y_1918_; uint8_t v___y_1919_; 
lean_inc_ref(v___x_1916_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_proveEqualityByAC(v___x_1915_, v___x_1916_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1918_ = _res.v0;
v___y_1919_ = _res.v1;
}
if (v___y_1919_ == 0)
{
lean_object* v___y_1920_; uint8_t v___y_1921_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1916_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1920_ = _res.v0;
v___y_1921_ = _res.v1;
}
if (v___y_1921_ == 0)
{
lean_object* v___x_1922_; lean_object* v___x_1924_; 
v___x_1922_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1922_, 0, v___y_1920_);
lean_ctor_set(v___x_1922_, 1, v___y_1918_);
lean_ctor_set_uint8(v___x_1922_, sizeof(void*)*2, v___x_1917_);
lean_ctor_set_uint8(v___x_1922_, sizeof(void*)*2 + 1, v___x_1917_);
if (v_isShared_1911_ == 0)
{
lean_ctor_set(v___x_1910_, 0, v___x_1922_);
v___x_1924_ = v___x_1910_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v___x_1922_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_snd_1908_);
v___x_1924_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
uint8_t v_tag_1925_; 
v_tag_1925_ = 0;
struct lean_results_1 _res = {v___x_1924_, v_tag_1925_};
return _res;
}
}
else
{
uint8_t v_tag_1927_; 
lean_dec(v___y_1918_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
v_tag_1927_ = 1;
struct lean_results_1 _res = {v___y_1920_, v_tag_1927_};
return _res;
}
}
else
{
uint8_t v_tag_1928_; 
lean_dec_ref(v___x_1916_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
v_tag_1928_ = 1;
struct lean_results_1 _res = {v___y_1918_, v_tag_1928_};
return _res;
}
}
else
{
lean_object* v___x_1929_; lean_object* v___x_1931_; 
lean_dec_ref(v___x_1916_);
lean_dec_ref(v___x_1915_);
v___x_1929_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1929_, 0, v___x_1873_);
lean_ctor_set_uint8(v___x_1929_, 1, v___x_1873_);
if (v_isShared_1911_ == 0)
{
lean_ctor_set(v___x_1910_, 0, v___x_1929_);
v___x_1931_ = v___x_1910_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v_snd_1908_);
v___x_1931_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
uint8_t v_tag_1932_; 
v_tag_1932_ = 0;
struct lean_results_1 _res = {v___x_1931_, v_tag_1932_};
return _res;
}
}
}
v___jp_1936_:
{
lean_object* v___x_1938_; 
v___x_1938_ = l_Option_merge___redArg(v___f_1935_, v_fst_1899_, v_fst_1907_);
if (!lean_is_scalar(v___x_1938_))
{
lean_object* v_val_1940_; 
lean_dec_ref(v_val_1869_);
v_val_1940_ = lean_ctor_get(v___x_1938_, 0);
lean_inc(v_val_1940_);
lean_dec_ref_known(v___x_1938_, 1);
v___y_1913_ = v___y_1937_;
v___y_1914_ = v_val_1940_;
goto v___jp_1912_;
}
else
{
lean_object* v___x_1939_; 
v___x_1939_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_neutralElement(v_val_1869_);
v___y_1913_ = v___y_1937_;
v___y_1914_ = v___x_1939_;
goto v___jp_1912_;
}
}
}
}
else
{
uint8_t v_tag_1945_; 
lean_dec(v_fst_1903_);
lean_dec(v_fst_1899_);
lean_dec_ref(v_P_1872_);
lean_dec_ref(v_rhs_1871_);
lean_dec_ref(v_lhs_1870_);
lean_dec_ref(v_val_1869_);
v_tag_1945_ = 1;
struct lean_results_1 _res = {v___y_1905_, v_tag_1945_};
return _res;
}
}
else
{
uint8_t v_tag_1946_; 
lean_dec(v_fst_1899_);
lean_dec_ref(v_y_1896_);
lean_dec_ref(v_P_1872_);
lean_dec_ref(v_rhs_1871_);
lean_dec_ref(v_lhs_1870_);
lean_dec_ref(v_val_1869_);
v_tag_1946_ = 1;
struct lean_results_1 _res = {v___y_1901_, v_tag_1946_};
return _res;
}
}
else
{
uint8_t v_tag_1947_; 
lean_dec_ref(v_y_1896_);
lean_dec_ref(v_x_1895_);
lean_dec_ref(v_P_1872_);
lean_dec_ref(v_rhs_1871_);
lean_dec_ref(v_lhs_1870_);
lean_dec_ref(v_val_1869_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___y_1897_, v_tag_1947_};
return _res;
}
}
else
{
uint8_t v_tag_1948_; 
lean_dec(v_fst_1884_);
lean_dec_ref(v_P_1872_);
lean_dec_ref(v_rhs_1871_);
lean_dec_ref(v_lhs_1870_);
lean_dec_ref(v_val_1869_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1886_, v_tag_1948_};
return _res;
}
}
else
{
uint8_t v_tag_1949_; 
lean_dec_ref(v_P_1872_);
lean_dec_ref(v_rhs_1871_);
lean_dec_ref(v_lhs_1870_);
lean_dec_ref(v_val_1869_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v___y_1882_, v_tag_1949_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2___boxed(lean_object* v_val_1950_, lean_object* v_lhs_1951_, lean_object* v_rhs_1952_, lean_object* v_P_1953_, lean_object* v___x_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_){
_start:
{
uint8_t v___x_180424__boxed_1963_; lean_object* v_res_1964_; 
v___x_180424__boxed_1963_ = lean_unbox(v___x_1954_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2(v_val_1950_, v_lhs_1951_, v_rhs_1952_, v_P_1953_, v___x_180424__boxed_1963_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
v_res_1964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1964_, 0, _res.v0);
}
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1960_);
lean_dec(v___y_1959_);
lean_dec_ref(v___y_1958_);
lean_dec(v___y_1957_);
lean_dec_ref(v___y_1956_);
return v_res_1964_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; 
v___x_1966_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__0));
v___x_1967_ = l_Lean_stringToMessageData(v___x_1966_);
return v___x_1967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3(lean_object* v_x_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_){
_start:
{
lean_object* v___x_1979_; uint8_t v_tag_1980_; 
v___x_1979_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___closed__1);
v_tag_1980_ = 0;
struct lean_results_1 _res = {v___x_1979_, v_tag_1980_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3___boxed(lean_object* v_x_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
lean_object* v_res_1992_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__3(v_x_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_);
v_res_1992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1992_, 0, _res.v0);
}
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
lean_dec(v___y_1982_);
lean_dec_ref(v_x_1981_);
return v_res_1992_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(lean_object* v_cls_1993_, lean_object* v_msg_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v_ref_2000_; lean_object* v___y_2001_; uint8_t v___y_2002_; lean_object* v___x_2003_; lean_object* v_traceState_2004_; lean_object* v_env_2005_; lean_object* v_nextMacroScope_2006_; lean_object* v_ngen_2007_; lean_object* v_auxDeclNGen_2008_; lean_object* v_cache_2009_; lean_object* v_recordedDeps_2010_; lean_object* v_messages_2011_; lean_object* v_infoState_2012_; lean_object* v_snapshotTasks_2013_; lean_object* v___x_2015_; uint8_t v_isShared_2016_; uint8_t v_isSharedCheck_2041_; 
v_ref_2000_ = lean_ctor_get(v___y_1997_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(v_msg_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
v___y_2001_ = _res.v0;
v___y_2002_ = _res.v1;
}
v___x_2003_ = lean_st_ref_take(v___y_1998_);
v_traceState_2004_ = lean_ctor_get(v___x_2003_, 4);
v_env_2005_ = lean_ctor_get(v___x_2003_, 0);
v_nextMacroScope_2006_ = lean_ctor_get(v___x_2003_, 1);
v_ngen_2007_ = lean_ctor_get(v___x_2003_, 2);
v_auxDeclNGen_2008_ = lean_ctor_get(v___x_2003_, 3);
v_cache_2009_ = lean_ctor_get(v___x_2003_, 5);
v_recordedDeps_2010_ = lean_ctor_get(v___x_2003_, 6);
v_messages_2011_ = lean_ctor_get(v___x_2003_, 7);
v_infoState_2012_ = lean_ctor_get(v___x_2003_, 8);
v_snapshotTasks_2013_ = lean_ctor_get(v___x_2003_, 9);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_2003_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2015_ = v___x_2003_;
v_isShared_2016_ = v_isSharedCheck_2041_;
goto v_resetjp_2014_;
}
else
{
lean_inc(v_snapshotTasks_2013_);
lean_inc(v_infoState_2012_);
lean_inc(v_messages_2011_);
lean_inc(v_recordedDeps_2010_);
lean_inc(v_cache_2009_);
lean_inc(v_traceState_2004_);
lean_inc(v_auxDeclNGen_2008_);
lean_inc(v_ngen_2007_);
lean_inc(v_nextMacroScope_2006_);
lean_inc(v_env_2005_);
lean_dec(v___x_2003_);
v___x_2015_ = lean_box(0);
v_isShared_2016_ = v_isSharedCheck_2041_;
goto v_resetjp_2014_;
}
v_resetjp_2014_:
{
uint64_t v_tid_2017_; lean_object* v_traces_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2040_; 
v_tid_2017_ = lean_ctor_get_uint64(v_traceState_2004_, sizeof(void*)*1);
v_traces_2018_ = lean_ctor_get(v_traceState_2004_, 0);
v_isSharedCheck_2040_ = !lean_is_exclusive(v_traceState_2004_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2020_ = v_traceState_2004_;
v_isShared_2021_ = v_isSharedCheck_2040_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_traces_2018_);
lean_dec(v_traceState_2004_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2040_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; double v___x_2024_; uint8_t v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2033_; 
v___x_2022_ = lean_box(0);
v___x_2023_ = lean_box(0);
v___x_2024_ = lean_float_of_bits(0ULL);
v___x_2025_ = 0;
v___x_2026_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__0));
v___x_2027_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2027_, 0, v_cls_1993_);
lean_ctor_set(v___x_2027_, 1, v___x_2023_);
lean_ctor_set(v___x_2027_, 2, v___x_2026_);
lean_ctor_set_float(v___x_2027_, sizeof(void*)*3, v___x_2024_);
lean_ctor_set_float(v___x_2027_, sizeof(void*)*3 + 8, v___x_2024_);
lean_ctor_set_uint8(v___x_2027_, sizeof(void*)*3 + 16, v___x_2025_);
v___x_2028_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__1));
v___x_2029_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2029_, 0, v___x_2027_);
lean_ctor_set(v___x_2029_, 1, v___y_2001_);
lean_ctor_set(v___x_2029_, 2, v___x_2028_);
lean_inc(v_ref_2000_);
v___x_2030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2030_, 0, v_ref_2000_);
lean_ctor_set(v___x_2030_, 1, v___x_2029_);
v___x_2031_ = l_Lean_PersistentArray_push___redArg(v_traces_2018_, v___x_2030_);
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 0, v___x_2031_);
v___x_2033_ = v___x_2020_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v___x_2031_);
lean_ctor_set_uint64(v_reuseFailAlloc_2039_, sizeof(void*)*1, v_tid_2017_);
v___x_2033_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v___x_2035_; 
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 4, v___x_2033_);
v___x_2035_ = v___x_2015_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v_env_2005_);
lean_ctor_set(v_reuseFailAlloc_2038_, 1, v_nextMacroScope_2006_);
lean_ctor_set(v_reuseFailAlloc_2038_, 2, v_ngen_2007_);
lean_ctor_set(v_reuseFailAlloc_2038_, 3, v_auxDeclNGen_2008_);
lean_ctor_set(v_reuseFailAlloc_2038_, 4, v___x_2033_);
lean_ctor_set(v_reuseFailAlloc_2038_, 5, v_cache_2009_);
lean_ctor_set(v_reuseFailAlloc_2038_, 6, v_recordedDeps_2010_);
lean_ctor_set(v_reuseFailAlloc_2038_, 7, v_messages_2011_);
lean_ctor_set(v_reuseFailAlloc_2038_, 8, v_infoState_2012_);
lean_ctor_set(v_reuseFailAlloc_2038_, 9, v_snapshotTasks_2013_);
v___x_2035_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
lean_object* v___x_2036_; uint8_t v_tag_2037_; 
v___x_2036_ = lean_st_ref_put(v___y_1998_, v___x_2035_);
v_tag_2037_ = 0;
struct lean_results_1 _res = {v___x_2022_, v_tag_2037_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg___boxed(lean_object* v_cls_2042_, lean_object* v_msg_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_){
_start:
{
lean_object* v_res_2049_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2042_, v_msg_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_);
v_res_2049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2049_, 0, _res.v0);
}
lean_dec(v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec(v___y_2045_);
lean_dec_ref(v___y_2044_);
return v_res_2049_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2(void){
_start:
{
lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2053_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__1));
v___x_2054_ = l_Lean_stringToMessageData(v___x_2053_);
return v___x_2054_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4(void){
_start:
{
lean_object* v___x_2056_; lean_object* v___x_2057_; 
v___x_2056_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__3));
v___x_2057_ = l_Lean_stringToMessageData(v___x_2056_);
return v___x_2057_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6(void){
_start:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__5));
v___x_2060_ = l_Lean_stringToMessageData(v___x_2059_);
return v___x_2060_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__7(void){
_start:
{
lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2061_ = lean_box(0);
v___x_2062_ = lean_unsigned_to_nat(16u);
v___x_2063_ = lean_mk_array(v___x_2062_, v___x_2061_);
return v___x_2063_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8(void){
_start:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2064_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__7, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__7);
v___x_2065_ = lean_unsigned_to_nat(0u);
v___x_2066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2065_);
lean_ctor_set(v___x_2066_, 1, v___x_2064_);
return v___x_2066_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11(void){
_start:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; 
v___x_2070_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__10));
v___x_2071_ = l_Lean_stringToMessageData(v___x_2070_);
return v___x_2071_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13(void){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__12));
v___x_2074_ = l_Lean_stringToMessageData(v___x_2073_);
return v___x_2074_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15(void){
_start:
{
lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2076_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__14));
v___x_2077_ = l_Lean_stringToMessageData(v___x_2076_);
return v___x_2077_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6(lean_object* v_lhs_2078_, lean_object* v_rhs_2079_, lean_object* v___f_2080_, lean_object* v_cls_2081_, lean_object* v_P_2082_, lean_object* v_____r_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(v_lhs_2078_);
if (lean_obj_tag(v___x_2100_) == 1)
{
lean_object* v_val_2101_; lean_object* v___x_2102_; 
v_val_2101_ = lean_ctor_get(v___x_2100_, 0);
lean_inc(v_val_2101_);
lean_dec_ref_known(v___x_2100_, 1);
v___x_2102_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(v_rhs_2079_);
if (lean_obj_tag(v___x_2102_) == 1)
{
lean_object* v_val_2103_; uint8_t v___x_2104_; 
v_val_2103_ = lean_ctor_get(v___x_2102_, 0);
lean_inc(v_val_2103_);
lean_dec_ref_known(v___x_2102_, 1);
v___x_2104_ = lean_expr_eqv(v_val_2101_, v_val_2103_);
if (v___x_2104_ == 0)
{
lean_object* v_toCold_2108_; lean_object* v_inheritedTraceOptions_2109_; lean_object* v___x_2110_; 
lean_dec_ref(v_P_2082_);
v_toCold_2108_ = lean_ctor_get(v___y_2091_, 0);
v_inheritedTraceOptions_2109_ = lean_ctor_get(v_toCold_2108_, 11);
lean_inc(v___y_2092_);
lean_inc_ref(v___y_2091_);
lean_inc(v___y_2090_);
lean_inc_ref(v___y_2089_);
lean_inc(v___y_2088_);
lean_inc_ref(v___y_2087_);
lean_inc(v___y_2086_);
lean_inc_ref(v___y_2085_);
lean_inc(v___y_2084_);
lean_inc_ref(v_inheritedTraceOptions_2109_);
v___x_2110_ = lean_apply_11(v___f_2080_, v_inheritedTraceOptions_2109_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, lean_box(0));
if (lean_ptr_tag(v___x_2110_) == 0)
{
lean_object* v_a_2111_; uint8_t v___x_2112_; 
v_a_2111_ = lean_ctor_get(v___x_2110_, 0);
lean_inc(v_a_2111_);
lean_dec_ref_known(v___x_2110_, 1);
v___x_2112_ = lean_unbox(v_a_2111_);
lean_dec(v_a_2111_);
if (v___x_2112_ == 0)
{
lean_dec(v_val_2103_);
lean_dec(v_val_2101_);
lean_dec(v_cls_2081_);
lean_dec_ref(v_rhs_2079_);
lean_dec_ref(v_lhs_2078_);
goto v___jp_2105_;
}
else
{
lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___y_2129_; uint8_t v___y_2130_; 
v___x_2113_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2);
v___x_2114_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2101_);
v___x_2115_ = l_Lean_MessageData_ofExpr(v___x_2114_);
v___x_2116_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2113_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
v___x_2117_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4);
v___x_2118_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2116_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
v___x_2119_ = l_Lean_indentExpr(v_lhs_2078_);
v___x_2120_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2118_);
lean_ctor_set(v___x_2120_, 1, v___x_2119_);
v___x_2121_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6);
v___x_2122_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2120_);
lean_ctor_set(v___x_2122_, 1, v___x_2121_);
v___x_2123_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2103_);
v___x_2124_ = l_Lean_MessageData_ofExpr(v___x_2123_);
v___x_2125_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2122_);
lean_ctor_set(v___x_2125_, 1, v___x_2124_);
v___x_2126_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2125_);
lean_ctor_set(v___x_2126_, 1, v___x_2117_);
v___x_2127_ = l_Lean_indentExpr(v_rhs_2079_);
v___x_2128_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2128_, 0, v___x_2126_);
lean_ctor_set(v___x_2128_, 1, v___x_2127_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2081_, v___x_2128_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v___y_2129_ = _res.v0;
v___y_2130_ = _res.v1;
}
if (v___y_2130_ == 0)
{
lean_dec(v___y_2129_);
goto v___jp_2105_;
}
else
{
uint8_t v_tag_2131_; 
v_tag_2131_ = 1;
struct lean_results_1 _res = {v___y_2129_, v_tag_2131_};
return _res;
}
}
}
else
{
lean_object* v_a_2132_; uint8_t v_tag_2133_; 
lean_dec(v_val_2103_);
lean_dec(v_val_2101_);
lean_dec(v_cls_2081_);
lean_dec_ref(v_rhs_2079_);
lean_dec_ref(v_lhs_2078_);
v_a_2132_ = lean_ctor_get(v___x_2110_, 0);
lean_inc(v_a_2132_);
lean_dec_ref_known(v___x_2110_, 1);
v_tag_2133_ = 1;
struct lean_results_1 _res = {v_a_2132_, v_tag_2133_};
return _res;
}
}
else
{
lean_object* v_toCold_2134_; lean_object* v_options_2135_; lean_object* v_inheritedTraceOptions_2136_; uint8_t v_hasTrace_2137_; uint8_t v___x_2138_; lean_object* v___x_2139_; lean_object* v___f_2140_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; 
lean_dec(v_val_2103_);
lean_dec_ref(v___f_2080_);
v_toCold_2134_ = lean_ctor_get(v___y_2091_, 0);
v_options_2135_ = lean_ctor_get(v_toCold_2134_, 2);
v_inheritedTraceOptions_2136_ = lean_ctor_get(v_toCold_2134_, 11);
v_hasTrace_2137_ = lean_ctor_get_uint8(v_options_2135_, sizeof(void*)*1);
v___x_2138_ = 0;
v___x_2139_ = lean_box(v___x_2138_);
lean_inc(v_val_2101_);
v___f_2140_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2___boxed), 13, 5);
lean_closure_set(v___f_2140_, 0, v_val_2101_);
lean_closure_set(v___f_2140_, 1, v_lhs_2078_);
lean_closure_set(v___f_2140_, 2, v_rhs_2079_);
lean_closure_set(v___f_2140_, 3, v_P_2082_);
lean_closure_set(v___f_2140_, 4, v___x_2139_);
if (v_hasTrace_2137_ == 0)
{
lean_dec(v_cls_2081_);
v___y_2142_ = v___y_2087_;
v___y_2143_ = v___y_2088_;
v___y_2144_ = v___y_2089_;
v___y_2145_ = v___y_2090_;
v___y_2146_ = v___y_2091_;
v___y_2147_ = v___y_2092_;
goto v___jp_2141_;
}
else
{
lean_object* v___x_2153_; lean_object* v___x_2154_; uint8_t v___x_2155_; 
v___x_2153_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__5));
lean_inc(v_cls_2081_);
v___x_2154_ = l_Lean_Name_append(v___x_2153_, v_cls_2081_);
v___x_2155_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2136_, v_options_2135_, v___x_2154_);
lean_dec(v___x_2154_);
if (v___x_2155_ == 0)
{
lean_dec(v_cls_2081_);
v___y_2142_ = v___y_2087_;
v___y_2143_ = v___y_2088_;
v___y_2144_ = v___y_2089_;
v___y_2145_ = v___y_2090_;
v___y_2146_ = v___y_2091_;
v___y_2147_ = v___y_2092_;
goto v___jp_2141_;
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___y_2162_; uint8_t v___y_2163_; 
v___x_2156_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11);
lean_inc(v_val_2101_);
v___x_2157_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2101_);
v___x_2158_ = l_Lean_MessageData_ofExpr(v___x_2157_);
v___x_2159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2156_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
v___x_2160_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13);
v___x_2161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2159_);
lean_ctor_set(v___x_2161_, 1, v___x_2160_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2081_, v___x_2161_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v___y_2162_ = _res.v0;
v___y_2163_ = _res.v1;
}
if (v___y_2163_ == 0)
{
lean_dec(v___y_2162_);
v___y_2142_ = v___y_2087_;
v___y_2143_ = v___y_2088_;
v___y_2144_ = v___y_2089_;
v___y_2145_ = v___y_2090_;
v___y_2146_ = v___y_2091_;
v___y_2147_ = v___y_2092_;
goto v___jp_2141_;
}
else
{
uint8_t v_tag_2164_; 
lean_dec_ref(v___f_2140_);
lean_dec(v_val_2101_);
v_tag_2164_ = 1;
struct lean_results_1 _res = {v___y_2162_, v_tag_2164_};
return _res;
}
}
}
v___jp_2141_:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2148_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8);
v___x_2149_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__9));
v___x_2150_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2150_, 0, v_val_2101_);
lean_ctor_set(v___x_2150_, 1, v___x_2148_);
lean_ctor_set(v___x_2150_, 2, v___x_2149_);
return l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg(v___f_2140_, v___x_2150_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
}
}
v___jp_2105_:
{
lean_object* v___x_2106_; uint8_t v_tag_2107_; 
v___x_2106_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2106_, 0, v___x_2104_);
lean_ctor_set_uint8(v___x_2106_, 1, v___x_2104_);
v_tag_2107_ = 0;
struct lean_results_1 _res = {v___x_2106_, v_tag_2107_};
return _res;
}
}
else
{
lean_object* v_toCold_2165_; lean_object* v_inheritedTraceOptions_2166_; lean_object* v___x_2167_; 
lean_dec(v___x_2102_);
lean_dec(v_val_2101_);
lean_dec_ref(v_P_2082_);
lean_dec_ref(v_lhs_2078_);
v_toCold_2165_ = lean_ctor_get(v___y_2091_, 0);
v_inheritedTraceOptions_2166_ = lean_ctor_get(v_toCold_2165_, 11);
lean_inc(v___y_2092_);
lean_inc_ref(v___y_2091_);
lean_inc(v___y_2090_);
lean_inc_ref(v___y_2089_);
lean_inc(v___y_2088_);
lean_inc_ref(v___y_2087_);
lean_inc(v___y_2086_);
lean_inc_ref(v___y_2085_);
lean_inc(v___y_2084_);
lean_inc_ref(v_inheritedTraceOptions_2166_);
v___x_2167_ = lean_apply_11(v___f_2080_, v_inheritedTraceOptions_2166_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, lean_box(0));
if (lean_ptr_tag(v___x_2167_) == 0)
{
lean_object* v_a_2168_; uint8_t v___x_2169_; 
v_a_2168_ = lean_ctor_get(v___x_2167_, 0);
lean_inc(v_a_2168_);
lean_dec_ref_known(v___x_2167_, 1);
v___x_2169_ = lean_unbox(v_a_2168_);
lean_dec(v_a_2168_);
if (v___x_2169_ == 0)
{
lean_dec(v_cls_2081_);
lean_dec_ref(v_rhs_2079_);
goto v___jp_2094_;
}
else
{
lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___y_2173_; uint8_t v___y_2174_; 
v___x_2170_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15);
v___x_2171_ = l_Lean_indentExpr(v_rhs_2079_);
v___x_2172_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2170_);
lean_ctor_set(v___x_2172_, 1, v___x_2171_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2081_, v___x_2172_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v___y_2173_ = _res.v0;
v___y_2174_ = _res.v1;
}
if (v___y_2174_ == 0)
{
lean_dec(v___y_2173_);
goto v___jp_2094_;
}
else
{
uint8_t v_tag_2175_; 
v_tag_2175_ = 1;
struct lean_results_1 _res = {v___y_2173_, v_tag_2175_};
return _res;
}
}
}
else
{
lean_object* v_a_2176_; uint8_t v_tag_2177_; 
lean_dec(v_cls_2081_);
lean_dec_ref(v_rhs_2079_);
v_a_2176_ = lean_ctor_get(v___x_2167_, 0);
lean_inc(v_a_2176_);
lean_dec_ref_known(v___x_2167_, 1);
v_tag_2177_ = 1;
struct lean_results_1 _res = {v_a_2176_, v_tag_2177_};
return _res;
}
}
}
else
{
lean_object* v_toCold_2178_; lean_object* v_inheritedTraceOptions_2179_; lean_object* v___x_2180_; 
lean_dec(v___x_2100_);
lean_dec_ref(v_P_2082_);
lean_dec_ref(v_rhs_2079_);
v_toCold_2178_ = lean_ctor_get(v___y_2091_, 0);
v_inheritedTraceOptions_2179_ = lean_ctor_get(v_toCold_2178_, 11);
lean_inc(v___y_2092_);
lean_inc_ref(v___y_2091_);
lean_inc(v___y_2090_);
lean_inc_ref(v___y_2089_);
lean_inc(v___y_2088_);
lean_inc_ref(v___y_2087_);
lean_inc(v___y_2086_);
lean_inc_ref(v___y_2085_);
lean_inc(v___y_2084_);
lean_inc_ref(v_inheritedTraceOptions_2179_);
v___x_2180_ = lean_apply_11(v___f_2080_, v_inheritedTraceOptions_2179_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, lean_box(0));
if (lean_ptr_tag(v___x_2180_) == 0)
{
lean_object* v_a_2181_; uint8_t v___x_2182_; 
v_a_2181_ = lean_ctor_get(v___x_2180_, 0);
lean_inc(v_a_2181_);
lean_dec_ref_known(v___x_2180_, 1);
v___x_2182_ = lean_unbox(v_a_2181_);
lean_dec(v_a_2181_);
if (v___x_2182_ == 0)
{
lean_dec(v_cls_2081_);
lean_dec_ref(v_lhs_2078_);
goto v___jp_2097_;
}
else
{
lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___y_2186_; uint8_t v___y_2187_; 
v___x_2183_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15);
v___x_2184_ = l_Lean_indentExpr(v_lhs_2078_);
v___x_2185_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2183_);
lean_ctor_set(v___x_2185_, 1, v___x_2184_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2081_, v___x_2185_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v___y_2186_ = _res.v0;
v___y_2187_ = _res.v1;
}
if (v___y_2187_ == 0)
{
lean_dec(v___y_2186_);
goto v___jp_2097_;
}
else
{
uint8_t v_tag_2188_; 
v_tag_2188_ = 1;
struct lean_results_1 _res = {v___y_2186_, v_tag_2188_};
return _res;
}
}
}
else
{
lean_object* v_a_2189_; uint8_t v_tag_2190_; 
lean_dec(v_cls_2081_);
lean_dec_ref(v_lhs_2078_);
v_a_2189_ = lean_ctor_get(v___x_2180_, 0);
lean_inc(v_a_2189_);
lean_dec_ref_known(v___x_2180_, 1);
v_tag_2190_ = 1;
struct lean_results_1 _res = {v_a_2189_, v_tag_2190_};
return _res;
}
}
v___jp_2094_:
{
lean_object* v___x_2095_; uint8_t v_tag_2096_; 
v___x_2095_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0));
v_tag_2096_ = 0;
struct lean_results_1 _res = {v___x_2095_, v_tag_2096_};
return _res;
}
v___jp_2097_:
{
lean_object* v___x_2098_; uint8_t v_tag_2099_; 
v___x_2098_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0));
v_tag_2099_ = 0;
struct lean_results_1 _res = {v___x_2098_, v_tag_2099_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___boxed(lean_object* v_lhs_2191_, lean_object* v_rhs_2192_, lean_object* v___f_2193_, lean_object* v_cls_2194_, lean_object* v_P_2195_, lean_object* v_____r_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
lean_object* v_res_2207_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6(v_lhs_2191_, v_rhs_2192_, v___f_2193_, v_cls_2194_, v_P_2195_, v_____r_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
v_res_2207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2207_, 0, _res.v0);
}
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2204_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec(v___y_2197_);
return v_res_2207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__7(lean_object* v_lhs_2208_, lean_object* v_rhs_2209_, uint8_t v___x_2210_, lean_object* v___f_2211_, lean_object* v_cls_2212_, lean_object* v_P_2213_, lean_object* v_____r_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(v_lhs_2208_);
if (lean_obj_tag(v___x_2234_) == 1)
{
lean_object* v_val_2235_; lean_object* v___x_2236_; 
v_val_2235_ = lean_ctor_get(v___x_2234_, 0);
lean_inc(v_val_2235_);
lean_dec_ref_known(v___x_2234_, 1);
v___x_2236_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(v_rhs_2209_);
if (lean_obj_tag(v___x_2236_) == 1)
{
lean_object* v_val_2237_; uint8_t v___x_2238_; 
v_val_2237_ = lean_ctor_get(v___x_2236_, 0);
lean_inc(v_val_2237_);
lean_dec_ref_known(v___x_2236_, 1);
v___x_2238_ = lean_expr_eqv(v_val_2235_, v_val_2237_);
if (v___x_2238_ == 0)
{
lean_object* v_toCold_2239_; lean_object* v_inheritedTraceOptions_2240_; lean_object* v___x_2241_; 
lean_dec_ref(v_P_2213_);
v_toCold_2239_ = lean_ctor_get(v___y_2222_, 0);
v_inheritedTraceOptions_2240_ = lean_ctor_get(v_toCold_2239_, 11);
lean_inc(v___y_2223_);
lean_inc_ref(v___y_2222_);
lean_inc(v___y_2221_);
lean_inc_ref(v___y_2220_);
lean_inc(v___y_2219_);
lean_inc_ref(v___y_2218_);
lean_inc(v___y_2217_);
lean_inc_ref(v___y_2216_);
lean_inc(v___y_2215_);
lean_inc_ref(v_inheritedTraceOptions_2240_);
v___x_2241_ = lean_apply_11(v___f_2211_, v_inheritedTraceOptions_2240_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, lean_box(0));
if (lean_ptr_tag(v___x_2241_) == 0)
{
lean_object* v_a_2242_; uint8_t v___x_2243_; 
v_a_2242_ = lean_ctor_get(v___x_2241_, 0);
lean_inc(v_a_2242_);
lean_dec_ref_known(v___x_2241_, 1);
v___x_2243_ = lean_unbox(v_a_2242_);
lean_dec(v_a_2242_);
if (v___x_2243_ == 0)
{
lean_dec(v_val_2237_);
lean_dec(v_val_2235_);
lean_dec(v_cls_2212_);
lean_dec_ref(v_rhs_2209_);
lean_dec_ref(v_lhs_2208_);
goto v___jp_2225_;
}
else
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___y_2260_; uint8_t v___y_2261_; 
v___x_2244_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2);
v___x_2245_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2235_);
v___x_2246_ = l_Lean_MessageData_ofExpr(v___x_2245_);
v___x_2247_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2244_);
lean_ctor_set(v___x_2247_, 1, v___x_2246_);
v___x_2248_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4);
v___x_2249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2247_);
lean_ctor_set(v___x_2249_, 1, v___x_2248_);
v___x_2250_ = l_Lean_indentExpr(v_lhs_2208_);
v___x_2251_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2249_);
lean_ctor_set(v___x_2251_, 1, v___x_2250_);
v___x_2252_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6);
v___x_2253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2251_);
lean_ctor_set(v___x_2253_, 1, v___x_2252_);
v___x_2254_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2237_);
v___x_2255_ = l_Lean_MessageData_ofExpr(v___x_2254_);
v___x_2256_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2253_);
lean_ctor_set(v___x_2256_, 1, v___x_2255_);
v___x_2257_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2257_, 0, v___x_2256_);
lean_ctor_set(v___x_2257_, 1, v___x_2248_);
v___x_2258_ = l_Lean_indentExpr(v_rhs_2209_);
v___x_2259_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2257_);
lean_ctor_set(v___x_2259_, 1, v___x_2258_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2212_, v___x_2259_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
v___y_2260_ = _res.v0;
v___y_2261_ = _res.v1;
}
if (v___y_2261_ == 0)
{
lean_dec(v___y_2260_);
goto v___jp_2225_;
}
else
{
uint8_t v_tag_2262_; 
v_tag_2262_ = 1;
struct lean_results_1 _res = {v___y_2260_, v_tag_2262_};
return _res;
}
}
}
else
{
lean_object* v_a_2263_; uint8_t v_tag_2264_; 
lean_dec(v_val_2237_);
lean_dec(v_val_2235_);
lean_dec(v_cls_2212_);
lean_dec_ref(v_rhs_2209_);
lean_dec_ref(v_lhs_2208_);
v_a_2263_ = lean_ctor_get(v___x_2241_, 0);
lean_inc(v_a_2263_);
lean_dec_ref_known(v___x_2241_, 1);
v_tag_2264_ = 1;
struct lean_results_1 _res = {v_a_2263_, v_tag_2264_};
return _res;
}
}
else
{
lean_object* v_toCold_2265_; lean_object* v_options_2266_; lean_object* v_inheritedTraceOptions_2267_; uint8_t v_hasTrace_2268_; lean_object* v___x_2269_; lean_object* v___f_2270_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2277_; 
lean_dec(v_val_2237_);
lean_dec_ref(v___f_2211_);
v_toCold_2265_ = lean_ctor_get(v___y_2222_, 0);
v_options_2266_ = lean_ctor_get(v_toCold_2265_, 2);
v_inheritedTraceOptions_2267_ = lean_ctor_get(v_toCold_2265_, 11);
v_hasTrace_2268_ = lean_ctor_get_uint8(v_options_2266_, sizeof(void*)*1);
v___x_2269_ = lean_box(v___x_2210_);
lean_inc(v_val_2235_);
v___f_2270_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2___boxed), 13, 5);
lean_closure_set(v___f_2270_, 0, v_val_2235_);
lean_closure_set(v___f_2270_, 1, v_lhs_2208_);
lean_closure_set(v___f_2270_, 2, v_rhs_2209_);
lean_closure_set(v___f_2270_, 3, v_P_2213_);
lean_closure_set(v___f_2270_, 4, v___x_2269_);
if (v_hasTrace_2268_ == 0)
{
lean_dec(v_cls_2212_);
v___y_2272_ = v___y_2218_;
v___y_2273_ = v___y_2219_;
v___y_2274_ = v___y_2220_;
v___y_2275_ = v___y_2221_;
v___y_2276_ = v___y_2222_;
v___y_2277_ = v___y_2223_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2283_; lean_object* v___x_2284_; uint8_t v___x_2285_; 
v___x_2283_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__5));
lean_inc(v_cls_2212_);
v___x_2284_ = l_Lean_Name_append(v___x_2283_, v_cls_2212_);
v___x_2285_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2267_, v_options_2266_, v___x_2284_);
lean_dec(v___x_2284_);
if (v___x_2285_ == 0)
{
lean_dec(v_cls_2212_);
v___y_2272_ = v___y_2218_;
v___y_2273_ = v___y_2219_;
v___y_2274_ = v___y_2220_;
v___y_2275_ = v___y_2221_;
v___y_2276_ = v___y_2222_;
v___y_2277_ = v___y_2223_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___y_2292_; uint8_t v___y_2293_; 
v___x_2286_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11);
lean_inc(v_val_2235_);
v___x_2287_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2235_);
v___x_2288_ = l_Lean_MessageData_ofExpr(v___x_2287_);
v___x_2289_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2286_);
lean_ctor_set(v___x_2289_, 1, v___x_2288_);
v___x_2290_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13);
v___x_2291_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2289_);
lean_ctor_set(v___x_2291_, 1, v___x_2290_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2212_, v___x_2291_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
v___y_2292_ = _res.v0;
v___y_2293_ = _res.v1;
}
if (v___y_2293_ == 0)
{
lean_dec(v___y_2292_);
v___y_2272_ = v___y_2218_;
v___y_2273_ = v___y_2219_;
v___y_2274_ = v___y_2220_;
v___y_2275_ = v___y_2221_;
v___y_2276_ = v___y_2222_;
v___y_2277_ = v___y_2223_;
goto v___jp_2271_;
}
else
{
uint8_t v_tag_2294_; 
lean_dec_ref(v___f_2270_);
lean_dec(v_val_2235_);
v_tag_2294_ = 1;
struct lean_results_1 _res = {v___y_2292_, v_tag_2294_};
return _res;
}
}
}
v___jp_2271_:
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; 
v___x_2278_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8);
v___x_2279_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__9));
v___x_2280_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2280_, 0, v_val_2235_);
lean_ctor_set(v___x_2280_, 1, v___x_2278_);
lean_ctor_set(v___x_2280_, 2, v___x_2279_);
return l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg(v___f_2270_, v___x_2280_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_);
}
}
}
else
{
lean_object* v_toCold_2295_; lean_object* v_inheritedTraceOptions_2296_; lean_object* v___x_2297_; 
lean_dec(v___x_2236_);
lean_dec(v_val_2235_);
lean_dec_ref(v_P_2213_);
lean_dec_ref(v_lhs_2208_);
v_toCold_2295_ = lean_ctor_get(v___y_2222_, 0);
v_inheritedTraceOptions_2296_ = lean_ctor_get(v_toCold_2295_, 11);
lean_inc(v___y_2223_);
lean_inc_ref(v___y_2222_);
lean_inc(v___y_2221_);
lean_inc_ref(v___y_2220_);
lean_inc(v___y_2219_);
lean_inc_ref(v___y_2218_);
lean_inc(v___y_2217_);
lean_inc_ref(v___y_2216_);
lean_inc(v___y_2215_);
lean_inc_ref(v_inheritedTraceOptions_2296_);
v___x_2297_ = lean_apply_11(v___f_2211_, v_inheritedTraceOptions_2296_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, lean_box(0));
if (lean_ptr_tag(v___x_2297_) == 0)
{
lean_object* v_a_2298_; uint8_t v___x_2299_; 
v_a_2298_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_a_2298_);
lean_dec_ref_known(v___x_2297_, 1);
v___x_2299_ = lean_unbox(v_a_2298_);
lean_dec(v_a_2298_);
if (v___x_2299_ == 0)
{
lean_dec(v_cls_2212_);
lean_dec_ref(v_rhs_2209_);
goto v___jp_2228_;
}
else
{
lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___y_2303_; uint8_t v___y_2304_; 
v___x_2300_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15);
v___x_2301_ = l_Lean_indentExpr(v_rhs_2209_);
v___x_2302_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2302_, 0, v___x_2300_);
lean_ctor_set(v___x_2302_, 1, v___x_2301_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2212_, v___x_2302_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
v___y_2303_ = _res.v0;
v___y_2304_ = _res.v1;
}
if (v___y_2304_ == 0)
{
lean_dec(v___y_2303_);
goto v___jp_2228_;
}
else
{
uint8_t v_tag_2305_; 
v_tag_2305_ = 1;
struct lean_results_1 _res = {v___y_2303_, v_tag_2305_};
return _res;
}
}
}
else
{
lean_object* v_a_2306_; uint8_t v_tag_2307_; 
lean_dec(v_cls_2212_);
lean_dec_ref(v_rhs_2209_);
v_a_2306_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_a_2306_);
lean_dec_ref_known(v___x_2297_, 1);
v_tag_2307_ = 1;
struct lean_results_1 _res = {v_a_2306_, v_tag_2307_};
return _res;
}
}
}
else
{
lean_object* v_toCold_2308_; lean_object* v_inheritedTraceOptions_2309_; lean_object* v___x_2310_; 
lean_dec(v___x_2234_);
lean_dec_ref(v_P_2213_);
lean_dec_ref(v_rhs_2209_);
v_toCold_2308_ = lean_ctor_get(v___y_2222_, 0);
v_inheritedTraceOptions_2309_ = lean_ctor_get(v_toCold_2308_, 11);
lean_inc(v___y_2223_);
lean_inc_ref(v___y_2222_);
lean_inc(v___y_2221_);
lean_inc_ref(v___y_2220_);
lean_inc(v___y_2219_);
lean_inc_ref(v___y_2218_);
lean_inc(v___y_2217_);
lean_inc_ref(v___y_2216_);
lean_inc(v___y_2215_);
lean_inc_ref(v_inheritedTraceOptions_2309_);
v___x_2310_ = lean_apply_11(v___f_2211_, v_inheritedTraceOptions_2309_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, lean_box(0));
if (lean_ptr_tag(v___x_2310_) == 0)
{
lean_object* v_a_2311_; uint8_t v___x_2312_; 
v_a_2311_ = lean_ctor_get(v___x_2310_, 0);
lean_inc(v_a_2311_);
lean_dec_ref_known(v___x_2310_, 1);
v___x_2312_ = lean_unbox(v_a_2311_);
lean_dec(v_a_2311_);
if (v___x_2312_ == 0)
{
lean_dec(v_cls_2212_);
lean_dec_ref(v_lhs_2208_);
goto v___jp_2231_;
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___y_2316_; uint8_t v___y_2317_; 
v___x_2313_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15);
v___x_2314_ = l_Lean_indentExpr(v_lhs_2208_);
v___x_2315_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2313_);
lean_ctor_set(v___x_2315_, 1, v___x_2314_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2212_, v___x_2315_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
v___y_2316_ = _res.v0;
v___y_2317_ = _res.v1;
}
if (v___y_2317_ == 0)
{
lean_dec(v___y_2316_);
goto v___jp_2231_;
}
else
{
uint8_t v_tag_2318_; 
v_tag_2318_ = 1;
struct lean_results_1 _res = {v___y_2316_, v_tag_2318_};
return _res;
}
}
}
else
{
lean_object* v_a_2319_; uint8_t v_tag_2320_; 
lean_dec(v_cls_2212_);
lean_dec_ref(v_lhs_2208_);
v_a_2319_ = lean_ctor_get(v___x_2310_, 0);
lean_inc(v_a_2319_);
lean_dec_ref_known(v___x_2310_, 1);
v_tag_2320_ = 1;
struct lean_results_1 _res = {v_a_2319_, v_tag_2320_};
return _res;
}
}
v___jp_2225_:
{
lean_object* v___x_2226_; uint8_t v_tag_2227_; 
v___x_2226_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2226_, 0, v___x_2210_);
lean_ctor_set_uint8(v___x_2226_, 1, v___x_2210_);
v_tag_2227_ = 0;
struct lean_results_1 _res = {v___x_2226_, v_tag_2227_};
return _res;
}
v___jp_2228_:
{
lean_object* v___x_2229_; uint8_t v_tag_2230_; 
v___x_2229_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2229_, 0, v___x_2210_);
lean_ctor_set_uint8(v___x_2229_, 1, v___x_2210_);
v_tag_2230_ = 0;
struct lean_results_1 _res = {v___x_2229_, v_tag_2230_};
return _res;
}
v___jp_2231_:
{
lean_object* v___x_2232_; uint8_t v_tag_2233_; 
v___x_2232_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2232_, 0, v___x_2210_);
lean_ctor_set_uint8(v___x_2232_, 1, v___x_2210_);
v_tag_2233_ = 0;
struct lean_results_1 _res = {v___x_2232_, v_tag_2233_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__7___boxed(lean_object** _args){
lean_object* v_lhs_2321_ = _args[0];
lean_object* v_rhs_2322_ = _args[1];
lean_object* v___x_2323_ = _args[2];
lean_object* v___f_2324_ = _args[3];
lean_object* v_cls_2325_ = _args[4];
lean_object* v_P_2326_ = _args[5];
lean_object* v_____r_2327_ = _args[6];
lean_object* v___y_2328_ = _args[7];
lean_object* v___y_2329_ = _args[8];
lean_object* v___y_2330_ = _args[9];
lean_object* v___y_2331_ = _args[10];
lean_object* v___y_2332_ = _args[11];
lean_object* v___y_2333_ = _args[12];
lean_object* v___y_2334_ = _args[13];
lean_object* v___y_2335_ = _args[14];
lean_object* v___y_2336_ = _args[15];
lean_object* v___y_2337_ = _args[16];
_start:
{
uint8_t v___x_181096__boxed_2338_; lean_object* v_res_2339_; 
v___x_181096__boxed_2338_ = lean_unbox(v___x_2323_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__7(v_lhs_2321_, v_rhs_2322_, v___x_181096__boxed_2338_, v___f_2324_, v_cls_2325_, v_P_2326_, v_____r_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_);
v_res_2339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2339_, 0, _res.v0);
}
lean_dec(v___y_2336_);
lean_dec_ref(v___y_2335_);
lean_dec(v___y_2334_);
lean_dec_ref(v___y_2333_);
lean_dec(v___y_2332_);
lean_dec_ref(v___y_2331_);
lean_dec(v___y_2330_);
lean_dec_ref(v___y_2329_);
lean_dec(v___y_2328_);
return v_res_2339_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__5(lean_object* v_e_2340_){
_start:
{
if (lean_ptr_tag(v_e_2340_) == 0)
{
uint8_t v___x_2341_; 
v___x_2341_ = 2;
return v___x_2341_;
}
else
{
uint8_t v___x_2342_; 
v___x_2342_ = 0;
return v___x_2342_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__5___boxed(lean_object* v_e_2343_){
_start:
{
uint8_t v_res_2344_; lean_object* v_r_2345_; 
v_res_2344_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__5(v_e_2343_);
lean_dec_ref(v_e_2343_);
v_r_2345_ = lean_box(v_res_2344_);
return v_r_2345_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg(lean_object* v_x_2346_){
_start:
{
if (lean_ptr_tag(v_x_2346_) == 0)
{
lean_object* v_a_2348_; uint8_t v_tag_2349_; 
v_a_2348_ = lean_ctor_get(v_x_2346_, 0);
v_tag_2349_ = 1;
lean_inc(v_a_2348_);
struct lean_results_1 _res = {v_a_2348_, v_tag_2349_};
return _res;
}
else
{
lean_object* v_a_2350_; uint8_t v_tag_2351_; 
v_a_2350_ = lean_ctor_get(v_x_2346_, 0);
v_tag_2351_ = 0;
lean_inc(v_a_2350_);
struct lean_results_1 _res = {v_a_2350_, v_tag_2351_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg___boxed(lean_object* v_x_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v_res_2354_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg(v_x_2352_);
v_res_2354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2354_, 0, _res.v0);
}
lean_dec_ref(v_x_2352_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__6(lean_object* v_opts_2355_, lean_object* v_opt_2356_){
_start:
{
lean_object* v_name_2357_; lean_object* v_defValue_2358_; lean_object* v_map_2359_; lean_object* v___x_2360_; 
v_name_2357_ = lean_ctor_get(v_opt_2356_, 0);
v_defValue_2358_ = lean_ctor_get(v_opt_2356_, 1);
v_map_2359_ = lean_ctor_get(v_opts_2355_, 0);
v___x_2360_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2359_, v_name_2357_);
if (!lean_is_scalar(v___x_2360_))
{
lean_object* v_val_2361_; 
v_val_2361_ = lean_ctor_get(v___x_2360_, 0);
lean_inc(v_val_2361_);
lean_dec_ref_known(v___x_2360_, 1);
if (lean_obj_tag(v_val_2361_) == 3)
{
lean_object* v_v_2362_; 
v_v_2362_ = lean_ctor_get(v_val_2361_, 0);
lean_inc(v_v_2362_);
lean_dec_ref_known(v_val_2361_, 1);
return v_v_2362_;
}
else
{
lean_dec(v_val_2361_);
lean_inc(v_defValue_2358_);
return v_defValue_2358_;
}
}
else
{
lean_inc(v_defValue_2358_);
return v_defValue_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__6___boxed(lean_object* v_opts_2363_, lean_object* v_opt_2364_){
_start:
{
lean_object* v_res_2365_; 
v_res_2365_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__6(v_opts_2363_, v_opt_2364_);
lean_dec_ref(v_opt_2364_);
lean_dec_ref(v_opts_2363_);
return v_res_2365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3_spec__4(size_t v_sz_2366_, size_t v_i_2367_, lean_object* v_bs_2368_){
_start:
{
uint8_t v___x_2369_; 
v___x_2369_ = lean_usize_dec_lt(v_i_2367_, v_sz_2366_);
if (v___x_2369_ == 0)
{
return v_bs_2368_;
}
else
{
lean_object* v_v_2370_; lean_object* v_msg_2371_; lean_object* v___x_2372_; lean_object* v_bs_x27_2373_; size_t v___x_2374_; size_t v___x_2375_; lean_object* v___x_2376_; 
v_v_2370_ = lean_array_uget_borrowed(v_bs_2368_, v_i_2367_);
v_msg_2371_ = lean_ctor_get(v_v_2370_, 1);
lean_inc_ref(v_msg_2371_);
v___x_2372_ = lean_unsigned_to_nat(0u);
v_bs_x27_2373_ = lean_array_uset(v_bs_2368_, v_i_2367_, v___x_2372_);
v___x_2374_ = ((size_t)1ULL);
v___x_2375_ = lean_usize_add(v_i_2367_, v___x_2374_);
v___x_2376_ = lean_array_uset(v_bs_x27_2373_, v_i_2367_, v_msg_2371_);
v_i_2367_ = v___x_2375_;
v_bs_2368_ = v___x_2376_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3_spec__4___boxed(lean_object* v_sz_2378_, lean_object* v_i_2379_, lean_object* v_bs_2380_){
_start:
{
size_t v_sz_boxed_2381_; size_t v_i_boxed_2382_; lean_object* v_res_2383_; 
v_sz_boxed_2381_ = lean_unbox_usize(v_sz_2378_);
lean_dec(v_sz_2378_);
v_i_boxed_2382_ = lean_unbox_usize(v_i_2379_);
lean_dec(v_i_2379_);
v_res_2383_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3_spec__4(v_sz_boxed_2381_, v_i_boxed_2382_, v_bs_2380_);
return v_res_2383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___redArg(lean_object* v_oldTraces_2384_, lean_object* v_data_2385_, lean_object* v_ref_2386_, lean_object* v_msg_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_){
_start:
{
lean_object* v_toCold_2393_; lean_object* v_currRecDepth_2394_; lean_object* v_ref_2395_; uint16_t v_optionFlags_2396_; uint8_t v_suppressElabErrors_2397_; uint8_t v_checkDeprecated_2398_; uint8_t v_isRecordingDeps_2399_; lean_object* v_ref_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v_traceState_2403_; lean_object* v_traces_2404_; lean_object* v___x_2405_; size_t v_sz_2406_; size_t v___x_2407_; lean_object* v___x_2408_; lean_object* v_msg_2409_; lean_object* v___y_2410_; uint8_t v___y_2411_; lean_object* v___x_2412_; lean_object* v_traceState_2413_; lean_object* v_env_2414_; lean_object* v_nextMacroScope_2415_; lean_object* v_ngen_2416_; lean_object* v_auxDeclNGen_2417_; lean_object* v_cache_2418_; lean_object* v_recordedDeps_2419_; lean_object* v_messages_2420_; lean_object* v_infoState_2421_; lean_object* v_snapshotTasks_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2443_; 
v_toCold_2393_ = lean_ctor_get(v___y_2390_, 0);
v_currRecDepth_2394_ = lean_ctor_get(v___y_2390_, 1);
v_ref_2395_ = lean_ctor_get(v___y_2390_, 2);
v_optionFlags_2396_ = lean_ctor_get_uint16(v___y_2390_, sizeof(void*)*3);
v_suppressElabErrors_2397_ = lean_ctor_get_uint8(v___y_2390_, sizeof(void*)*3 + 2);
v_checkDeprecated_2398_ = lean_ctor_get_uint8(v___y_2390_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2399_ = lean_ctor_get_uint8(v___y_2390_, sizeof(void*)*3 + 4);
v_ref_2400_ = l_Lean_replaceRef(v_ref_2386_, v_ref_2395_);
lean_inc(v_currRecDepth_2394_);
lean_inc_ref(v_toCold_2393_);
v___x_2401_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2401_, 0, v_toCold_2393_);
lean_ctor_set(v___x_2401_, 1, v_currRecDepth_2394_);
lean_ctor_set(v___x_2401_, 2, v_ref_2400_);
lean_ctor_set_uint16(v___x_2401_, sizeof(void*)*3, v_optionFlags_2396_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*3 + 2, v_suppressElabErrors_2397_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*3 + 3, v_checkDeprecated_2398_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*3 + 4, v_isRecordingDeps_2399_);
v___x_2402_ = lean_st_ref_get(v___y_2391_);
v_traceState_2403_ = lean_ctor_get(v___x_2402_, 4);
lean_inc_ref(v_traceState_2403_);
lean_dec(v___x_2402_);
v_traces_2404_ = lean_ctor_get(v_traceState_2403_, 0);
lean_inc_ref(v_traces_2404_);
lean_dec_ref(v_traceState_2403_);
v___x_2405_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2404_);
lean_dec_ref(v_traces_2404_);
v_sz_2406_ = lean_array_size(v___x_2405_);
v___x_2407_ = ((size_t)0ULL);
v___x_2408_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3_spec__4(v_sz_2406_, v___x_2407_, v___x_2405_);
v_msg_2409_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2409_, 0, v_data_2385_);
lean_ctor_set(v_msg_2409_, 1, v_msg_2387_);
lean_ctor_set(v_msg_2409_, 2, v___x_2408_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(v_msg_2409_, v___y_2388_, v___y_2389_, v___x_2401_, v___y_2391_);
v___y_2410_ = _res.v0;
v___y_2411_ = _res.v1;
}
lean_dec_ref_known(v___x_2401_, 3);
v___x_2412_ = lean_st_ref_take(v___y_2391_);
v_traceState_2413_ = lean_ctor_get(v___x_2412_, 4);
v_env_2414_ = lean_ctor_get(v___x_2412_, 0);
v_nextMacroScope_2415_ = lean_ctor_get(v___x_2412_, 1);
v_ngen_2416_ = lean_ctor_get(v___x_2412_, 2);
v_auxDeclNGen_2417_ = lean_ctor_get(v___x_2412_, 3);
v_cache_2418_ = lean_ctor_get(v___x_2412_, 5);
v_recordedDeps_2419_ = lean_ctor_get(v___x_2412_, 6);
v_messages_2420_ = lean_ctor_get(v___x_2412_, 7);
v_infoState_2421_ = lean_ctor_get(v___x_2412_, 8);
v_snapshotTasks_2422_ = lean_ctor_get(v___x_2412_, 9);
v_isSharedCheck_2443_ = !lean_is_exclusive(v___x_2412_);
if (v_isSharedCheck_2443_ == 0)
{
v___x_2424_ = v___x_2412_;
v_isShared_2425_ = v_isSharedCheck_2443_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_snapshotTasks_2422_);
lean_inc(v_infoState_2421_);
lean_inc(v_messages_2420_);
lean_inc(v_recordedDeps_2419_);
lean_inc(v_cache_2418_);
lean_inc(v_traceState_2413_);
lean_inc(v_auxDeclNGen_2417_);
lean_inc(v_ngen_2416_);
lean_inc(v_nextMacroScope_2415_);
lean_inc(v_env_2414_);
lean_dec(v___x_2412_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2443_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
uint64_t v_tid_2426_; lean_object* v___x_2428_; uint8_t v_isShared_2429_; uint8_t v_isSharedCheck_2441_; 
v_tid_2426_ = lean_ctor_get_uint64(v_traceState_2413_, sizeof(void*)*1);
v_isSharedCheck_2441_ = !lean_is_exclusive(v_traceState_2413_);
if (v_isSharedCheck_2441_ == 0)
{
lean_object* v_unused_2442_; 
v_unused_2442_ = lean_ctor_get(v_traceState_2413_, 0);
lean_dec(v_unused_2442_);
v___x_2428_ = v_traceState_2413_;
v_isShared_2429_ = v_isSharedCheck_2441_;
goto v_resetjp_2427_;
}
else
{
lean_dec(v_traceState_2413_);
v___x_2428_ = lean_box(0);
v_isShared_2429_ = v_isSharedCheck_2441_;
goto v_resetjp_2427_;
}
v_resetjp_2427_:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2434_; 
v___x_2430_ = lean_box(0);
v___x_2431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2431_, 0, v_ref_2386_);
lean_ctor_set(v___x_2431_, 1, v___y_2410_);
v___x_2432_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2384_, v___x_2431_);
if (v_isShared_2429_ == 0)
{
lean_ctor_set(v___x_2428_, 0, v___x_2432_);
v___x_2434_ = v___x_2428_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v___x_2432_);
lean_ctor_set_uint64(v_reuseFailAlloc_2440_, sizeof(void*)*1, v_tid_2426_);
v___x_2434_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
lean_object* v___x_2436_; 
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 4, v___x_2434_);
v___x_2436_ = v___x_2424_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_env_2414_);
lean_ctor_set(v_reuseFailAlloc_2439_, 1, v_nextMacroScope_2415_);
lean_ctor_set(v_reuseFailAlloc_2439_, 2, v_ngen_2416_);
lean_ctor_set(v_reuseFailAlloc_2439_, 3, v_auxDeclNGen_2417_);
lean_ctor_set(v_reuseFailAlloc_2439_, 4, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2439_, 5, v_cache_2418_);
lean_ctor_set(v_reuseFailAlloc_2439_, 6, v_recordedDeps_2419_);
lean_ctor_set(v_reuseFailAlloc_2439_, 7, v_messages_2420_);
lean_ctor_set(v_reuseFailAlloc_2439_, 8, v_infoState_2421_);
lean_ctor_set(v_reuseFailAlloc_2439_, 9, v_snapshotTasks_2422_);
v___x_2436_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
lean_object* v___x_2437_; uint8_t v_tag_2438_; 
v___x_2437_ = lean_st_ref_put(v___y_2391_, v___x_2436_);
v_tag_2438_ = 0;
struct lean_results_1 _res = {v___x_2430_, v_tag_2438_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___redArg___boxed(lean_object* v_oldTraces_2444_, lean_object* v_data_2445_, lean_object* v_ref_2446_, lean_object* v_msg_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_){
_start:
{
lean_object* v_res_2453_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___redArg(v_oldTraces_2444_, v_data_2445_, v_ref_2446_, v_msg_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_);
v_res_2453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2453_, 0, _res.v0);
}
lean_dec(v___y_2451_);
lean_dec_ref(v___y_2450_);
lean_dec(v___y_2449_);
lean_dec_ref(v___y_2448_);
return v_res_2453_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__1(void){
_start:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2455_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__0));
v___x_2456_ = l_Lean_stringToMessageData(v___x_2455_);
return v___x_2456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3(lean_object* v_cls_2457_, uint8_t v_collapsed_2458_, lean_object* v_tag_2459_, lean_object* v_opts_2460_, uint8_t v_clsEnabled_2461_, lean_object* v_oldTraces_2462_, lean_object* v_msg_2463_, lean_object* v_resStartStop_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_){
_start:
{
lean_object* v_fst_2475_; lean_object* v_snd_2476_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v_data_2480_; lean_object* v_fst_2486_; lean_object* v_snd_2487_; lean_object* v___x_2488_; uint8_t v___x_2489_; lean_object* v___y_2491_; lean_object* v_a_2492_; uint8_t v___y_2507_; double v___y_2540_; 
v_fst_2475_ = lean_ctor_get(v_resStartStop_2464_, 0);
lean_inc(v_fst_2475_);
v_snd_2476_ = lean_ctor_get(v_resStartStop_2464_, 1);
lean_inc(v_snd_2476_);
lean_dec_ref(v_resStartStop_2464_);
v_fst_2486_ = lean_ctor_get(v_snd_2476_, 0);
lean_inc(v_fst_2486_);
v_snd_2487_ = lean_ctor_get(v_snd_2476_, 1);
lean_inc(v_snd_2487_);
lean_dec(v_snd_2476_);
v___x_2488_ = l_Lean_trace_profiler;
v___x_2489_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2(v_opts_2460_, v___x_2488_);
if (v___x_2489_ == 0)
{
v___y_2507_ = v___x_2489_;
goto v___jp_2506_;
}
else
{
lean_object* v___x_2545_; uint8_t v___x_2546_; 
v___x_2545_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2546_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2(v_opts_2460_, v___x_2545_);
if (v___x_2546_ == 0)
{
lean_object* v___x_2547_; lean_object* v___x_2548_; double v___x_2549_; double v___x_2550_; double v___x_2551_; 
v___x_2547_ = l_Lean_trace_profiler_threshold;
v___x_2548_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__6(v_opts_2460_, v___x_2547_);
v___x_2549_ = lean_float_of_nat(v___x_2548_);
lean_dec(v___x_2548_);
v___x_2550_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2551_ = lean_float_div(v___x_2549_, v___x_2550_);
v___y_2540_ = v___x_2551_;
goto v___jp_2539_;
}
else
{
lean_object* v___x_2552_; lean_object* v___x_2553_; double v___x_2554_; 
v___x_2552_ = l_Lean_trace_profiler_threshold;
v___x_2553_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__6(v_opts_2460_, v___x_2552_);
v___x_2554_ = lean_float_of_nat(v___x_2553_);
lean_dec(v___x_2553_);
v___y_2540_ = v___x_2554_;
goto v___jp_2539_;
}
}
v___jp_2477_:
{
lean_object* v___y_2481_; uint8_t v___y_2482_; 
lean_inc(v___y_2478_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___redArg(v_oldTraces_2462_, v_data_2480_, v___y_2478_, v___y_2479_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_);
v___y_2481_ = _res.v0;
v___y_2482_ = _res.v1;
}
if (v___y_2482_ == 0)
{
lean_object* v___y_2483_; uint8_t v___y_2484_; 
lean_dec(v___y_2481_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg(v_fst_2475_);
v___y_2483_ = _res.v0;
v___y_2484_ = _res.v1;
}
lean_dec(v_fst_2475_);
struct lean_results_1 _res = {v___y_2483_, v___y_2484_};
return _res;
}
else
{
uint8_t v_tag_2485_; 
lean_dec(v_fst_2475_);
v_tag_2485_ = 1;
struct lean_results_1 _res = {v___y_2481_, v_tag_2485_};
return _res;
}
}
v___jp_2490_:
{
uint8_t v_result_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; double v___x_2496_; lean_object* v_data_2497_; 
v_result_2493_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__5(v_fst_2475_);
v___x_2494_ = lean_box(v_result_2493_);
v___x_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2494_);
v___x_2496_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2459_);
lean_inc_ref(v___x_2495_);
lean_inc(v_cls_2457_);
v_data_2497_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2497_, 0, v_cls_2457_);
lean_ctor_set(v_data_2497_, 1, v___x_2495_);
lean_ctor_set(v_data_2497_, 2, v_tag_2459_);
lean_ctor_set_float(v_data_2497_, sizeof(void*)*3, v___x_2496_);
lean_ctor_set_float(v_data_2497_, sizeof(void*)*3 + 8, v___x_2496_);
lean_ctor_set_uint8(v_data_2497_, sizeof(void*)*3 + 16, v_collapsed_2458_);
if (v___x_2489_ == 0)
{
lean_dec_ref_known(v___x_2495_, 1);
lean_dec(v_snd_2487_);
lean_dec(v_fst_2486_);
lean_dec_ref(v_tag_2459_);
lean_dec(v_cls_2457_);
v___y_2478_ = v___y_2491_;
v___y_2479_ = v_a_2492_;
v_data_2480_ = v_data_2497_;
goto v___jp_2477_;
}
else
{
lean_object* v_data_2498_; double v___x_2499_; double v___x_2500_; 
lean_dec_ref_known(v_data_2497_, 3);
v_data_2498_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2498_, 0, v_cls_2457_);
lean_ctor_set(v_data_2498_, 1, v___x_2495_);
lean_ctor_set(v_data_2498_, 2, v_tag_2459_);
v___x_2499_ = lean_unbox_float(v_fst_2486_);
lean_dec(v_fst_2486_);
lean_ctor_set_float(v_data_2498_, sizeof(void*)*3, v___x_2499_);
v___x_2500_ = lean_unbox_float(v_snd_2487_);
lean_dec(v_snd_2487_);
lean_ctor_set_float(v_data_2498_, sizeof(void*)*3 + 8, v___x_2500_);
lean_ctor_set_uint8(v_data_2498_, sizeof(void*)*3 + 16, v_collapsed_2458_);
v___y_2478_ = v___y_2491_;
v___y_2479_ = v_a_2492_;
v_data_2480_ = v_data_2498_;
goto v___jp_2477_;
}
}
v___jp_2501_:
{
lean_object* v_ref_2502_; lean_object* v___x_2503_; 
v_ref_2502_ = lean_ctor_get(v___y_2472_, 2);
lean_inc(v___y_2473_);
lean_inc_ref(v___y_2472_);
lean_inc(v___y_2471_);
lean_inc_ref(v___y_2470_);
lean_inc(v___y_2469_);
lean_inc_ref(v___y_2468_);
lean_inc(v___y_2467_);
lean_inc_ref(v___y_2466_);
lean_inc(v___y_2465_);
lean_inc(v_fst_2475_);
v___x_2503_ = lean_apply_11(v_msg_2463_, v_fst_2475_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, lean_box(0));
if (lean_ptr_tag(v___x_2503_) == 0)
{
lean_object* v_a_2504_; 
v_a_2504_ = lean_ctor_get(v___x_2503_, 0);
lean_inc(v_a_2504_);
lean_dec_ref_known(v___x_2503_, 1);
v___y_2491_ = v_ref_2502_;
v_a_2492_ = v_a_2504_;
goto v___jp_2490_;
}
else
{
lean_object* v___x_2505_; 
lean_dec_ref_known(v___x_2503_, 1);
v___x_2505_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___closed__1);
v___y_2491_ = v_ref_2502_;
v_a_2492_ = v___x_2505_;
goto v___jp_2490_;
}
}
v___jp_2506_:
{
if (v_clsEnabled_2461_ == 0)
{
if (v___y_2507_ == 0)
{
lean_object* v___x_2508_; lean_object* v_traceState_2509_; lean_object* v_env_2510_; lean_object* v_nextMacroScope_2511_; lean_object* v_ngen_2512_; lean_object* v_auxDeclNGen_2513_; lean_object* v_cache_2514_; lean_object* v_recordedDeps_2515_; lean_object* v_messages_2516_; lean_object* v_infoState_2517_; lean_object* v_snapshotTasks_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2538_; 
lean_dec(v_snd_2487_);
lean_dec(v_fst_2486_);
lean_dec_ref(v_msg_2463_);
lean_dec_ref(v_tag_2459_);
lean_dec(v_cls_2457_);
v___x_2508_ = lean_st_ref_take(v___y_2473_);
v_traceState_2509_ = lean_ctor_get(v___x_2508_, 4);
v_env_2510_ = lean_ctor_get(v___x_2508_, 0);
v_nextMacroScope_2511_ = lean_ctor_get(v___x_2508_, 1);
v_ngen_2512_ = lean_ctor_get(v___x_2508_, 2);
v_auxDeclNGen_2513_ = lean_ctor_get(v___x_2508_, 3);
v_cache_2514_ = lean_ctor_get(v___x_2508_, 5);
v_recordedDeps_2515_ = lean_ctor_get(v___x_2508_, 6);
v_messages_2516_ = lean_ctor_get(v___x_2508_, 7);
v_infoState_2517_ = lean_ctor_get(v___x_2508_, 8);
v_snapshotTasks_2518_ = lean_ctor_get(v___x_2508_, 9);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2508_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2520_ = v___x_2508_;
v_isShared_2521_ = v_isSharedCheck_2538_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_snapshotTasks_2518_);
lean_inc(v_infoState_2517_);
lean_inc(v_messages_2516_);
lean_inc(v_recordedDeps_2515_);
lean_inc(v_cache_2514_);
lean_inc(v_traceState_2509_);
lean_inc(v_auxDeclNGen_2513_);
lean_inc(v_ngen_2512_);
lean_inc(v_nextMacroScope_2511_);
lean_inc(v_env_2510_);
lean_dec(v___x_2508_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2538_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
uint64_t v_tid_2522_; lean_object* v_traces_2523_; lean_object* v___x_2525_; uint8_t v_isShared_2526_; uint8_t v_isSharedCheck_2537_; 
v_tid_2522_ = lean_ctor_get_uint64(v_traceState_2509_, sizeof(void*)*1);
v_traces_2523_ = lean_ctor_get(v_traceState_2509_, 0);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_traceState_2509_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2525_ = v_traceState_2509_;
v_isShared_2526_ = v_isSharedCheck_2537_;
goto v_resetjp_2524_;
}
else
{
lean_inc(v_traces_2523_);
lean_dec(v_traceState_2509_);
v___x_2525_ = lean_box(0);
v_isShared_2526_ = v_isSharedCheck_2537_;
goto v_resetjp_2524_;
}
v_resetjp_2524_:
{
lean_object* v___x_2527_; lean_object* v___x_2529_; 
v___x_2527_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2462_, v_traces_2523_);
lean_dec_ref(v_traces_2523_);
if (v_isShared_2526_ == 0)
{
lean_ctor_set(v___x_2525_, 0, v___x_2527_);
v___x_2529_ = v___x_2525_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v___x_2527_);
lean_ctor_set_uint64(v_reuseFailAlloc_2536_, sizeof(void*)*1, v_tid_2522_);
v___x_2529_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
lean_object* v___x_2531_; 
if (v_isShared_2521_ == 0)
{
lean_ctor_set(v___x_2520_, 4, v___x_2529_);
v___x_2531_ = v___x_2520_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_env_2510_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_nextMacroScope_2511_);
lean_ctor_set(v_reuseFailAlloc_2535_, 2, v_ngen_2512_);
lean_ctor_set(v_reuseFailAlloc_2535_, 3, v_auxDeclNGen_2513_);
lean_ctor_set(v_reuseFailAlloc_2535_, 4, v___x_2529_);
lean_ctor_set(v_reuseFailAlloc_2535_, 5, v_cache_2514_);
lean_ctor_set(v_reuseFailAlloc_2535_, 6, v_recordedDeps_2515_);
lean_ctor_set(v_reuseFailAlloc_2535_, 7, v_messages_2516_);
lean_ctor_set(v_reuseFailAlloc_2535_, 8, v_infoState_2517_);
lean_ctor_set(v_reuseFailAlloc_2535_, 9, v_snapshotTasks_2518_);
v___x_2531_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
lean_object* v___x_2532_; lean_object* v___y_2533_; uint8_t v___y_2534_; 
v___x_2532_ = lean_st_ref_put(v___y_2473_, v___x_2531_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg(v_fst_2475_);
v___y_2533_ = _res.v0;
v___y_2534_ = _res.v1;
}
lean_dec(v_fst_2475_);
struct lean_results_1 _res = {v___y_2533_, v___y_2534_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2501_;
}
}
else
{
goto v___jp_2501_;
}
}
v___jp_2539_:
{
double v___x_2541_; double v___x_2542_; double v___x_2543_; uint8_t v___x_2544_; 
v___x_2541_ = lean_unbox_float(v_snd_2487_);
v___x_2542_ = lean_unbox_float(v_fst_2486_);
v___x_2543_ = lean_float_sub(v___x_2541_, v___x_2542_);
v___x_2544_ = lean_float_decLt(v___y_2540_, v___x_2543_);
v___y_2507_ = v___x_2544_;
goto v___jp_2506_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3___boxed(lean_object** _args){
lean_object* v_cls_2555_ = _args[0];
lean_object* v_collapsed_2556_ = _args[1];
lean_object* v_tag_2557_ = _args[2];
lean_object* v_opts_2558_ = _args[3];
lean_object* v_clsEnabled_2559_ = _args[4];
lean_object* v_oldTraces_2560_ = _args[5];
lean_object* v_msg_2561_ = _args[6];
lean_object* v_resStartStop_2562_ = _args[7];
lean_object* v___y_2563_ = _args[8];
lean_object* v___y_2564_ = _args[9];
lean_object* v___y_2565_ = _args[10];
lean_object* v___y_2566_ = _args[11];
lean_object* v___y_2567_ = _args[12];
lean_object* v___y_2568_ = _args[13];
lean_object* v___y_2569_ = _args[14];
lean_object* v___y_2570_ = _args[15];
lean_object* v___y_2571_ = _args[16];
lean_object* v___y_2572_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_2573_; uint8_t v_clsEnabled_boxed_2574_; lean_object* v_res_2575_; 
v_collapsed_boxed_2573_ = lean_unbox(v_collapsed_2556_);
v_clsEnabled_boxed_2574_ = lean_unbox(v_clsEnabled_2559_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3(v_cls_2555_, v_collapsed_boxed_2573_, v_tag_2557_, v_opts_2558_, v_clsEnabled_boxed_2574_, v_oldTraces_2560_, v_msg_2561_, v_resStartStop_2562_, v___y_2563_, v___y_2564_, v___y_2565_, v___y_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_);
v_res_2575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2575_, 0, _res.v0);
}
lean_dec(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec(v___y_2569_);
lean_dec_ref(v___y_2568_);
lean_dec(v___y_2567_);
lean_dec_ref(v___y_2566_);
lean_dec(v___y_2565_);
lean_dec_ref(v___y_2564_);
lean_dec(v___y_2563_);
lean_dec_ref(v_opts_2558_);
return v_res_2575_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2(void){
_start:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2579_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__1));
v___x_2580_ = l_Lean_stringToMessageData(v___x_2579_);
return v___x_2580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing(lean_object* v_P_2582_, lean_object* v_lhs_2583_, lean_object* v_rhs_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_){
_start:
{
uint8_t v___y_2596_; lean_object* v___y_2606_; lean_object* v___y_2607_; lean_object* v___y_2608_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v_toCold_2619_; lean_object* v_options_2620_; lean_object* v_inheritedTraceOptions_2621_; uint8_t v_hasTrace_2622_; lean_object* v_cls_2623_; lean_object* v___f_2624_; lean_object* v___y_2626_; lean_object* v___y_2627_; lean_object* v___y_2628_; lean_object* v___y_2629_; lean_object* v___y_2630_; lean_object* v___y_2631_; lean_object* v___y_2632_; lean_object* v___y_2633_; lean_object* v___y_2634_; uint8_t v_____do__lift_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; 
v_toCold_2619_ = lean_ctor_get(v_a_2592_, 0);
v_options_2620_ = lean_ctor_get(v_toCold_2619_, 2);
v_inheritedTraceOptions_2621_ = lean_ctor_get(v_toCold_2619_, 11);
v_hasTrace_2622_ = lean_ctor_get_uint8(v_options_2620_, sizeof(void*)*1);
v_cls_2623_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3));
v___f_2624_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__0));
if (v_hasTrace_2622_ == 0)
{
lean_object* v___y_2722_; uint8_t v___y_2723_; uint8_t v___x_2724_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_2623_, v_inheritedTraceOptions_2621_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___y_2722_ = _res.v0;
v___y_2723_ = _res.v1;
}
v___x_2724_ = lean_unbox(v___y_2722_);
lean_dec(v___y_2722_);
v_____do__lift_2705_ = v___x_2724_;
v___y_2706_ = v_a_2585_;
v___y_2707_ = v_a_2586_;
v___y_2708_ = v_a_2587_;
v___y_2709_ = v_a_2588_;
v___y_2710_ = v_a_2589_;
v___y_2711_ = v_a_2590_;
v___y_2712_ = v_a_2591_;
v___y_2713_ = v_a_2592_;
v___y_2714_ = v_a_2593_;
goto v___jp_2704_;
}
else
{
lean_object* v___f_2725_; uint8_t v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; uint8_t v___x_2729_; lean_object* v___y_2731_; lean_object* v___y_2732_; lean_object* v_a_2733_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v_a_2746_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v_a_2764_; lean_object* v___y_2778_; lean_object* v___y_2779_; lean_object* v_a_2780_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2785_; 
v___f_2725_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__3));
v___x_2726_ = 0;
v___x_2727_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__0));
v___x_2728_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6);
v___x_2729_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2621_, v_options_2620_, v___x_2728_);
if (v___x_2729_ == 0)
{
lean_object* v___x_2826_; uint8_t v___x_2827_; 
v___x_2826_ = l_Lean_trace_profiler;
v___x_2827_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2(v_options_2620_, v___x_2826_);
if (v___x_2827_ == 0)
{
lean_object* v___y_2828_; uint8_t v___y_2829_; uint8_t v___x_2830_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_2623_, v_inheritedTraceOptions_2621_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___y_2828_ = _res.v0;
v___y_2829_ = _res.v1;
}
v___x_2830_ = lean_unbox(v___y_2828_);
lean_dec(v___y_2828_);
v_____do__lift_2705_ = v___x_2830_;
v___y_2706_ = v_a_2585_;
v___y_2707_ = v_a_2586_;
v___y_2708_ = v_a_2587_;
v___y_2709_ = v_a_2588_;
v___y_2710_ = v_a_2589_;
v___y_2711_ = v_a_2590_;
v___y_2712_ = v_a_2591_;
v___y_2713_ = v_a_2592_;
v___y_2714_ = v_a_2593_;
goto v___jp_2704_;
}
else
{
goto v___jp_2795_;
}
}
else
{
goto v___jp_2795_;
}
v___jp_2730_:
{
lean_object* v___x_2734_; double v___x_2735_; double v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; 
v___x_2734_ = lean_io_get_num_heartbeats();
v___x_2735_ = lean_float_of_nat(v___y_2731_);
lean_dec(v___y_2731_);
v___x_2736_ = lean_float_of_nat(v___x_2734_);
lean_dec(v___x_2734_);
v___x_2737_ = lean_box_float(v___x_2735_);
v___x_2738_ = lean_box_float(v___x_2736_);
v___x_2739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2737_);
lean_ctor_set(v___x_2739_, 1, v___x_2738_);
v___x_2740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2740_, 0, v_a_2733_);
lean_ctor_set(v___x_2740_, 1, v___x_2739_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3(v_cls_2623_, v___x_2726_, v___x_2727_, v_options_2620_, v___x_2729_, v___y_2732_, v___f_2725_, v___x_2740_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
}
v___jp_2743_:
{
lean_object* v___x_2747_; 
v___x_2747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2747_, 0, v_a_2746_);
v___y_2731_ = v___y_2744_;
v___y_2732_ = v___y_2745_;
v_a_2733_ = v___x_2747_;
goto v___jp_2730_;
}
v___jp_2748_:
{
if (lean_ptr_tag(v___y_2751_) == 0)
{
lean_object* v_a_2752_; lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2759_; 
v_a_2752_ = lean_ctor_get(v___y_2751_, 0);
v_isSharedCheck_2759_ = !lean_is_exclusive(v___y_2751_);
if (v_isSharedCheck_2759_ == 0)
{
v___x_2754_ = v___y_2751_;
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
else
{
lean_inc(v_a_2752_);
lean_dec(v___y_2751_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v___x_2757_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set_tag(v___x_2754_, 1);
v___x_2757_ = v___x_2754_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v_a_2752_);
v___x_2757_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
v___y_2731_ = v___y_2749_;
v___y_2732_ = v___y_2750_;
v_a_2733_ = v___x_2757_;
goto v___jp_2730_;
}
}
}
else
{
lean_object* v_a_2760_; 
v_a_2760_ = lean_ctor_get(v___y_2751_, 0);
lean_inc(v_a_2760_);
lean_dec_ref_known(v___y_2751_, 1);
v___y_2744_ = v___y_2749_;
v___y_2745_ = v___y_2750_;
v_a_2746_ = v_a_2760_;
goto v___jp_2743_;
}
}
v___jp_2761_:
{
lean_object* v___x_2765_; double v___x_2766_; double v___x_2767_; double v___x_2768_; double v___x_2769_; double v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2765_ = lean_io_mono_nanos_now();
v___x_2766_ = lean_float_of_nat(v___y_2762_);
lean_dec(v___y_2762_);
v___x_2767_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2768_ = lean_float_div(v___x_2766_, v___x_2767_);
v___x_2769_ = lean_float_of_nat(v___x_2765_);
lean_dec(v___x_2765_);
v___x_2770_ = lean_float_div(v___x_2769_, v___x_2767_);
v___x_2771_ = lean_box_float(v___x_2768_);
v___x_2772_ = lean_box_float(v___x_2770_);
v___x_2773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2773_, 0, v___x_2771_);
lean_ctor_set(v___x_2773_, 1, v___x_2772_);
v___x_2774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2774_, 0, v_a_2764_);
lean_ctor_set(v___x_2774_, 1, v___x_2773_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3(v_cls_2623_, v___x_2726_, v___x_2727_, v_options_2620_, v___x_2729_, v___y_2763_, v___f_2725_, v___x_2774_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
}
v___jp_2777_:
{
lean_object* v___x_2781_; 
v___x_2781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2781_, 0, v_a_2780_);
v___y_2762_ = v___y_2778_;
v___y_2763_ = v___y_2779_;
v_a_2764_ = v___x_2781_;
goto v___jp_2761_;
}
v___jp_2782_:
{
if (lean_ptr_tag(v___y_2785_) == 0)
{
lean_object* v_a_2786_; lean_object* v___x_2788_; uint8_t v_isShared_2789_; uint8_t v_isSharedCheck_2793_; 
v_a_2786_ = lean_ctor_get(v___y_2785_, 0);
v_isSharedCheck_2793_ = !lean_is_exclusive(v___y_2785_);
if (v_isSharedCheck_2793_ == 0)
{
v___x_2788_ = v___y_2785_;
v_isShared_2789_ = v_isSharedCheck_2793_;
goto v_resetjp_2787_;
}
else
{
lean_inc(v_a_2786_);
lean_dec(v___y_2785_);
v___x_2788_ = lean_box(0);
v_isShared_2789_ = v_isSharedCheck_2793_;
goto v_resetjp_2787_;
}
v_resetjp_2787_:
{
lean_object* v___x_2791_; 
if (v_isShared_2789_ == 0)
{
lean_ctor_set_tag(v___x_2788_, 1);
v___x_2791_ = v___x_2788_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2792_; 
v_reuseFailAlloc_2792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2792_, 0, v_a_2786_);
v___x_2791_ = v_reuseFailAlloc_2792_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
v___y_2762_ = v___y_2783_;
v___y_2763_ = v___y_2784_;
v_a_2764_ = v___x_2791_;
goto v___jp_2761_;
}
}
}
else
{
lean_object* v_a_2794_; 
v_a_2794_ = lean_ctor_get(v___y_2785_, 0);
lean_inc(v_a_2794_);
lean_dec_ref_known(v___y_2785_, 1);
v___y_2778_ = v___y_2783_;
v___y_2779_ = v___y_2784_;
v_a_2780_ = v_a_2794_;
goto v___jp_2777_;
}
}
v___jp_2795_:
{
lean_object* v___y_2796_; uint8_t v___y_2797_; lean_object* v___x_2798_; uint8_t v___x_2799_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__1___redArg(v_a_2593_);
v___y_2796_ = _res.v0;
v___y_2797_ = _res.v1;
}
v___x_2798_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2799_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__2(v_options_2620_, v___x_2798_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; lean_object* v___y_2801_; uint8_t v___y_2802_; uint8_t v___x_2803_; 
v___x_2800_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_2623_, v_inheritedTraceOptions_2621_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___y_2801_ = _res.v0;
v___y_2802_ = _res.v1;
}
v___x_2803_ = lean_unbox(v___y_2801_);
lean_dec(v___y_2801_);
if (v___x_2803_ == 0)
{
lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2804_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__7(v_lhs_2583_, v_rhs_2584_, v___x_2799_, v___f_2624_, v_cls_2623_, v_P_2582_, v___x_2804_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___x_2805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2805_, 0, _res.v0);
}
v___y_2783_ = v___x_2800_;
v___y_2784_ = v___y_2796_;
v___y_2785_ = v___x_2805_;
goto v___jp_2782_;
}
else
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___y_2810_; uint8_t v___y_2811_; 
v___x_2806_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2);
lean_inc_ref(v_rhs_2584_);
lean_inc_ref(v_lhs_2583_);
lean_inc_ref(v_P_2582_);
v___x_2807_ = l_Lean_mkAppB(v_P_2582_, v_lhs_2583_, v_rhs_2584_);
v___x_2808_ = l_Lean_indentExpr(v___x_2807_);
v___x_2809_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2806_);
lean_ctor_set(v___x_2809_, 1, v___x_2808_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2623_, v___x_2809_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___y_2810_ = _res.v0;
v___y_2811_ = _res.v1;
}
if (v___y_2811_ == 0)
{
lean_object* v___x_2812_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__7(v_lhs_2583_, v_rhs_2584_, v___x_2799_, v___f_2624_, v_cls_2623_, v_P_2582_, v___y_2810_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___x_2812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2812_, 0, _res.v0);
}
v___y_2783_ = v___x_2800_;
v___y_2784_ = v___y_2796_;
v___y_2785_ = v___x_2812_;
goto v___jp_2782_;
}
else
{
lean_dec_ref(v_rhs_2584_);
lean_dec_ref(v_lhs_2583_);
lean_dec_ref(v_P_2582_);
v___y_2778_ = v___x_2800_;
v___y_2779_ = v___y_2796_;
v_a_2780_ = v___y_2810_;
goto v___jp_2777_;
}
}
}
else
{
lean_object* v___x_2813_; lean_object* v___y_2814_; uint8_t v___y_2815_; uint8_t v___x_2816_; 
v___x_2813_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_2623_, v_inheritedTraceOptions_2621_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___y_2814_ = _res.v0;
v___y_2815_ = _res.v1;
}
v___x_2816_ = lean_unbox(v___y_2814_);
lean_dec(v___y_2814_);
if (v___x_2816_ == 0)
{
lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2817_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6(v_lhs_2583_, v_rhs_2584_, v___f_2624_, v_cls_2623_, v_P_2582_, v___x_2817_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___x_2818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2818_, 0, _res.v0);
}
v___y_2749_ = v___x_2813_;
v___y_2750_ = v___y_2796_;
v___y_2751_ = v___x_2818_;
goto v___jp_2748_;
}
else
{
lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___y_2823_; uint8_t v___y_2824_; 
v___x_2819_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2);
lean_inc_ref(v_rhs_2584_);
lean_inc_ref(v_lhs_2583_);
lean_inc_ref(v_P_2582_);
v___x_2820_ = l_Lean_mkAppB(v_P_2582_, v_lhs_2583_, v_rhs_2584_);
v___x_2821_ = l_Lean_indentExpr(v___x_2820_);
v___x_2822_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2822_, 0, v___x_2819_);
lean_ctor_set(v___x_2822_, 1, v___x_2821_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2623_, v___x_2822_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___y_2823_ = _res.v0;
v___y_2824_ = _res.v1;
}
if (v___y_2824_ == 0)
{
lean_object* v___x_2825_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6(v_lhs_2583_, v_rhs_2584_, v___f_2624_, v_cls_2623_, v_P_2582_, v___y_2823_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
v___x_2825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2825_, 0, _res.v0);
}
v___y_2749_ = v___x_2813_;
v___y_2750_ = v___y_2796_;
v___y_2751_ = v___x_2825_;
goto v___jp_2748_;
}
else
{
lean_dec_ref(v_rhs_2584_);
lean_dec_ref(v_lhs_2583_);
lean_dec_ref(v_P_2582_);
v___y_2744_ = v___x_2813_;
v___y_2745_ = v___y_2796_;
v_a_2746_ = v___y_2823_;
goto v___jp_2743_;
}
}
}
}
}
v___jp_2595_:
{
lean_object* v___x_2597_; uint8_t v_tag_2598_; 
v___x_2597_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2597_, 0, v___y_2596_);
lean_ctor_set_uint8(v___x_2597_, 1, v___y_2596_);
v_tag_2598_ = 0;
struct lean_results_1 _res = {v___x_2597_, v_tag_2598_};
return _res;
}
v___jp_2599_:
{
lean_object* v___x_2600_; uint8_t v_tag_2601_; 
v___x_2600_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0));
v_tag_2601_ = 0;
struct lean_results_1 _res = {v___x_2600_, v_tag_2601_};
return _res;
}
v___jp_2602_:
{
lean_object* v___x_2603_; uint8_t v_tag_2604_; 
v___x_2603_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0));
v_tag_2604_ = 0;
struct lean_results_1 _res = {v___x_2603_, v_tag_2604_};
return _res;
}
v___jp_2605_:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; 
v___x_2614_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__8);
v___x_2615_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__9));
v___x_2616_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2616_, 0, v___y_2607_);
lean_ctor_set(v___x_2616_, 1, v___x_2614_);
lean_ctor_set(v___x_2616_, 2, v___x_2615_);
return l_Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_run_x27___redArg(v___y_2606_, v___x_2616_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_);
}
v___jp_2625_:
{
lean_object* v___x_2635_; 
v___x_2635_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(v_lhs_2583_);
if (lean_obj_tag(v___x_2635_) == 1)
{
lean_object* v_val_2636_; lean_object* v___x_2637_; 
v_val_2636_ = lean_ctor_get(v___x_2635_, 0);
lean_inc(v_val_2636_);
lean_dec_ref_known(v___x_2635_, 1);
v___x_2637_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_ofApp2_x3f(v_rhs_2584_);
if (lean_obj_tag(v___x_2637_) == 1)
{
lean_object* v_val_2638_; uint8_t v___x_2639_; 
v_val_2638_ = lean_ctor_get(v___x_2637_, 0);
lean_inc(v_val_2638_);
lean_dec_ref_known(v___x_2637_, 1);
v___x_2639_ = lean_expr_eqv(v_val_2636_, v_val_2638_);
if (v___x_2639_ == 0)
{
lean_object* v_toCold_2640_; lean_object* v_inheritedTraceOptions_2641_; lean_object* v___y_2642_; uint8_t v___y_2643_; uint8_t v___x_2644_; 
lean_dec_ref(v_P_2582_);
v_toCold_2640_ = lean_ctor_get(v___y_2633_, 0);
v_inheritedTraceOptions_2641_ = lean_ctor_get(v_toCold_2640_, 11);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_2623_, v_inheritedTraceOptions_2641_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2642_ = _res.v0;
v___y_2643_ = _res.v1;
}
v___x_2644_ = lean_unbox(v___y_2642_);
lean_dec(v___y_2642_);
if (v___x_2644_ == 0)
{
lean_dec(v_val_2638_);
lean_dec(v_val_2636_);
lean_dec_ref(v_rhs_2584_);
lean_dec_ref(v_lhs_2583_);
v___y_2596_ = v___x_2639_;
goto v___jp_2595_;
}
else
{
lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___y_2661_; uint8_t v___y_2662_; 
v___x_2645_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__2);
v___x_2646_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2636_);
v___x_2647_ = l_Lean_MessageData_ofExpr(v___x_2646_);
v___x_2648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2645_);
lean_ctor_set(v___x_2648_, 1, v___x_2647_);
v___x_2649_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__4);
v___x_2650_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2650_, 0, v___x_2648_);
lean_ctor_set(v___x_2650_, 1, v___x_2649_);
v___x_2651_ = l_Lean_indentExpr(v_lhs_2583_);
v___x_2652_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2650_);
lean_ctor_set(v___x_2652_, 1, v___x_2651_);
v___x_2653_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__6);
v___x_2654_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2654_, 0, v___x_2652_);
lean_ctor_set(v___x_2654_, 1, v___x_2653_);
v___x_2655_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2638_);
v___x_2656_ = l_Lean_MessageData_ofExpr(v___x_2655_);
v___x_2657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2657_, 0, v___x_2654_);
lean_ctor_set(v___x_2657_, 1, v___x_2656_);
v___x_2658_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2658_, 0, v___x_2657_);
lean_ctor_set(v___x_2658_, 1, v___x_2649_);
v___x_2659_ = l_Lean_indentExpr(v_rhs_2584_);
v___x_2660_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2660_, 0, v___x_2658_);
lean_ctor_set(v___x_2660_, 1, v___x_2659_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2623_, v___x_2660_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2661_ = _res.v0;
v___y_2662_ = _res.v1;
}
if (v___y_2662_ == 0)
{
lean_dec(v___y_2661_);
v___y_2596_ = v___x_2639_;
goto v___jp_2595_;
}
else
{
uint8_t v_tag_2663_; 
v_tag_2663_ = 1;
struct lean_results_1 _res = {v___y_2661_, v_tag_2663_};
return _res;
}
}
}
else
{
lean_object* v_toCold_2664_; lean_object* v_options_2665_; lean_object* v_inheritedTraceOptions_2666_; uint8_t v_hasTrace_2667_; uint8_t v___x_2668_; lean_object* v___x_2669_; lean_object* v___f_2670_; 
lean_dec(v_val_2638_);
v_toCold_2664_ = lean_ctor_get(v___y_2633_, 0);
v_options_2665_ = lean_ctor_get(v_toCold_2664_, 2);
v_inheritedTraceOptions_2666_ = lean_ctor_get(v_toCold_2664_, 11);
v_hasTrace_2667_ = lean_ctor_get_uint8(v_options_2665_, sizeof(void*)*1);
v___x_2668_ = 0;
v___x_2669_ = lean_box(v___x_2668_);
lean_inc(v_val_2636_);
v___f_2670_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__2___boxed), 13, 5);
lean_closure_set(v___f_2670_, 0, v_val_2636_);
lean_closure_set(v___f_2670_, 1, v_lhs_2583_);
lean_closure_set(v___f_2670_, 2, v_rhs_2584_);
lean_closure_set(v___f_2670_, 3, v_P_2582_);
lean_closure_set(v___f_2670_, 4, v___x_2669_);
if (v_hasTrace_2667_ == 0)
{
v___y_2606_ = v___f_2670_;
v___y_2607_ = v_val_2636_;
v___y_2608_ = v___y_2629_;
v___y_2609_ = v___y_2630_;
v___y_2610_ = v___y_2631_;
v___y_2611_ = v___y_2632_;
v___y_2612_ = v___y_2633_;
v___y_2613_ = v___y_2634_;
goto v___jp_2605_;
}
else
{
lean_object* v___x_2671_; uint8_t v___x_2672_; 
v___x_2671_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6);
v___x_2672_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2666_, v_options_2665_, v___x_2671_);
if (v___x_2672_ == 0)
{
v___y_2606_ = v___f_2670_;
v___y_2607_ = v_val_2636_;
v___y_2608_ = v___y_2629_;
v___y_2609_ = v___y_2630_;
v___y_2610_ = v___y_2631_;
v___y_2611_ = v___y_2632_;
v___y_2612_ = v___y_2633_;
v___y_2613_ = v___y_2634_;
goto v___jp_2605_;
}
else
{
lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___y_2679_; uint8_t v___y_2680_; 
v___x_2673_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__11);
lean_inc(v_val_2636_);
v___x_2674_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Op_toExpr(v_val_2636_);
v___x_2675_ = l_Lean_MessageData_ofExpr(v___x_2674_);
v___x_2676_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2673_);
lean_ctor_set(v___x_2676_, 1, v___x_2675_);
v___x_2677_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__13);
v___x_2678_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2678_, 0, v___x_2676_);
lean_ctor_set(v___x_2678_, 1, v___x_2677_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2623_, v___x_2678_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2679_ = _res.v0;
v___y_2680_ = _res.v1;
}
if (v___y_2680_ == 0)
{
lean_dec(v___y_2679_);
v___y_2606_ = v___f_2670_;
v___y_2607_ = v_val_2636_;
v___y_2608_ = v___y_2629_;
v___y_2609_ = v___y_2630_;
v___y_2610_ = v___y_2631_;
v___y_2611_ = v___y_2632_;
v___y_2612_ = v___y_2633_;
v___y_2613_ = v___y_2634_;
goto v___jp_2605_;
}
else
{
uint8_t v_tag_2681_; 
lean_dec_ref(v___f_2670_);
lean_dec(v_val_2636_);
v_tag_2681_ = 1;
struct lean_results_1 _res = {v___y_2679_, v_tag_2681_};
return _res;
}
}
}
}
}
else
{
lean_object* v_toCold_2682_; lean_object* v_inheritedTraceOptions_2683_; lean_object* v___y_2684_; uint8_t v___y_2685_; uint8_t v___x_2686_; 
lean_dec(v___x_2637_);
lean_dec(v_val_2636_);
lean_dec_ref(v_lhs_2583_);
lean_dec_ref(v_P_2582_);
v_toCold_2682_ = lean_ctor_get(v___y_2633_, 0);
v_inheritedTraceOptions_2683_ = lean_ctor_get(v_toCold_2682_, 11);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_2623_, v_inheritedTraceOptions_2683_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2684_ = _res.v0;
v___y_2685_ = _res.v1;
}
v___x_2686_ = lean_unbox(v___y_2684_);
lean_dec(v___y_2684_);
if (v___x_2686_ == 0)
{
lean_dec_ref(v_rhs_2584_);
goto v___jp_2602_;
}
else
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___y_2690_; uint8_t v___y_2691_; 
v___x_2687_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15);
v___x_2688_ = l_Lean_indentExpr(v_rhs_2584_);
v___x_2689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2689_, 0, v___x_2687_);
lean_ctor_set(v___x_2689_, 1, v___x_2688_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2623_, v___x_2689_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2690_ = _res.v0;
v___y_2691_ = _res.v1;
}
if (v___y_2691_ == 0)
{
lean_dec(v___y_2690_);
goto v___jp_2602_;
}
else
{
uint8_t v_tag_2692_; 
v_tag_2692_ = 1;
struct lean_results_1 _res = {v___y_2690_, v_tag_2692_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_2693_; lean_object* v_inheritedTraceOptions_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; uint8_t v___x_2697_; 
lean_dec(v___x_2635_);
lean_dec_ref(v_rhs_2584_);
lean_dec_ref(v_P_2582_);
v_toCold_2693_ = lean_ctor_get(v___y_2633_, 0);
v_inheritedTraceOptions_2694_ = lean_ctor_get(v_toCold_2693_, 11);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__0(v_cls_2623_, v_inheritedTraceOptions_2694_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
v___x_2697_ = lean_unbox(v___y_2695_);
lean_dec(v___y_2695_);
if (v___x_2697_ == 0)
{
lean_dec_ref(v_lhs_2583_);
goto v___jp_2599_;
}
else
{
lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___y_2701_; uint8_t v___y_2702_; 
v___x_2698_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__15);
v___x_2699_ = l_Lean_indentExpr(v_lhs_2583_);
v___x_2700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2698_);
lean_ctor_set(v___x_2700_, 1, v___x_2699_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2623_, v___x_2700_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2701_ = _res.v0;
v___y_2702_ = _res.v1;
}
if (v___y_2702_ == 0)
{
lean_dec(v___y_2701_);
goto v___jp_2599_;
}
else
{
uint8_t v_tag_2703_; 
v_tag_2703_ = 1;
struct lean_results_1 _res = {v___y_2701_, v_tag_2703_};
return _res;
}
}
}
}
v___jp_2704_:
{
if (v_____do__lift_2705_ == 0)
{
v___y_2626_ = v___y_2706_;
v___y_2627_ = v___y_2707_;
v___y_2628_ = v___y_2708_;
v___y_2629_ = v___y_2709_;
v___y_2630_ = v___y_2710_;
v___y_2631_ = v___y_2711_;
v___y_2632_ = v___y_2712_;
v___y_2633_ = v___y_2713_;
v___y_2634_ = v___y_2714_;
goto v___jp_2625_;
}
else
{
lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___y_2719_; uint8_t v___y_2720_; 
v___x_2715_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___closed__2);
lean_inc_ref(v_rhs_2584_);
lean_inc_ref(v_lhs_2583_);
lean_inc_ref(v_P_2582_);
v___x_2716_ = l_Lean_mkAppB(v_P_2582_, v_lhs_2583_, v_rhs_2584_);
v___x_2717_ = l_Lean_indentExpr(v___x_2716_);
v___x_2718_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2718_, 0, v___x_2715_);
lean_ctor_set(v___x_2718_, 1, v___x_2717_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2623_, v___x_2718_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_);
v___y_2719_ = _res.v0;
v___y_2720_ = _res.v1;
}
if (v___y_2720_ == 0)
{
lean_dec(v___y_2719_);
v___y_2626_ = v___y_2706_;
v___y_2627_ = v___y_2707_;
v___y_2628_ = v___y_2708_;
v___y_2629_ = v___y_2709_;
v___y_2630_ = v___y_2710_;
v___y_2631_ = v___y_2711_;
v___y_2632_ = v___y_2712_;
v___y_2633_ = v___y_2713_;
v___y_2634_ = v___y_2714_;
goto v___jp_2625_;
}
else
{
uint8_t v_tag_2721_; 
lean_dec_ref(v_rhs_2584_);
lean_dec_ref(v_lhs_2583_);
lean_dec_ref(v_P_2582_);
v_tag_2721_ = 1;
struct lean_results_1 _res = {v___y_2719_, v_tag_2721_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___boxed(lean_object* v_P_2831_, lean_object* v_lhs_2832_, lean_object* v_rhs_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_, lean_object* v_a_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_){
_start:
{
lean_object* v_res_2844_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing(v_P_2831_, v_lhs_2832_, v_rhs_2833_, v_a_2834_, v_a_2835_, v_a_2836_, v_a_2837_, v_a_2838_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_);
v_res_2844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2844_, 0, _res.v0);
}
lean_dec(v_a_2842_);
lean_dec_ref(v_a_2841_);
lean_dec(v_a_2840_);
lean_dec_ref(v_a_2839_);
lean_dec(v_a_2838_);
lean_dec_ref(v_a_2837_);
lean_dec(v_a_2836_);
lean_dec_ref(v_a_2835_);
lean_dec(v_a_2834_);
return v_res_2844_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0(lean_object* v_cls_2845_, lean_object* v_msg_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v_cls_2845_, v_msg_2846_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___boxed(lean_object* v_cls_2859_, lean_object* v_msg_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_){
_start:
{
lean_object* v_res_2871_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0(v_cls_2859_, v_msg_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_, v___y_2868_, v___y_2869_);
v_res_2871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2871_, 0, _res.v0);
}
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2868_);
lean_dec(v___y_2867_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec_ref(v___y_2862_);
lean_dec(v___y_2861_);
return v_res_2871_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4(lean_object* v_00_u03b1_2872_, lean_object* v_x_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___redArg(v_x_2873_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2886_, lean_object* v_x_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_){
_start:
{
lean_object* v_res_2898_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__4(v_00_u03b1_2886_, v_x_2887_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
v_res_2898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2898_, 0, _res.v0);
}
lean_dec(v___y_2896_);
lean_dec_ref(v___y_2895_);
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec_ref(v_x_2887_);
return v_res_2898_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3(lean_object* v_oldTraces_2899_, lean_object* v_data_2900_, lean_object* v_ref_2901_, lean_object* v_msg_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___redArg(v_oldTraces_2899_, v_data_2900_, v_ref_2901_, v_msg_2902_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3___boxed(lean_object* v_oldTraces_2915_, lean_object* v_data_2916_, lean_object* v_ref_2917_, lean_object* v_msg_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_){
_start:
{
lean_object* v_res_2929_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__3_spec__3(v_oldTraces_2915_, v_data_2916_, v_ref_2917_, v_msg_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_);
v_res_2929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2929_, 0, _res.v0);
}
lean_dec(v___y_2927_);
lean_dec_ref(v___y_2926_);
lean_dec(v___y_2925_);
lean_dec_ref(v___y_2924_);
lean_dec(v___y_2923_);
lean_dec_ref(v___y_2922_);
lean_dec(v___y_2921_);
lean_dec_ref(v___y_2920_);
lean_dec(v___y_2919_);
return v_res_2929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(lean_object* v_x_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v___x_2941_; uint8_t v_tag_2942_; 
v___x_2941_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0));
v_tag_2942_ = 0;
struct lean_results_1 _res = {v___x_2941_, v_tag_2942_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0___boxed(lean_object* v_x_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_){
_start:
{
lean_object* v_res_2954_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(v_x_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
v_res_2954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2954_, 0, _res.v0);
}
lean_dec(v___y_2952_);
lean_dec_ref(v___y_2951_);
lean_dec(v___y_2950_);
lean_dec_ref(v___y_2949_);
lean_dec(v___y_2948_);
lean_dec_ref(v___y_2947_);
lean_dec(v___y_2946_);
lean_dec_ref(v___y_2945_);
lean_dec(v___y_2944_);
return v_res_2954_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__1(lean_object* v_arg_2955_, lean_object* v___x_2956_, lean_object* v_arg_2957_, lean_object* v_arg_2958_, lean_object* v_arg_2959_, lean_object* v_____r_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_){
_start:
{
lean_object* v___y_2971_; uint8_t v___y_2972_; 
lean_inc_ref(v_arg_2955_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_arg_2955_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
v___y_2971_ = _res.v0;
v___y_2972_ = _res.v1;
}
if (v___y_2972_ == 0)
{
lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; 
v___x_2973_ = lean_box(0);
v___x_2974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2974_, 0, v___y_2971_);
lean_ctor_set(v___x_2974_, 1, v___x_2973_);
v___x_2975_ = l_Lean_Expr_const___override(v___x_2956_, v___x_2974_);
v___x_2976_ = l_Lean_mkAppB(v___x_2975_, v_arg_2955_, v_arg_2957_);
return l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing(v___x_2976_, v_arg_2958_, v_arg_2959_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
}
else
{
uint8_t v_tag_2979_; 
lean_dec_ref(v_arg_2959_);
lean_dec_ref(v_arg_2958_);
lean_dec_ref(v_arg_2957_);
lean_dec(v___x_2956_);
lean_dec_ref(v_arg_2955_);
v_tag_2979_ = 1;
struct lean_results_1 _res = {v___y_2971_, v_tag_2979_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__1___boxed(lean_object* v_arg_2980_, lean_object* v___x_2981_, lean_object* v_arg_2982_, lean_object* v_arg_2983_, lean_object* v_arg_2984_, lean_object* v_____r_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_){
_start:
{
lean_object* v_res_2996_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__1(v_arg_2980_, v___x_2981_, v_arg_2982_, v_arg_2983_, v_arg_2984_, v_____r_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_);
v_res_2996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2996_, 0, _res.v0);
}
lean_dec(v___y_2994_);
lean_dec_ref(v___y_2993_);
lean_dec(v___y_2992_);
lean_dec_ref(v___y_2991_);
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
return v_res_2996_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2(lean_object* v_arg_3000_, lean_object* v_arg_3001_, lean_object* v_arg_3002_, lean_object* v_____r_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_){
_start:
{
lean_object* v___y_3014_; uint8_t v___y_3015_; 
lean_inc_ref(v_arg_3000_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_arg_3000_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_);
v___y_3014_ = _res.v0;
v___y_3015_ = _res.v1;
}
if (v___y_3015_ == 0)
{
lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; 
v___x_3016_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__1));
v___x_3017_ = lean_box(0);
v___x_3018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3018_, 0, v___y_3014_);
lean_ctor_set(v___x_3018_, 1, v___x_3017_);
v___x_3019_ = l_Lean_Expr_const___override(v___x_3016_, v___x_3018_);
v___x_3020_ = l_Lean_Expr_app___override(v___x_3019_, v_arg_3000_);
return l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing(v___x_3020_, v_arg_3001_, v_arg_3002_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_);
}
else
{
uint8_t v_tag_3023_; 
lean_dec_ref(v_arg_3002_);
lean_dec_ref(v_arg_3001_);
lean_dec_ref(v_arg_3000_);
v_tag_3023_ = 1;
struct lean_results_1 _res = {v___y_3014_, v_tag_3023_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___boxed(lean_object* v_arg_3024_, lean_object* v_arg_3025_, lean_object* v_arg_3026_, lean_object* v_____r_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_){
_start:
{
lean_object* v_res_3038_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2(v_arg_3024_, v_arg_3025_, v_arg_3026_, v_____r_3027_, v___y_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_);
v_res_3038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3038_, 0, _res.v0);
}
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
lean_dec(v___y_3034_);
lean_dec_ref(v___y_3033_);
lean_dec(v___y_3032_);
lean_dec_ref(v___y_3031_);
lean_dec(v___y_3030_);
lean_dec_ref(v___y_3029_);
lean_dec(v___y_3028_);
return v_res_3038_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__4(void){
_start:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3045_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__3));
v___x_3046_ = l_Lean_stringToMessageData(v___x_3045_);
return v___x_3046_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__5(void){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3047_ = l_Lean_checkEmoji;
v___x_3048_ = l_Lean_stringToMessageData(v___x_3047_);
return v___x_3048_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6(void){
_start:
{
lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; 
v___x_3049_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__5, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__5);
v___x_3050_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__4);
v___x_3051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3051_, 0, v___x_3050_);
lean_ctor_set(v___x_3051_, 1, v___x_3049_);
return v___x_3051_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__8(void){
_start:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3053_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__7));
v___x_3054_ = l_Lean_stringToMessageData(v___x_3053_);
return v___x_3054_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__9(void){
_start:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v___x_3055_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__8);
v___x_3056_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6);
v___x_3057_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3057_, 0, v___x_3056_);
lean_ctor_set(v___x_3057_, 1, v___x_3055_);
return v___x_3057_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__11(void){
_start:
{
lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3059_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__10));
v___x_3060_ = l_Lean_stringToMessageData(v___x_3059_);
return v___x_3060_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__12(void){
_start:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; 
v___x_3061_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__11);
v___x_3062_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__6);
v___x_3063_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3062_);
lean_ctor_set(v___x_3063_, 1, v___x_3061_);
return v___x_3063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost(lean_object* v_e_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_){
_start:
{
lean_object* v___y_3076_; lean_object* v___y_3100_; uint8_t v___y_3101_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3064_, v_a_3071_);
v___y_3100_ = _res.v0;
v___y_3101_ = _res.v1;
}
if (v___y_3101_ == 0)
{
lean_object* v___x_3102_; uint8_t v___x_3103_; 
v___x_3102_ = l_Lean_Expr_cleanupAnnotations(v___y_3100_);
lean_dec(v___y_3100_);
v___x_3103_ = l_Lean_Expr_isApp(v___x_3102_);
if (v___x_3103_ == 0)
{
lean_object* v___x_3104_; lean_object* v___x_3105_; 
lean_dec_ref(v___x_3102_);
v___x_3104_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(v___x_3104_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3105_, 0, _res.v0);
}
v___y_3076_ = v___x_3105_;
goto v___jp_3075_;
}
else
{
lean_object* v___x_3106_; uint8_t v___x_3107_; 
v___x_3106_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3102_);
v___x_3107_ = l_Lean_Expr_isApp(v___x_3106_);
if (v___x_3107_ == 0)
{
lean_object* v___x_3108_; lean_object* v___x_3109_; 
lean_dec_ref(v___x_3106_);
lean_dec_ref(v___x_3102_);
v___x_3108_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(v___x_3108_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3109_, 0, _res.v0);
}
v___y_3076_ = v___x_3109_;
goto v___jp_3075_;
}
else
{
lean_object* v___x_3110_; uint8_t v___x_3111_; 
v___x_3110_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3106_);
v___x_3111_ = l_Lean_Expr_isApp(v___x_3110_);
if (v___x_3111_ == 0)
{
lean_object* v___x_3112_; lean_object* v___x_3113_; 
lean_dec_ref(v___x_3110_);
lean_dec_ref(v___x_3106_);
lean_dec_ref(v___x_3102_);
v___x_3112_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(v___x_3112_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3113_, 0, _res.v0);
}
v___y_3076_ = v___x_3113_;
goto v___jp_3075_;
}
else
{
lean_object* v_arg_3114_; lean_object* v_arg_3115_; lean_object* v_arg_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; uint8_t v___x_3119_; 
v_arg_3114_ = lean_ctor_get(v___x_3102_, 1);
lean_inc_ref(v_arg_3114_);
lean_dec_ref(v___x_3102_);
v_arg_3115_ = lean_ctor_get(v___x_3106_, 1);
lean_inc_ref(v_arg_3115_);
lean_dec_ref(v___x_3106_);
v_arg_3116_ = lean_ctor_get(v___x_3110_, 1);
lean_inc_ref(v_arg_3116_);
v___x_3117_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3110_);
lean_dec_ref(v___x_3110_);
v___x_3118_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2___closed__1));
v___x_3119_ = l_Lean_Expr_isConstOf(v___x_3117_, v___x_3118_);
if (v___x_3119_ == 0)
{
uint8_t v___x_3120_; 
v___x_3120_ = l_Lean_Expr_isApp(v___x_3117_);
if (v___x_3120_ == 0)
{
lean_object* v___x_3121_; lean_object* v___x_3122_; 
lean_dec_ref(v___x_3117_);
lean_dec_ref(v_arg_3116_);
lean_dec_ref(v_arg_3115_);
lean_dec_ref(v_arg_3114_);
v___x_3121_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(v___x_3121_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3122_, 0, _res.v0);
}
v___y_3076_ = v___x_3122_;
goto v___jp_3075_;
}
else
{
lean_object* v___x_3123_; lean_object* v___x_3124_; uint8_t v___x_3125_; 
v___x_3123_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3117_);
v___x_3124_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__2));
v___x_3125_ = l_Lean_Expr_isConstOf(v___x_3123_, v___x_3124_);
lean_dec_ref(v___x_3123_);
if (v___x_3125_ == 0)
{
lean_object* v___x_3126_; lean_object* v___x_3127_; 
lean_dec_ref(v___x_3117_);
lean_dec_ref(v_arg_3116_);
lean_dec_ref(v_arg_3115_);
lean_dec_ref(v_arg_3114_);
v___x_3126_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__0(v___x_3126_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3127_, 0, _res.v0);
}
v___y_3076_ = v___x_3127_;
goto v___jp_3075_;
}
else
{
lean_object* v_toCold_3128_; lean_object* v_options_3129_; lean_object* v_arg_3130_; lean_object* v_inheritedTraceOptions_3131_; uint8_t v_hasTrace_3132_; 
v_toCold_3128_ = lean_ctor_get(v_a_3072_, 0);
v_options_3129_ = lean_ctor_get(v_toCold_3128_, 2);
v_arg_3130_ = lean_ctor_get(v___x_3117_, 1);
lean_inc_ref(v_arg_3130_);
lean_dec_ref(v___x_3117_);
v_inheritedTraceOptions_3131_ = lean_ctor_get(v_toCold_3128_, 11);
v_hasTrace_3132_ = lean_ctor_get_uint8(v_options_3129_, sizeof(void*)*1);
if (v_hasTrace_3132_ == 0)
{
goto v___jp_3133_;
}
else
{
lean_object* v___x_3136_; lean_object* v___x_3137_; uint8_t v___x_3138_; 
v___x_3136_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3));
v___x_3137_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6);
v___x_3138_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3131_, v_options_3129_, v___x_3137_);
if (v___x_3138_ == 0)
{
goto v___jp_3133_;
}
else
{
lean_object* v___x_3139_; lean_object* v___y_3140_; uint8_t v___y_3141_; 
v___x_3139_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__9, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__9);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v___x_3136_, v___x_3139_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___y_3140_ = _res.v0;
v___y_3141_ = _res.v1;
}
if (v___y_3141_ == 0)
{
lean_object* v___x_3142_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__1(v_arg_3130_, v___x_3124_, v_arg_3116_, v_arg_3115_, v_arg_3114_, v___y_3140_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3142_, 0, _res.v0);
}
v___y_3076_ = v___x_3142_;
goto v___jp_3075_;
}
else
{
uint8_t v_tag_3143_; 
lean_dec_ref(v_arg_3130_);
lean_dec_ref(v_arg_3116_);
lean_dec_ref(v_arg_3115_);
lean_dec_ref(v_arg_3114_);
v_tag_3143_ = 1;
struct lean_results_1 _res = {v___y_3140_, v_tag_3143_};
return _res;
}
}
}
v___jp_3133_:
{
lean_object* v___x_3134_; lean_object* v___x_3135_; 
v___x_3134_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__1(v_arg_3130_, v___x_3124_, v_arg_3116_, v_arg_3115_, v_arg_3114_, v___x_3134_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3135_, 0, _res.v0);
}
v___y_3076_ = v___x_3135_;
goto v___jp_3075_;
}
}
}
}
else
{
lean_object* v_toCold_3144_; lean_object* v_options_3145_; lean_object* v_inheritedTraceOptions_3146_; uint8_t v_hasTrace_3147_; 
lean_dec_ref(v___x_3117_);
v_toCold_3144_ = lean_ctor_get(v_a_3072_, 0);
v_options_3145_ = lean_ctor_get(v_toCold_3144_, 2);
v_inheritedTraceOptions_3146_ = lean_ctor_get(v_toCold_3144_, 11);
v_hasTrace_3147_ = lean_ctor_get_uint8(v_options_3145_, sizeof(void*)*1);
if (v_hasTrace_3147_ == 0)
{
goto v___jp_3148_;
}
else
{
lean_object* v___x_3151_; lean_object* v___x_3152_; uint8_t v___x_3153_; 
v___x_3151_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3));
v___x_3152_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6);
v___x_3153_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3146_, v_options_3145_, v___x_3152_);
if (v___x_3153_ == 0)
{
goto v___jp_3148_;
}
else
{
lean_object* v___x_3154_; lean_object* v___y_3155_; uint8_t v___y_3156_; 
v___x_3154_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__12, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___closed__12);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing_spec__0___redArg(v___x_3151_, v___x_3154_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___y_3155_ = _res.v0;
v___y_3156_ = _res.v1;
}
if (v___y_3156_ == 0)
{
lean_object* v___x_3157_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2(v_arg_3116_, v_arg_3115_, v_arg_3114_, v___y_3155_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3157_, 0, _res.v0);
}
v___y_3076_ = v___x_3157_;
goto v___jp_3075_;
}
else
{
uint8_t v_tag_3158_; 
lean_dec_ref(v_arg_3116_);
lean_dec_ref(v_arg_3115_);
lean_dec_ref(v_arg_3114_);
v_tag_3158_ = 1;
struct lean_results_1 _res = {v___y_3155_, v_tag_3158_};
return _res;
}
}
}
v___jp_3148_:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; 
v___x_3149_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___lam__2(v_arg_3116_, v_arg_3115_, v_arg_3114_, v___x_3149_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
v___x_3150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3150_, 0, _res.v0);
}
v___y_3076_ = v___x_3150_;
goto v___jp_3075_;
}
}
}
}
}
}
else
{
uint8_t v_tag_3159_; 
v_tag_3159_ = 1;
struct lean_results_1 _res = {v___y_3100_, v_tag_3159_};
return _res;
}
v___jp_3075_:
{
if (lean_ptr_tag(v___y_3076_) == 0)
{
lean_object* v_a_3077_; 
v_a_3077_ = lean_ctor_get(v___y_3076_, 0);
lean_inc(v_a_3077_);
lean_dec_ref_known(v___y_3076_, 1);
if (lean_obj_tag(v_a_3077_) == 0)
{
uint8_t v_contextDependent_3078_; lean_object* v___x_3080_; uint8_t v_isShared_3081_; uint8_t v_isSharedCheck_3087_; 
v_contextDependent_3078_ = lean_ctor_get_uint8(v_a_3077_, 1);
v_isSharedCheck_3087_ = !lean_is_exclusive(v_a_3077_);
if (v_isSharedCheck_3087_ == 0)
{
v___x_3080_ = v_a_3077_;
v_isShared_3081_ = v_isSharedCheck_3087_;
goto v_resetjp_3079_;
}
else
{
lean_dec(v_a_3077_);
v___x_3080_ = lean_box(0);
v_isShared_3081_ = v_isSharedCheck_3087_;
goto v_resetjp_3079_;
}
v_resetjp_3079_:
{
uint8_t v___x_3082_; lean_object* v___x_3084_; 
v___x_3082_ = 1;
if (v_isShared_3081_ == 0)
{
v___x_3084_ = v___x_3080_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3086_; 
v_reuseFailAlloc_3086_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_3086_, 1, v_contextDependent_3078_);
v___x_3084_ = v_reuseFailAlloc_3086_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
uint8_t v_tag_3085_; 
lean_ctor_set_uint8(v___x_3084_, 0, v___x_3082_);
v_tag_3085_ = 0;
struct lean_results_1 _res = {v___x_3084_, v_tag_3085_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_3088_; lean_object* v_proof_3089_; uint8_t v_contextDependent_3090_; lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3099_; 
v_e_x27_3088_ = lean_ctor_get(v_a_3077_, 0);
v_proof_3089_ = lean_ctor_get(v_a_3077_, 1);
v_contextDependent_3090_ = lean_ctor_get_uint8(v_a_3077_, sizeof(void*)*2 + 1);
v_isSharedCheck_3099_ = !lean_is_exclusive(v_a_3077_);
if (v_isSharedCheck_3099_ == 0)
{
v___x_3092_ = v_a_3077_;
v_isShared_3093_ = v_isSharedCheck_3099_;
goto v_resetjp_3091_;
}
else
{
lean_inc(v_proof_3089_);
lean_inc(v_e_x27_3088_);
lean_dec(v_a_3077_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3099_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
uint8_t v___x_3094_; lean_object* v___x_3096_; 
v___x_3094_ = 1;
if (v_isShared_3093_ == 0)
{
v___x_3096_ = v___x_3092_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3098_; 
v_reuseFailAlloc_3098_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3098_, 0, v_e_x27_3088_);
lean_ctor_set(v_reuseFailAlloc_3098_, 1, v_proof_3089_);
lean_ctor_set_uint8(v_reuseFailAlloc_3098_, sizeof(void*)*2 + 1, v_contextDependent_3090_);
v___x_3096_ = v_reuseFailAlloc_3098_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
uint8_t v_tag_3097_; 
lean_ctor_set_uint8(v___x_3096_, sizeof(void*)*2, v___x_3094_);
v_tag_3097_ = 0;
struct lean_results_1 _res = {v___x_3096_, v_tag_3097_};
return _res;
}
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3076_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3076_);
lean_dec_ref(v___y_3076_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___boxed(lean_object* v_e_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_){
_start:
{
lean_object* v_res_3171_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost(v_e_3160_, v_a_3161_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_);
v_res_3171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3171_, 0, _res.v0);
}
lean_dec(v_a_3169_);
lean_dec_ref(v_a_3168_);
lean_dec(v_a_3167_);
lean_dec_ref(v_a_3166_);
lean_dec(v_a_3165_);
lean_dec_ref(v_a_3164_);
lean_dec(v_a_3163_);
lean_dec_ref(v_a_3162_);
lean_dec(v_a_3161_);
return v_res_3171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___lam__0(lean_object* v_x_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_){
_start:
{
lean_object* v___x_3185_; 
lean_inc(v___y_3179_);
lean_inc_ref(v___y_3178_);
lean_inc(v___y_3177_);
lean_inc_ref(v___y_3176_);
lean_inc(v___y_3175_);
lean_inc(v___y_3174_);
lean_inc_ref(v___y_3173_);
v___x_3185_ = lean_apply_12(v_x_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3185_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3185_);
lean_dec_ref(v___x_3185_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___lam__0___boxed(lean_object* v_x_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_){
_start:
{
lean_object* v_res_3199_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___lam__0(v_x_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
v_res_3199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3199_, 0, _res.v0);
}
lean_dec(v___y_3193_);
lean_dec_ref(v___y_3192_);
lean_dec(v___y_3191_);
lean_dec_ref(v___y_3190_);
lean_dec(v___y_3189_);
lean_dec(v___y_3188_);
lean_dec_ref(v___y_3187_);
return v_res_3199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg(lean_object* v_mvarId_3200_, lean_object* v_x_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_){
_start:
{
lean_object* v___f_3214_; lean_object* v___y_3215_; uint8_t v___y_3216_; 
lean_inc(v___y_3208_);
lean_inc_ref(v___y_3207_);
lean_inc(v___y_3206_);
lean_inc_ref(v___y_3205_);
lean_inc(v___y_3204_);
lean_inc(v___y_3203_);
lean_inc_ref(v___y_3202_);
v___f_3214_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_3214_, 0, v_x_3201_);
lean_closure_set(v___f_3214_, 1, v___y_3202_);
lean_closure_set(v___f_3214_, 2, v___y_3203_);
lean_closure_set(v___f_3214_, 3, v___y_3204_);
lean_closure_set(v___f_3214_, 4, v___y_3205_);
lean_closure_set(v___f_3214_, 5, v___y_3206_);
lean_closure_set(v___f_3214_, 6, v___y_3207_);
lean_closure_set(v___f_3214_, 7, v___y_3208_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3200_, v___f_3214_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_);
v___y_3215_ = _res.v0;
v___y_3216_ = _res.v1;
}
if (v___y_3216_ == 0)
{
struct lean_results_1 _res = {v___y_3215_, v___y_3216_};
return _res;
}
else
{
uint8_t v_tag_3217_; 
v_tag_3217_ = 1;
struct lean_results_1 _res = {v___y_3215_, v_tag_3217_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg___boxed(lean_object* v_mvarId_3218_, lean_object* v_x_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_){
_start:
{
lean_object* v_res_3232_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg(v_mvarId_3218_, v_x_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_);
v_res_3232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3232_, 0, _res.v0);
}
lean_dec(v___y_3230_);
lean_dec_ref(v___y_3229_);
lean_dec(v___y_3228_);
lean_dec_ref(v___y_3227_);
lean_dec(v___y_3226_);
lean_dec_ref(v___y_3225_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_dec(v___y_3222_);
lean_dec(v___y_3221_);
lean_dec_ref(v___y_3220_);
return v_res_3232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2(lean_object* v_00_u03b1_3233_, lean_object* v_mvarId_3234_, lean_object* v_x_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg(v_mvarId_3234_, v_x_3235_, v___y_3236_, v___y_3237_, v___y_3238_, v___y_3239_, v___y_3240_, v___y_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___boxed(lean_object* v_00_u03b1_3250_, lean_object* v_mvarId_3251_, lean_object* v_x_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_){
_start:
{
lean_object* v_res_3265_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2(v_00_u03b1_3250_, v_mvarId_3251_, v_x_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_);
v_res_3265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3265_, 0, _res.v0);
}
lean_dec(v___y_3263_);
lean_dec_ref(v___y_3262_);
lean_dec(v___y_3261_);
lean_dec_ref(v___y_3260_);
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3258_);
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec(v___y_3255_);
lean_dec(v___y_3254_);
lean_dec_ref(v___y_3253_);
return v_res_3265_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__0(lean_object* v_x_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v___x_3277_; uint8_t v_tag_3278_; 
v___x_3277_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_canonicalizeWithSharing___lam__6___closed__0));
v_tag_3278_ = 0;
struct lean_results_1 _res = {v___x_3277_, v_tag_3278_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__0___boxed(lean_object* v_x_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_){
_start:
{
lean_object* v_res_3290_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__0(v_x_3279_, v___y_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_);
v_res_3290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3290_, 0, _res.v0);
}
lean_dec(v___y_3288_);
lean_dec_ref(v___y_3287_);
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v_x_3279_);
return v_res_3290_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__1(lean_object* v_snd_3291_, lean_object* v_a_3292_, lean_object* v___x_3293_, lean_object* v_____r_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_){
_start:
{
lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; uint8_t v_tag_3310_; 
v___x_3307_ = lean_array_push(v_snd_3291_, v_a_3292_);
v___x_3308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3308_, 0, v___x_3293_);
lean_ctor_set(v___x_3308_, 1, v___x_3307_);
v___x_3309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3309_, 0, v___x_3308_);
v_tag_3310_ = 0;
struct lean_results_1 _res = {v___x_3309_, v_tag_3310_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__1___boxed(lean_object* v_snd_3311_, lean_object* v_a_3312_, lean_object* v___x_3313_, lean_object* v_____r_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_){
_start:
{
lean_object* v_res_3327_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__1(v_snd_3311_, v_a_3312_, v___x_3313_, v_____r_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_);
v_res_3327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3327_, 0, _res.v0);
}
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3324_);
lean_dec(v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec(v___y_3317_);
lean_dec(v___y_3316_);
lean_dec_ref(v___y_3315_);
return v_res_3327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___redArg(lean_object* v_cls_3328_, lean_object* v_msg_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_){
_start:
{
lean_object* v_ref_3335_; lean_object* v___y_3336_; uint8_t v___y_3337_; lean_object* v___x_3338_; lean_object* v_traceState_3339_; lean_object* v_env_3340_; lean_object* v_nextMacroScope_3341_; lean_object* v_ngen_3342_; lean_object* v_auxDeclNGen_3343_; lean_object* v_cache_3344_; lean_object* v_recordedDeps_3345_; lean_object* v_messages_3346_; lean_object* v_infoState_3347_; lean_object* v_snapshotTasks_3348_; lean_object* v___x_3350_; uint8_t v_isShared_3351_; uint8_t v_isSharedCheck_3376_; 
v_ref_3335_ = lean_ctor_get(v___y_3332_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_varToExpr_spec__1_spec__1(v_msg_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_);
v___y_3336_ = _res.v0;
v___y_3337_ = _res.v1;
}
v___x_3338_ = lean_st_ref_take(v___y_3333_);
v_traceState_3339_ = lean_ctor_get(v___x_3338_, 4);
v_env_3340_ = lean_ctor_get(v___x_3338_, 0);
v_nextMacroScope_3341_ = lean_ctor_get(v___x_3338_, 1);
v_ngen_3342_ = lean_ctor_get(v___x_3338_, 2);
v_auxDeclNGen_3343_ = lean_ctor_get(v___x_3338_, 3);
v_cache_3344_ = lean_ctor_get(v___x_3338_, 5);
v_recordedDeps_3345_ = lean_ctor_get(v___x_3338_, 6);
v_messages_3346_ = lean_ctor_get(v___x_3338_, 7);
v_infoState_3347_ = lean_ctor_get(v___x_3338_, 8);
v_snapshotTasks_3348_ = lean_ctor_get(v___x_3338_, 9);
v_isSharedCheck_3376_ = !lean_is_exclusive(v___x_3338_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_3350_ = v___x_3338_;
v_isShared_3351_ = v_isSharedCheck_3376_;
goto v_resetjp_3349_;
}
else
{
lean_inc(v_snapshotTasks_3348_);
lean_inc(v_infoState_3347_);
lean_inc(v_messages_3346_);
lean_inc(v_recordedDeps_3345_);
lean_inc(v_cache_3344_);
lean_inc(v_traceState_3339_);
lean_inc(v_auxDeclNGen_3343_);
lean_inc(v_ngen_3342_);
lean_inc(v_nextMacroScope_3341_);
lean_inc(v_env_3340_);
lean_dec(v___x_3338_);
v___x_3350_ = lean_box(0);
v_isShared_3351_ = v_isSharedCheck_3376_;
goto v_resetjp_3349_;
}
v_resetjp_3349_:
{
uint64_t v_tid_3352_; lean_object* v_traces_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3375_; 
v_tid_3352_ = lean_ctor_get_uint64(v_traceState_3339_, sizeof(void*)*1);
v_traces_3353_ = lean_ctor_get(v_traceState_3339_, 0);
v_isSharedCheck_3375_ = !lean_is_exclusive(v_traceState_3339_);
if (v_isSharedCheck_3375_ == 0)
{
v___x_3355_ = v_traceState_3339_;
v_isShared_3356_ = v_isSharedCheck_3375_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_traces_3353_);
lean_dec(v_traceState_3339_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3375_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; double v___x_3359_; uint8_t v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3368_; 
v___x_3357_ = lean_box(0);
v___x_3358_ = lean_box(0);
v___x_3359_ = lean_float_of_bits(0ULL);
v___x_3360_ = 0;
v___x_3361_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__0));
v___x_3362_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3362_, 0, v_cls_3328_);
lean_ctor_set(v___x_3362_, 1, v___x_3358_);
lean_ctor_set(v___x_3362_, 2, v___x_3361_);
lean_ctor_set_float(v___x_3362_, sizeof(void*)*3, v___x_3359_);
lean_ctor_set_float(v___x_3362_, sizeof(void*)*3 + 8, v___x_3359_);
lean_ctor_set_uint8(v___x_3362_, sizeof(void*)*3 + 16, v___x_3360_);
v___x_3363_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go_spec__0___redArg___closed__1));
v___x_3364_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3364_, 0, v___x_3362_);
lean_ctor_set(v___x_3364_, 1, v___y_3336_);
lean_ctor_set(v___x_3364_, 2, v___x_3363_);
lean_inc(v_ref_3335_);
v___x_3365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3365_, 0, v_ref_3335_);
lean_ctor_set(v___x_3365_, 1, v___x_3364_);
v___x_3366_ = l_Lean_PersistentArray_push___redArg(v_traces_3353_, v___x_3365_);
if (v_isShared_3356_ == 0)
{
lean_ctor_set(v___x_3355_, 0, v___x_3366_);
v___x_3368_ = v___x_3355_;
goto v_reusejp_3367_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v___x_3366_);
lean_ctor_set_uint64(v_reuseFailAlloc_3374_, sizeof(void*)*1, v_tid_3352_);
v___x_3368_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3367_;
}
v_reusejp_3367_:
{
lean_object* v___x_3370_; 
if (v_isShared_3351_ == 0)
{
lean_ctor_set(v___x_3350_, 4, v___x_3368_);
v___x_3370_ = v___x_3350_;
goto v_reusejp_3369_;
}
else
{
lean_object* v_reuseFailAlloc_3373_; 
v_reuseFailAlloc_3373_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3373_, 0, v_env_3340_);
lean_ctor_set(v_reuseFailAlloc_3373_, 1, v_nextMacroScope_3341_);
lean_ctor_set(v_reuseFailAlloc_3373_, 2, v_ngen_3342_);
lean_ctor_set(v_reuseFailAlloc_3373_, 3, v_auxDeclNGen_3343_);
lean_ctor_set(v_reuseFailAlloc_3373_, 4, v___x_3368_);
lean_ctor_set(v_reuseFailAlloc_3373_, 5, v_cache_3344_);
lean_ctor_set(v_reuseFailAlloc_3373_, 6, v_recordedDeps_3345_);
lean_ctor_set(v_reuseFailAlloc_3373_, 7, v_messages_3346_);
lean_ctor_set(v_reuseFailAlloc_3373_, 8, v_infoState_3347_);
lean_ctor_set(v_reuseFailAlloc_3373_, 9, v_snapshotTasks_3348_);
v___x_3370_ = v_reuseFailAlloc_3373_;
goto v_reusejp_3369_;
}
v_reusejp_3369_:
{
lean_object* v___x_3371_; uint8_t v_tag_3372_; 
v___x_3371_ = lean_st_ref_put(v___y_3333_, v___x_3370_);
v_tag_3372_ = 0;
struct lean_results_1 _res = {v___x_3357_, v_tag_3372_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___redArg___boxed(lean_object* v_cls_3377_, lean_object* v_msg_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_){
_start:
{
lean_object* v_res_3384_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___redArg(v_cls_3377_, v_msg_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_);
v_res_3384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3384_, 0, _res.v0);
}
lean_dec(v___y_3382_);
lean_dec_ref(v___y_3381_);
lean_dec(v___y_3380_);
lean_dec_ref(v___y_3379_);
return v_res_3384_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__2(uint8_t v___x_3385_, lean_object* v___f_3386_, lean_object* v_____r_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_){
_start:
{
lean_object* v___x_3400_; lean_object* v_caches_3401_; lean_object* v_typeAnalysis_3402_; lean_object* v_target_3403_; lean_object* v_hypotheses_3404_; lean_object* v_eprBvProblem_3405_; lean_object* v___x_3407_; uint8_t v_isShared_3408_; uint8_t v_isSharedCheck_3415_; 
v___x_3400_ = lean_st_ref_take(v___y_3389_);
v_caches_3401_ = lean_ctor_get(v___x_3400_, 0);
v_typeAnalysis_3402_ = lean_ctor_get(v___x_3400_, 1);
v_target_3403_ = lean_ctor_get(v___x_3400_, 2);
v_hypotheses_3404_ = lean_ctor_get(v___x_3400_, 3);
v_eprBvProblem_3405_ = lean_ctor_get(v___x_3400_, 4);
v_isSharedCheck_3415_ = !lean_is_exclusive(v___x_3400_);
if (v_isSharedCheck_3415_ == 0)
{
v___x_3407_ = v___x_3400_;
v_isShared_3408_ = v_isSharedCheck_3415_;
goto v_resetjp_3406_;
}
else
{
lean_inc(v_eprBvProblem_3405_);
lean_inc(v_hypotheses_3404_);
lean_inc(v_target_3403_);
lean_inc(v_typeAnalysis_3402_);
lean_inc(v_caches_3401_);
lean_dec(v___x_3400_);
v___x_3407_ = lean_box(0);
v_isShared_3408_ = v_isSharedCheck_3415_;
goto v_resetjp_3406_;
}
v_resetjp_3406_:
{
lean_object* v___x_3409_; lean_object* v___x_3411_; 
v___x_3409_ = lean_box(0);
if (v_isShared_3408_ == 0)
{
v___x_3411_ = v___x_3407_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3414_; 
v_reuseFailAlloc_3414_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3414_, 0, v_caches_3401_);
lean_ctor_set(v_reuseFailAlloc_3414_, 1, v_typeAnalysis_3402_);
lean_ctor_set(v_reuseFailAlloc_3414_, 2, v_target_3403_);
lean_ctor_set(v_reuseFailAlloc_3414_, 3, v_hypotheses_3404_);
lean_ctor_set(v_reuseFailAlloc_3414_, 4, v_eprBvProblem_3405_);
v___x_3411_ = v_reuseFailAlloc_3414_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; 
lean_ctor_set_uint8(v___x_3411_, sizeof(void*)*5, v___x_3385_);
v___x_3412_ = lean_st_ref_put(v___y_3389_, v___x_3411_);
lean_inc(v___y_3398_);
lean_inc_ref(v___y_3397_);
lean_inc(v___y_3396_);
lean_inc_ref(v___y_3395_);
lean_inc(v___y_3394_);
lean_inc_ref(v___y_3393_);
lean_inc(v___y_3392_);
lean_inc_ref(v___y_3391_);
lean_inc(v___y_3390_);
lean_inc(v___y_3389_);
lean_inc_ref(v___y_3388_);
v___x_3413_ = lean_apply_13(v___f_3386_, v___x_3409_, v___y_3388_, v___y_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3413_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3413_);
lean_dec_ref(v___x_3413_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__2___boxed(lean_object* v___x_3416_, lean_object* v___f_3417_, lean_object* v_____r_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
uint8_t v___x_9057__boxed_3431_; lean_object* v_res_3432_; 
v___x_9057__boxed_3431_ = lean_unbox(v___x_3416_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__2(v___x_9057__boxed_3431_, v___f_3417_, v_____r_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_);
v_res_3432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3432_, 0, _res.v0);
}
lean_dec(v___y_3429_);
lean_dec_ref(v___y_3428_);
lean_dec(v___y_3427_);
lean_dec_ref(v___y_3426_);
lean_dec(v___y_3425_);
lean_dec_ref(v___y_3424_);
lean_dec(v___y_3423_);
lean_dec_ref(v___y_3422_);
lean_dec(v___y_3421_);
lean_dec(v___y_3420_);
lean_dec_ref(v___y_3419_);
return v_res_3432_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3434_; lean_object* v___f_3435_; lean_object* v_methods_3436_; 
v___x_3434_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___boxed), 11, 0);
v___f_3435_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__0));
v_methods_3436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_methods_3436_, 0, v___f_3435_);
lean_ctor_set(v_methods_3436_, 1, v___x_3434_);
return v_methods_3436_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3438_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__2));
v___x_3439_ = l_Lean_stringToMessageData(v___x_3438_);
return v___x_3439_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg(lean_object* v_upperBound_3440_, lean_object* v___x_3441_, lean_object* v_config_3442_, lean_object* v_a_3443_, lean_object* v_b_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_){
_start:
{
lean_object* v___y_3458_; uint8_t v___x_3469_; 
v___x_3469_ = lean_nat_dec_lt(v_a_3443_, v_upperBound_3440_);
if (v___x_3469_ == 0)
{
uint8_t v_tag_3470_; 
lean_dec(v_a_3443_);
lean_dec_ref(v_config_3442_);
v_tag_3470_ = 0;
struct lean_results_1 _res = {v_b_3444_, v_tag_3470_};
return _res;
}
else
{
lean_object* v_snd_3471_; lean_object* v___x_3473_; uint8_t v_isShared_3474_; uint8_t v_isSharedCheck_3518_; 
v_snd_3471_ = lean_ctor_get(v_b_3444_, 1);
v_isSharedCheck_3518_ = !lean_is_exclusive(v_b_3444_);
if (v_isSharedCheck_3518_ == 0)
{
lean_object* v_unused_3519_; 
v_unused_3519_ = lean_ctor_get(v_b_3444_, 0);
lean_dec(v_unused_3519_);
v___x_3473_ = v_b_3444_;
v_isShared_3474_ = v_isSharedCheck_3518_;
goto v_resetjp_3472_;
}
else
{
lean_inc(v_snd_3471_);
lean_dec(v_b_3444_);
v___x_3473_ = lean_box(0);
v_isShared_3474_ = v_isSharedCheck_3518_;
goto v_resetjp_3472_;
}
v_resetjp_3472_:
{
uint8_t v___x_3475_; lean_object* v_methods_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___y_3479_; uint8_t v___y_3480_; 
v___x_3475_ = 1;
v_methods_3476_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__1);
v___x_3477_ = lean_box(0);
v___x_3478_ = lean_array_fget_borrowed(v___x_3441_, v_a_3443_);
lean_inc(v___x_3478_);
lean_inc_ref(v_config_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v___x_3475_, v_methods_3476_, v_config_3442_, v___x_3478_, v___y_3446_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
v___y_3479_ = _res.v0;
v___y_3480_ = _res.v1;
}
if (v___y_3480_ == 0)
{
lean_object* v_type_3481_; lean_object* v_value_3482_; uint8_t v___x_3483_; 
v_type_3481_ = lean_ctor_get(v___y_3479_, 1);
v_value_3482_ = lean_ctor_get(v___y_3479_, 2);
v___x_3483_ = l_Lean_Expr_isFalse(v_type_3481_);
if (v___x_3483_ == 0)
{
lean_object* v_type_3484_; lean_object* v___f_3485_; uint8_t v___x_3486_; 
lean_del_object(v___x_3473_);
v_type_3484_ = lean_ctor_get(v___x_3478_, 1);
lean_inc(v___y_3479_);
lean_inc(v_snd_3471_);
v___f_3485_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__1___boxed), 16, 3);
lean_closure_set(v___f_3485_, 0, v_snd_3471_);
lean_closure_set(v___f_3485_, 1, v___y_3479_);
lean_closure_set(v___f_3485_, 2, v___x_3477_);
v___x_3486_ = lean_expr_eqv(v_type_3484_, v_type_3481_);
if (v___x_3486_ == 0)
{
lean_object* v_toCold_3487_; lean_object* v_options_3488_; lean_object* v_inheritedTraceOptions_3489_; uint8_t v_hasTrace_3490_; 
lean_inc_ref(v_type_3481_);
lean_dec(v___y_3479_);
lean_dec(v_snd_3471_);
v_toCold_3487_ = lean_ctor_get(v___y_3454_, 0);
v_options_3488_ = lean_ctor_get(v_toCold_3487_, 2);
v_inheritedTraceOptions_3489_ = lean_ctor_get(v_toCold_3487_, 11);
v_hasTrace_3490_ = lean_ctor_get_uint8(v_options_3488_, sizeof(void*)*1);
if (v_hasTrace_3490_ == 0)
{
lean_dec_ref(v_type_3481_);
goto v___jp_3491_;
}
else
{
lean_object* v___x_3494_; lean_object* v___x_3495_; uint8_t v___x_3496_; 
v___x_3494_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__3));
v___x_3495_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_AC_0__Lean_Meta_Tactic_BVDecide_Normalize_VarStateM_computeCoefficients_go___closed__6);
v___x_3496_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3489_, v_options_3488_, v___x_3495_);
if (v___x_3496_ == 0)
{
lean_dec_ref(v_type_3481_);
goto v___jp_3491_;
}
else
{
lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___y_3502_; uint8_t v___y_3503_; 
lean_inc_ref(v_type_3484_);
v___x_3497_ = l_Lean_MessageData_ofExpr(v_type_3484_);
v___x_3498_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___closed__3);
v___x_3499_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3499_, 0, v___x_3497_);
lean_ctor_set(v___x_3499_, 1, v___x_3498_);
v___x_3500_ = l_Lean_MessageData_ofExpr(v_type_3481_);
v___x_3501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3501_, 0, v___x_3499_);
lean_ctor_set(v___x_3501_, 1, v___x_3500_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___redArg(v___x_3494_, v___x_3501_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
v___y_3502_ = _res.v0;
v___y_3503_ = _res.v1;
}
if (v___y_3503_ == 0)
{
lean_object* v___x_3504_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__2(v___x_3469_, v___f_3485_, v___y_3502_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
v___x_3504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3504_, 0, _res.v0);
}
v___y_3458_ = v___x_3504_;
goto v___jp_3457_;
}
else
{
uint8_t v_tag_3505_; 
lean_dec_ref(v___f_3485_);
lean_dec(v_a_3443_);
lean_dec_ref(v_config_3442_);
v_tag_3505_ = 1;
struct lean_results_1 _res = {v___y_3502_, v_tag_3505_};
return _res;
}
}
}
v___jp_3491_:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; 
v___x_3492_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__2(v___x_3469_, v___f_3485_, v___x_3492_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
v___x_3493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3493_, 0, _res.v0);
}
v___y_3458_ = v___x_3493_;
goto v___jp_3457_;
}
}
else
{
lean_object* v___x_3506_; lean_object* v___x_3507_; 
lean_dec_ref(v___f_3485_);
v___x_3506_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___lam__1(v_snd_3471_, v___y_3479_, v___x_3477_, v___x_3506_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
v___x_3507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3507_, 0, _res.v0);
}
v___y_3458_ = v___x_3507_;
goto v___jp_3457_;
}
}
else
{
lean_object* v___y_3508_; uint8_t v___y_3509_; 
lean_inc_ref(v_value_3482_);
lean_dec(v___y_3479_);
lean_dec(v_a_3443_);
lean_dec_ref(v_config_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_3482_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
v___y_3508_ = _res.v0;
v___y_3509_ = _res.v1;
}
if (v___y_3509_ == 0)
{
lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3513_; 
lean_dec(v___y_3508_);
v___x_3510_ = lean_box(v___x_3469_);
v___x_3511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3511_, 0, v___x_3510_);
if (v_isShared_3474_ == 0)
{
lean_ctor_set(v___x_3473_, 0, v___x_3511_);
v___x_3513_ = v___x_3473_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v___x_3511_);
lean_ctor_set(v_reuseFailAlloc_3515_, 1, v_snd_3471_);
v___x_3513_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
uint8_t v_tag_3514_; 
v_tag_3514_ = 0;
struct lean_results_1 _res = {v___x_3513_, v_tag_3514_};
return _res;
}
}
else
{
uint8_t v_tag_3516_; 
lean_del_object(v___x_3473_);
lean_dec(v_snd_3471_);
v_tag_3516_ = 1;
struct lean_results_1 _res = {v___y_3508_, v_tag_3516_};
return _res;
}
}
}
else
{
uint8_t v_tag_3517_; 
lean_del_object(v___x_3473_);
lean_dec(v_snd_3471_);
lean_dec(v_a_3443_);
lean_dec_ref(v_config_3442_);
v_tag_3517_ = 1;
struct lean_results_1 _res = {v___y_3479_, v_tag_3517_};
return _res;
}
}
}
v___jp_3457_:
{
if (lean_ptr_tag(v___y_3458_) == 0)
{
lean_object* v_a_3459_; 
v_a_3459_ = lean_ctor_get(v___y_3458_, 0);
lean_inc(v_a_3459_);
lean_dec_ref_known(v___y_3458_, 1);
if (lean_obj_tag(v_a_3459_) == 0)
{
lean_object* v_a_3460_; uint8_t v_tag_3461_; 
lean_dec(v_a_3443_);
lean_dec_ref(v_config_3442_);
v_a_3460_ = lean_ctor_get(v_a_3459_, 0);
lean_inc(v_a_3460_);
lean_dec_ref_known(v_a_3459_, 1);
v_tag_3461_ = 0;
struct lean_results_1 _res = {v_a_3460_, v_tag_3461_};
return _res;
}
else
{
lean_object* v_a_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; 
v_a_3462_ = lean_ctor_get(v_a_3459_, 0);
lean_inc(v_a_3462_);
lean_dec_ref_known(v_a_3459_, 1);
v___x_3463_ = lean_unsigned_to_nat(1u);
v___x_3464_ = lean_nat_add(v_a_3443_, v___x_3463_);
lean_dec(v_a_3443_);
v_a_3443_ = v___x_3464_;
v_b_3444_ = v_a_3462_;
goto _start;
}
}
else
{
lean_object* v_a_3467_; uint8_t v_tag_3468_; 
lean_dec(v_a_3443_);
lean_dec_ref(v_config_3442_);
v_a_3467_ = lean_ctor_get(v___y_3458_, 0);
lean_inc(v_a_3467_);
lean_dec_ref_known(v___y_3458_, 1);
v_tag_3468_ = 1;
struct lean_results_1 _res = {v_a_3467_, v_tag_3468_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_3520_ = _args[0];
lean_object* v___x_3521_ = _args[1];
lean_object* v_config_3522_ = _args[2];
lean_object* v_a_3523_ = _args[3];
lean_object* v_b_3524_ = _args[4];
lean_object* v___y_3525_ = _args[5];
lean_object* v___y_3526_ = _args[6];
lean_object* v___y_3527_ = _args[7];
lean_object* v___y_3528_ = _args[8];
lean_object* v___y_3529_ = _args[9];
lean_object* v___y_3530_ = _args[10];
lean_object* v___y_3531_ = _args[11];
lean_object* v___y_3532_ = _args[12];
lean_object* v___y_3533_ = _args[13];
lean_object* v___y_3534_ = _args[14];
lean_object* v___y_3535_ = _args[15];
lean_object* v___y_3536_ = _args[16];
_start:
{
lean_object* v_res_3537_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg(v_upperBound_3520_, v___x_3521_, v_config_3522_, v_a_3523_, v_b_3524_, v___y_3525_, v___y_3526_, v___y_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_);
v_res_3537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3537_, 0, _res.v0);
}
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3534_);
lean_dec(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec(v___y_3531_);
lean_dec_ref(v___y_3530_);
lean_dec(v___y_3529_);
lean_dec_ref(v___y_3528_);
lean_dec(v___y_3527_);
lean_dec(v___y_3526_);
lean_dec_ref(v___y_3525_);
lean_dec_ref(v___x_3521_);
lean_dec(v_upperBound_3520_);
return v_res_3537_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__0(lean_object* v_config_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_){
_start:
{
lean_object* v___x_3551_; lean_object* v_hypotheses_3552_; lean_object* v___x_3553_; lean_object* v_newHyps_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___y_3558_; uint8_t v___y_3559_; 
v___x_3551_ = lean_st_ref_get(v___y_3540_);
v_hypotheses_3552_ = lean_ctor_get(v___x_3551_, 3);
lean_inc_ref(v_hypotheses_3552_);
lean_dec(v___x_3551_);
v___x_3553_ = lean_array_get_size(v_hypotheses_3552_);
v_newHyps_3554_ = lean_mk_empty_array_with_capacity(v___x_3553_);
v___x_3555_ = lean_unsigned_to_nat(0u);
v___x_3556_ = lean_box(0);
v___x_3557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3557_, 0, v___x_3556_);
lean_ctor_set(v___x_3557_, 1, v_newHyps_3554_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg(v___x_3553_, v_hypotheses_3552_, v_config_3538_, v___x_3555_, v___x_3557_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_);
v___y_3558_ = _res.v0;
v___y_3559_ = _res.v1;
}
lean_dec_ref(v_hypotheses_3552_);
if (v___y_3559_ == 0)
{
lean_object* v_fst_3560_; 
v_fst_3560_ = lean_ctor_get(v___y_3558_, 0);
if (!lean_is_scalar(v_fst_3560_))
{
lean_object* v_val_3580_; uint8_t v_tag_3581_; 
lean_inc_ref(v_fst_3560_);
lean_dec(v___y_3558_);
v_val_3580_ = lean_ctor_get(v_fst_3560_, 0);
lean_inc(v_val_3580_);
lean_dec_ref_known(v_fst_3560_, 1);
v_tag_3581_ = 0;
struct lean_results_1 _res = {v_val_3580_, v_tag_3581_};
return _res;
}
else
{
lean_object* v_snd_3561_; lean_object* v___x_3562_; lean_object* v_caches_3563_; lean_object* v_typeAnalysis_3564_; lean_object* v_target_3565_; uint8_t v_didChange_3566_; lean_object* v_eprBvProblem_3567_; lean_object* v___x_3569_; uint8_t v_isShared_3570_; uint8_t v_isSharedCheck_3578_; 
v_snd_3561_ = lean_ctor_get(v___y_3558_, 1);
lean_inc(v_snd_3561_);
lean_dec(v___y_3558_);
v___x_3562_ = lean_st_ref_take(v___y_3540_);
v_caches_3563_ = lean_ctor_get(v___x_3562_, 0);
v_typeAnalysis_3564_ = lean_ctor_get(v___x_3562_, 1);
v_target_3565_ = lean_ctor_get(v___x_3562_, 2);
v_didChange_3566_ = lean_ctor_get_uint8(v___x_3562_, sizeof(void*)*5);
v_eprBvProblem_3567_ = lean_ctor_get(v___x_3562_, 4);
v_isSharedCheck_3578_ = !lean_is_exclusive(v___x_3562_);
if (v_isSharedCheck_3578_ == 0)
{
lean_object* v_unused_3579_; 
v_unused_3579_ = lean_ctor_get(v___x_3562_, 3);
lean_dec(v_unused_3579_);
v___x_3569_ = v___x_3562_;
v_isShared_3570_ = v_isSharedCheck_3578_;
goto v_resetjp_3568_;
}
else
{
lean_inc(v_eprBvProblem_3567_);
lean_inc(v_target_3565_);
lean_inc(v_typeAnalysis_3564_);
lean_inc(v_caches_3563_);
lean_dec(v___x_3562_);
v___x_3569_ = lean_box(0);
v_isShared_3570_ = v_isSharedCheck_3578_;
goto v_resetjp_3568_;
}
v_resetjp_3568_:
{
lean_object* v___x_3572_; 
if (v_isShared_3570_ == 0)
{
lean_ctor_set(v___x_3569_, 3, v_snd_3561_);
v___x_3572_ = v___x_3569_;
goto v_reusejp_3571_;
}
else
{
lean_object* v_reuseFailAlloc_3577_; 
v_reuseFailAlloc_3577_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3577_, 0, v_caches_3563_);
lean_ctor_set(v_reuseFailAlloc_3577_, 1, v_typeAnalysis_3564_);
lean_ctor_set(v_reuseFailAlloc_3577_, 2, v_target_3565_);
lean_ctor_set(v_reuseFailAlloc_3577_, 3, v_snd_3561_);
lean_ctor_set(v_reuseFailAlloc_3577_, 4, v_eprBvProblem_3567_);
lean_ctor_set_uint8(v_reuseFailAlloc_3577_, sizeof(void*)*5, v_didChange_3566_);
v___x_3572_ = v_reuseFailAlloc_3577_;
goto v_reusejp_3571_;
}
v_reusejp_3571_:
{
lean_object* v___x_3573_; uint8_t v___x_3574_; uint8_t v_tag_3575_; lean_object* v___x_3576_; 
v___x_3573_ = lean_st_ref_put(v___y_3540_, v___x_3572_);
v___x_3574_ = 0;
v_tag_3575_ = 0;
v___x_3576_ = lean_box(v___x_3574_);
struct lean_results_1 _res = {v___x_3576_, v_tag_3575_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3582_; 
v_tag_3582_ = 1;
struct lean_results_1 _res = {v___y_3558_, v_tag_3582_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__0___boxed(lean_object* v_config_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_){
_start:
{
lean_object* v_res_3596_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__0(v_config_3583_, v___y_3584_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_);
v_res_3596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3596_, 0, _res.v0);
}
lean_dec(v___y_3594_);
lean_dec_ref(v___y_3593_);
lean_dec(v___y_3592_);
lean_dec_ref(v___y_3591_);
lean_dec(v___y_3590_);
lean_dec_ref(v___y_3589_);
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
lean_dec(v___y_3586_);
lean_dec(v___y_3585_);
lean_dec_ref(v___y_3584_);
return v_res_3596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__1(lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_){
_start:
{
lean_object* v_config_3609_; lean_object* v_maxSteps_3610_; lean_object* v___x_3611_; lean_object* v_config_3612_; lean_object* v___f_3613_; lean_object* v___x_3614_; lean_object* v_target_3615_; lean_object* v___x_3616_; 
v_config_3609_ = lean_ctor_get(v___y_3597_, 0);
v_maxSteps_3610_ = lean_ctor_get(v_config_3609_, 1);
v___x_3611_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_3610_);
v_config_3612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_config_3612_, 0, v_maxSteps_3610_);
lean_ctor_set(v_config_3612_, 1, v___x_3611_);
v___f_3613_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__0___boxed), 13, 1);
lean_closure_set(v___f_3613_, 0, v_config_3612_);
v___x_3614_ = lean_st_ref_get(v___y_3598_);
v_target_3615_ = lean_ctor_get(v___x_3614_, 2);
lean_inc_ref(v_target_3615_);
lean_dec(v___x_3614_);
v___x_3616_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_3615_);
lean_dec_ref(v_target_3615_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__2___redArg(v___x_3616_, v___f_3613_, v___y_3597_, v___y_3598_, v___y_3599_, v___y_3600_, v___y_3601_, v___y_3602_, v___y_3603_, v___y_3604_, v___y_3605_, v___y_3606_, v___y_3607_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__1___boxed(lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_){
_start:
{
lean_object* v_res_3631_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__1(v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_, v___y_3629_);
v_res_3631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3631_, 0, _res.v0);
}
lean_dec(v___y_3629_);
lean_dec_ref(v___y_3628_);
lean_dec(v___y_3627_);
lean_dec_ref(v___y_3626_);
lean_dec(v___y_3625_);
lean_dec_ref(v___y_3624_);
lean_dec(v___y_3623_);
lean_dec_ref(v___y_3622_);
lean_dec(v___y_3621_);
lean_dec(v___y_3620_);
lean_dec_ref(v___y_3619_);
return v_res_3631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0(lean_object* v_cls_3640_, lean_object* v_msg_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___redArg(v_cls_3640_, v_msg_3641_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0___boxed(lean_object* v_cls_3656_, lean_object* v_msg_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_){
_start:
{
lean_object* v_res_3670_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__0(v_cls_3656_, v_msg_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_);
v_res_3670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3670_, 0, _res.v0);
}
lean_dec(v___y_3668_);
lean_dec_ref(v___y_3667_);
lean_dec(v___y_3666_);
lean_dec_ref(v___y_3665_);
lean_dec(v___y_3664_);
lean_dec_ref(v___y_3663_);
lean_dec(v___y_3662_);
lean_dec_ref(v___y_3661_);
lean_dec(v___y_3660_);
lean_dec(v___y_3659_);
lean_dec_ref(v___y_3658_);
return v_res_3670_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1(lean_object* v_upperBound_3671_, lean_object* v___x_3672_, lean_object* v_config_3673_, lean_object* v_inst_3674_, lean_object* v_R_3675_, lean_object* v_a_3676_, lean_object* v_b_3677_, lean_object* v_c_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___redArg(v_upperBound_3671_, v___x_3672_, v_config_3673_, v_a_3676_, v_b_3677_, v___y_3679_, v___y_3680_, v___y_3681_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_3693_ = _args[0];
lean_object* v___x_3694_ = _args[1];
lean_object* v_config_3695_ = _args[2];
lean_object* v_inst_3696_ = _args[3];
lean_object* v_R_3697_ = _args[4];
lean_object* v_a_3698_ = _args[5];
lean_object* v_b_3699_ = _args[6];
lean_object* v_c_3700_ = _args[7];
lean_object* v___y_3701_ = _args[8];
lean_object* v___y_3702_ = _args[9];
lean_object* v___y_3703_ = _args[10];
lean_object* v___y_3704_ = _args[11];
lean_object* v___y_3705_ = _args[12];
lean_object* v___y_3706_ = _args[13];
lean_object* v___y_3707_ = _args[14];
lean_object* v___y_3708_ = _args[15];
lean_object* v___y_3709_ = _args[16];
lean_object* v___y_3710_ = _args[17];
lean_object* v___y_3711_ = _args[18];
lean_object* v___y_3712_ = _args[19];
_start:
{
lean_object* v_res_3713_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass_spec__1(v_upperBound_3693_, v___x_3694_, v_config_3695_, v_inst_3696_, v_R_3697_, v_a_3698_, v_b_3699_, v_c_3700_, v___y_3701_, v___y_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_);
v_res_3713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3713_, 0, _res.v0);
}
lean_dec(v___y_3711_);
lean_dec_ref(v___y_3710_);
lean_dec(v___y_3709_);
lean_dec_ref(v___y_3708_);
lean_dec(v___y_3707_);
lean_dec_ref(v___y_3706_);
lean_dec(v___y_3705_);
lean_dec_ref(v___y_3704_);
lean_dec(v___y_3703_);
lean_dec(v___y_3702_);
lean_dec_ref(v___y_3701_);
lean_dec_ref(v___x_3694_);
lean_dec(v_upperBound_3693_);
return v_res_3713_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_AC_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_AC_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_AC_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_AC_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(builtin);
}
#ifdef __cplusplus
}
#endif
