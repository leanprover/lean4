// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.MBTC
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.CastLike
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
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_SplitInfo_beq(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_array_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getRoot_x3f(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Canon_isSupport(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_lt(lean_object*, lean_object*);
uint64_t l_Lean_Meta_Grind_SplitInfo_hash(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isCongrRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isInstanceReducibleCore(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(lean_object*);
uint8_t l_Lean_Expr_isEq(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isKnownCaseSplit___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SplitInfo_lt___boxed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addSplitCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_Meta_Grind_SplitInfo_lt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey___closed__0_value;
LEAN_EXPORT uint64_t l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey_hash(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey_hash___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "__grind_main_arg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__0_value),LEAN_SCALAR_PTR_LITERAL(105, 28, 25, 170, 231, 254, 59, 65)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "__grind_other_arg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 27, 42, 236, 138, 38, 28, 251)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "mbtc"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(6, 3, 200, 238, 83, 121, 101, 214)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " @ "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__9_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(241, 58, 101, 243, 41, 236, 253, 51)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_mbtc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_SplitInfo_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mbtc___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mbtc___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mbtc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey_beq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = lean_expr_eqv(v_x_1_, v_x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey_beq___boxed(lean_object* v_x_4_, lean_object* v_x_5_){
_start:
{
uint8_t v_res_6_; lean_object* v_r_7_; 
v_res_6_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instBEqKey_beq(v_x_4_, v_x_5_);
lean_dec_ref(v_x_5_);
lean_dec_ref(v_x_4_);
v_r_7_ = lean_box(v_res_6_);
return v_r_7_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey_hash(lean_object* v_t_10_){
_start:
{
uint64_t v___x_11_; 
v___x_11_ = l_Lean_Expr_hash(v_t_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey_hash___boxed(lean_object* v_t_12_){
_start:
{
uint64_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_instHashableKey_hash(v_t_12_);
lean_dec_ref(v_t_12_);
v_r_14_ = lean_box_uint64(v_res_13_);
return v_r_14_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__2(void){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_20_ = lean_box(0);
v___x_21_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__1));
v___x_22_ = l_Lean_mkConst(v___x_21_, v___x_20_);
return v___x_22_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark(void){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__2, &l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark___closed__2);
return v___x_23_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__2(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_box(0);
v___x_28_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__1));
v___x_29_ = l_Lean_mkConst(v___x_28_, v___x_27_);
return v___x_29_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark(void){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__2, &l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark___closed__2);
return v___x_30_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(lean_object* v_upperBound_31_, lean_object* v_i_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_b_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
lean_object* v_a_42_; uint8_t v___x_47_; 
v___x_47_ = lean_nat_dec_lt(v_a_34_, v_upperBound_31_);
if (v___x_47_ == 0)
{
uint8_t v_tag_48_; 
lean_dec(v_a_34_);
v_tag_48_ = 0;
struct lean_results_1 _res = {v_b_35_, v_tag_48_};
return _res;
}
else
{
uint8_t v___x_49_; 
v___x_49_ = lean_nat_dec_eq(v_i_32_, v_a_34_);
if (v___x_49_ == 0)
{
lean_object* v_paramInfo_50_; lean_object* v___x_51_; lean_object* v___y_52_; uint8_t v___y_53_; 
v_paramInfo_50_ = lean_ctor_get(v_a_33_, 0);
v___x_51_ = lean_array_fget_borrowed(v_b_35_, v_a_34_);
lean_inc(v___x_51_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_isSupport(v_paramInfo_50_, v_a_34_, v___x_51_, v___y_36_, v___y_37_, v___y_38_, v___y_39_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
uint8_t v___x_54_; 
v___x_54_ = lean_unbox(v___y_52_);
lean_dec(v___y_52_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark;
v___x_56_ = lean_array_fset(v_b_35_, v_a_34_, v___x_55_);
v_a_42_ = v___x_56_;
goto v___jp_41_;
}
else
{
v_a_42_ = v_b_35_;
goto v___jp_41_;
}
}
else
{
uint8_t v_tag_57_; 
lean_dec_ref(v_b_35_);
lean_dec(v_a_34_);
v_tag_57_ = 1;
struct lean_results_1 _res = {v___y_52_, v_tag_57_};
return _res;
}
}
else
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark;
v___x_59_ = lean_array_fset(v_b_35_, v_a_34_, v___x_58_);
v_a_42_ = v___x_59_;
goto v___jp_41_;
}
}
v___jp_41_:
{
lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_43_ = lean_unsigned_to_nat(1u);
v___x_44_ = lean_nat_add(v_a_34_, v___x_43_);
lean_dec(v_a_34_);
v_a_34_ = v___x_44_;
v_b_35_ = v_a_42_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg___boxed(lean_object* v_upperBound_60_, lean_object* v_i_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_b_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(v_upperBound_60_, v_i_61_, v_a_62_, v_a_63_, v_b_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec_ref(v_a_62_);
lean_dec(v_i_61_);
lean_dec(v_upperBound_60_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(lean_object* v_e_73_, lean_object* v_i_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_){
_start:
{
lean_object* v_f_81_; lean_object* v_args_82_; lean_object* v___y_83_; lean_object* v___y_84_; lean_object* v___y_85_; lean_object* v___y_86_; lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_98_ = l_Lean_Expr_getAppFn(v_e_73_);
v___x_99_ = l_Lean_Expr_isApp(v_e_73_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; 
v___x_100_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v_f_81_ = v___x_98_;
v_args_82_ = v___x_100_;
v___y_83_ = v_a_75_;
v___y_84_ = v_a_76_;
v___y_85_ = v_a_77_;
v___y_86_ = v_a_78_;
goto v___jp_80_;
}
else
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = l_Lean_Expr_getAppNumArgs(v_e_73_);
v___x_102_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_101_, v_e_73_);
lean_dec(v___x_101_);
v_f_81_ = v___x_98_;
v_args_82_ = v___x_102_;
v___y_83_ = v_a_75_;
v___y_84_ = v_a_76_;
v___y_85_ = v_a_77_;
v___y_86_ = v_a_78_;
goto v___jp_80_;
}
v___jp_80_:
{
lean_object* v___x_87_; lean_object* v___y_88_; uint8_t v___y_89_; 
v___x_87_ = lean_box(0);
lean_inc_ref(v_f_81_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_81_, v___x_87_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
v___y_88_ = _res.v0;
v___y_89_ = _res.v1;
}
if (v___y_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___y_92_; uint8_t v___y_93_; 
v___x_90_ = lean_array_get_size(v_args_82_);
v___x_91_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(v___x_90_, v_i_74_, v___y_88_, v___x_91_, v_args_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
v___y_92_ = _res.v0;
v___y_93_ = _res.v1;
}
lean_dec(v___y_88_);
if (v___y_93_ == 0)
{
lean_object* v___x_94_; uint8_t v_tag_95_; 
v___x_94_ = l_Lean_mkAppN(v_f_81_, v___y_92_);
lean_dec(v___y_92_);
v_tag_95_ = 0;
struct lean_results_1 _res = {v___x_94_, v_tag_95_};
return _res;
}
else
{
uint8_t v_tag_96_; 
lean_dec_ref(v_f_81_);
v_tag_96_ = 1;
struct lean_results_1 _res = {v___y_92_, v_tag_96_};
return _res;
}
}
else
{
uint8_t v_tag_97_; 
lean_dec_ref(v_args_82_);
lean_dec_ref(v_f_81_);
v_tag_97_ = 1;
struct lean_results_1 _res = {v___y_88_, v_tag_97_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___boxed(lean_object* v_e_103_, lean_object* v_i_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(v_e_103_, v_i_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_i_104_);
lean_dec_ref(v_e_103_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0(lean_object* v_upperBound_111_, lean_object* v_i_112_, lean_object* v_a_113_, lean_object* v___x_114_, lean_object* v_inst_115_, lean_object* v_R_116_, lean_object* v_a_117_, lean_object* v_b_118_, lean_object* v_c_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(v_upperBound_111_, v_i_112_, v_a_113_, v_a_117_, v_b_118_, v___y_120_, v___y_121_, v___y_122_, v___y_123_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___boxed(lean_object* v_upperBound_127_, lean_object* v_i_128_, lean_object* v_a_129_, lean_object* v___x_130_, lean_object* v_inst_131_, lean_object* v_R_132_, lean_object* v_a_133_, lean_object* v_b_134_, lean_object* v_c_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0(v_upperBound_127_, v_i_128_, v_a_129_, v___x_130_, v_inst_131_, v_R_132_, v_a_133_, v_b_134_, v_c_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___x_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_i_128_);
lean_dec(v_upperBound_127_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(lean_object* v_a_142_, lean_object* v_b_143_, lean_object* v_i_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v_arg_152_; lean_object* v_app_153_; lean_object* v_arg_154_; lean_object* v_app_155_; lean_object* v_fst_157_; lean_object* v_snd_158_; uint8_t v___x_171_; 
v_arg_152_ = lean_ctor_get(v_a_142_, 0);
lean_inc_ref(v_arg_152_);
v_app_153_ = lean_ctor_get(v_a_142_, 1);
lean_inc_ref(v_app_153_);
lean_dec_ref(v_a_142_);
v_arg_154_ = lean_ctor_get(v_b_143_, 0);
lean_inc_ref(v_arg_154_);
v_app_155_ = lean_ctor_get(v_b_143_, 1);
lean_inc_ref(v_app_155_);
lean_dec_ref(v_b_143_);
v___x_171_ = lean_expr_lt(v_arg_152_, v_arg_154_);
if (v___x_171_ == 0)
{
v_fst_157_ = v_arg_154_;
v_snd_158_ = v_arg_152_;
goto v___jp_156_;
}
else
{
v_fst_157_ = v_arg_152_;
v_snd_158_ = v_arg_154_;
goto v___jp_156_;
}
v___jp_156_:
{
lean_object* v___y_159_; uint8_t v___y_160_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_fst_157_, v_snd_158_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v___y_159_ = _res.v0;
v___y_160_ = _res.v1;
}
if (v___y_160_ == 0)
{
lean_object* v___y_161_; uint8_t v___y_162_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___y_159_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v___y_161_ = _res.v0;
v___y_162_ = _res.v1;
}
if (v___y_162_ == 0)
{
lean_object* v___y_163_; uint8_t v___y_164_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_161_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v___y_163_ = _res.v0;
v___y_164_ = _res.v1;
}
if (v___y_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v_tag_167_; 
lean_inc(v_i_144_);
lean_inc_ref(v_app_155_);
lean_inc_ref(v_app_153_);
v___x_165_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_165_, 0, v_app_153_);
lean_ctor_set(v___x_165_, 1, v_app_155_);
lean_ctor_set(v___x_165_, 2, v_i_144_);
v___x_166_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_166_, 0, v_app_153_);
lean_ctor_set(v___x_166_, 1, v_app_155_);
lean_ctor_set(v___x_166_, 2, v_i_144_);
lean_ctor_set(v___x_166_, 3, v___y_163_);
lean_ctor_set(v___x_166_, 4, v___x_165_);
v_tag_167_ = 0;
struct lean_results_1 _res = {v___x_166_, v_tag_167_};
return _res;
}
else
{
uint8_t v_tag_168_; 
lean_dec_ref(v_app_155_);
lean_dec_ref(v_app_153_);
lean_dec(v_i_144_);
v_tag_168_ = 1;
struct lean_results_1 _res = {v___y_163_, v_tag_168_};
return _res;
}
}
else
{
uint8_t v_tag_169_; 
lean_dec_ref(v_app_155_);
lean_dec_ref(v_app_153_);
lean_dec(v_i_144_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___y_161_, v_tag_169_};
return _res;
}
}
else
{
uint8_t v_tag_170_; 
lean_dec_ref(v_app_155_);
lean_dec_ref(v_app_153_);
lean_dec(v_i_144_);
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_159_, v_tag_170_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg___boxed(lean_object* v_a_172_, lean_object* v_b_173_, lean_object* v_i_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v_res_182_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(v_a_172_, v_b_173_, v_i_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
lean_dec(v_a_180_);
lean_dec_ref(v_a_179_);
lean_dec(v_a_178_);
lean_dec_ref(v_a_177_);
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
return v_res_182_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate(lean_object* v_a_183_, lean_object* v_b_184_, lean_object* v_i_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(v_a_183_, v_b_184_, v_i_185_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___boxed(lean_object* v_a_199_, lean_object* v_b_200_, lean_object* v_i_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate(v_a_199_, v_b_200_, v_i_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
lean_dec(v_a_207_);
lean_dec_ref(v_a_206_);
lean_dec(v_a_205_);
lean_dec_ref(v_a_204_);
lean_dec(v_a_203_);
lean_dec(v_a_202_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(lean_object* v_declName_214_, lean_object* v___y_215_){
_start:
{
lean_object* v___x_217_; lean_object* v_env_218_; uint8_t v___x_219_; uint8_t v_tag_220_; lean_object* v___x_221_; 
v___x_217_ = lean_st_ref_get(v___y_215_);
v_env_218_ = lean_ctor_get(v___x_217_, 0);
lean_inc_ref(v_env_218_);
lean_dec(v___x_217_);
v___x_219_ = l_Lean_isInstanceReducibleCore(v_env_218_, v_declName_214_);
lean_dec_ref(v_env_218_);
v_tag_220_ = 0;
v___x_221_ = lean_box(v___x_219_);
struct lean_results_1 _res = {v___x_221_, v_tag_220_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg___boxed(lean_object* v_declName_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(v_declName_222_, v___y_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v___y_223_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0(lean_object* v_declName_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
return l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(v_declName_226_, v___y_228_);
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___boxed(lean_object* v_declName_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0(v_declName_232_, v___y_233_, v___y_234_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
return v_res_236_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(lean_object* v_f_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
if (lean_ptr_tag(v_f_237_) == 4)
{
lean_object* v_declName_241_; 
v_declName_241_ = lean_ctor_get(v_f_237_, 0);
lean_inc(v_declName_241_);
lean_dec_ref_known(v_f_237_, 2);
return l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(v_declName_241_, v_a_239_);
}
else
{
uint8_t v___x_244_; uint8_t v_tag_245_; lean_object* v___x_246_; 
lean_dec_ref(v_f_237_);
v___x_244_ = 0;
v_tag_245_ = 0;
v___x_246_ = lean_box(v___x_244_);
struct lean_results_1 _res = {v___x_246_, v_tag_245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance___boxed(lean_object* v_f_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v_f_247_, v_a_248_, v_a_249_);
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(lean_object* v_as_252_, size_t v_lo_253_, size_t v_hi_254_, size_t v_i_255_, size_t v_k_256_){
_start:
{
lean_object* v___y_258_; uint8_t v___x_270_; 
v___x_270_ = lean_usize_dec_lt(v_k_256_, v_hi_254_);
if (v___x_270_ == 0)
{
uint8_t v___x_271_; 
v___x_271_ = lean_usize_dec_eq(v_lo_253_, v_hi_254_);
if (v___x_271_ == 0)
{
lean_object* v_as_272_; uint8_t v___x_273_; 
v_as_272_ = lean_array_uswap(v_as_252_, v_i_255_, v_hi_254_);
v___x_273_ = lean_usize_dec_le(v_hi_254_, v_i_255_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; size_t v___x_275_; size_t v___x_276_; 
v___x_274_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_as_272_, v_lo_253_, v_i_255_, v_lo_253_, v_lo_253_);
v___x_275_ = ((size_t)1ULL);
v___x_276_ = lean_usize_add(v_i_255_, v___x_275_);
v_as_252_ = v___x_274_;
v_lo_253_ = v___x_276_;
v_i_255_ = v___x_276_;
v_k_256_ = v___x_276_;
goto _start;
}
else
{
return v_as_272_;
}
}
else
{
return v_as_252_;
}
}
else
{
uint8_t v___x_278_; 
v___x_278_ = lean_usize_dec_eq(v_k_256_, v_lo_253_);
if (v___x_278_ == 0)
{
v___y_258_ = v_as_252_;
goto v___jp_257_;
}
else
{
size_t v___x_279_; size_t v___x_280_; size_t v___x_281_; size_t v_mid_282_; lean_object* v___y_284_; lean_object* v___y_290_; lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_279_ = lean_usize_sub(v_hi_254_, v_lo_253_);
v___x_280_ = ((size_t)1ULL);
v___x_281_ = lean_usize_shift_right(v___x_279_, v___x_280_);
v_mid_282_ = lean_usize_add(v_lo_253_, v___x_281_);
v___x_295_ = lean_array_uget_borrowed(v_as_252_, v_mid_282_);
v___x_296_ = lean_array_uget_borrowed(v_as_252_, v_lo_253_);
v___x_297_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_295_, v___x_296_);
if (v___x_297_ == 0)
{
v___y_290_ = v_as_252_;
goto v___jp_289_;
}
else
{
lean_object* v___x_298_; 
v___x_298_ = lean_array_uswap(v_as_252_, v_lo_253_, v_mid_282_);
v___y_290_ = v___x_298_;
goto v___jp_289_;
}
v___jp_283_:
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = lean_array_uget_borrowed(v___y_284_, v_mid_282_);
v___x_286_ = lean_array_uget_borrowed(v___y_284_, v_hi_254_);
v___x_287_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_285_, v___x_286_);
if (v___x_287_ == 0)
{
v___y_258_ = v___y_284_;
goto v___jp_257_;
}
else
{
lean_object* v___x_288_; 
v___x_288_ = lean_array_uswap(v___y_284_, v_mid_282_, v_hi_254_);
v___y_258_ = v___x_288_;
goto v___jp_257_;
}
}
v___jp_289_:
{
lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_291_ = lean_array_uget_borrowed(v___y_290_, v_hi_254_);
v___x_292_ = lean_array_uget_borrowed(v___y_290_, v_lo_253_);
v___x_293_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_291_, v___x_292_);
if (v___x_293_ == 0)
{
v___y_284_ = v___y_290_;
goto v___jp_283_;
}
else
{
lean_object* v___x_294_; 
v___x_294_ = lean_array_uswap(v___y_290_, v_lo_253_, v_hi_254_);
v___y_284_ = v___x_294_;
goto v___jp_283_;
}
}
}
}
v___jp_257_:
{
lean_object* v___x_259_; lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_259_ = lean_array_uget_borrowed(v___y_258_, v_k_256_);
v___x_260_ = lean_array_uget_borrowed(v___y_258_, v_hi_254_);
v___x_261_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_259_, v___x_260_);
if (v___x_261_ == 0)
{
size_t v___x_262_; size_t v___x_263_; 
v___x_262_ = ((size_t)1ULL);
v___x_263_ = lean_usize_add(v_k_256_, v___x_262_);
v_as_252_ = v___y_258_;
v_k_256_ = v___x_263_;
goto _start;
}
else
{
lean_object* v___x_265_; size_t v___x_266_; size_t v___x_267_; size_t v___x_268_; 
v___x_265_ = lean_array_uswap(v___y_258_, v_i_255_, v_k_256_);
v___x_266_ = ((size_t)1ULL);
v___x_267_ = lean_usize_add(v_i_255_, v___x_266_);
v___x_268_ = lean_usize_add(v_k_256_, v___x_266_);
v_as_252_ = v___x_265_;
v_i_255_ = v___x_267_;
v_k_256_ = v___x_268_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg___boxed(lean_object* v_as_299_, lean_object* v_lo_300_, lean_object* v_hi_301_, lean_object* v_i_302_, lean_object* v_k_303_){
_start:
{
size_t v_lo_boxed_304_; size_t v_hi_boxed_305_; size_t v_i_boxed_306_; size_t v_k_boxed_307_; lean_object* v_res_308_; 
v_lo_boxed_304_ = lean_unbox_usize(v_lo_300_);
lean_dec(v_lo_300_);
v_hi_boxed_305_ = lean_unbox_usize(v_hi_301_);
lean_dec(v_hi_301_);
v_i_boxed_306_ = lean_unbox_usize(v_i_302_);
lean_dec(v_i_302_);
v_k_boxed_307_ = lean_unbox_usize(v_k_303_);
lean_dec(v_k_303_);
v_res_308_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_as_299_, v_lo_boxed_304_, v_hi_boxed_305_, v_i_boxed_306_, v_k_boxed_307_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(lean_object* v_as_309_, size_t v_sz_310_, size_t v_i_311_, lean_object* v_b_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
uint8_t v___x_324_; 
v___x_324_ = lean_usize_dec_lt(v_i_311_, v_sz_310_);
if (v___x_324_ == 0)
{
uint8_t v_tag_325_; 
v_tag_325_ = 0;
struct lean_results_1 _res = {v_b_312_, v_tag_325_};
return _res;
}
else
{
lean_object* v___x_326_; lean_object* v_a_327_; lean_object* v___y_328_; uint8_t v___y_329_; 
v___x_326_ = lean_box(0);
v_a_327_ = lean_array_uget_borrowed(v_as_309_, v_i_311_);
lean_inc(v_a_327_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addSplitCandidate(v_a_327_, v___y_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
if (v___y_329_ == 0)
{
size_t v___x_330_; size_t v___x_331_; 
lean_dec(v___y_328_);
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_add(v_i_311_, v___x_330_);
v_i_311_ = v___x_331_;
v_b_312_ = v___x_326_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_328_, v___y_329_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9___boxed(lean_object* v_as_334_, lean_object* v_sz_335_, lean_object* v_i_336_, lean_object* v_b_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
size_t v_sz_boxed_349_; size_t v_i_boxed_350_; lean_object* v_res_351_; 
v_sz_boxed_349_ = lean_unbox_usize(v_sz_335_);
lean_dec(v_sz_335_);
v_i_boxed_350_ = lean_unbox_usize(v_i_336_);
lean_dec(v_i_336_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(v_as_334_, v_sz_boxed_349_, v_i_boxed_350_, v_b_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v_res_351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_351_, 0, _res.v0);
}
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v___y_342_);
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_339_);
lean_dec(v___y_338_);
lean_dec_ref(v_as_334_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
if (!lean_is_scalar(v_x_353_))
{
lean_object* v_key_354_; lean_object* v_tail_355_; lean_object* v___x_356_; 
v_key_354_ = lean_ctor_get(v_x_353_, 0);
lean_inc(v_key_354_);
v_tail_355_ = lean_ctor_get(v_x_353_, 2);
lean_inc(v_tail_355_);
lean_dec_ref_known(v_x_353_, 3);
v___x_356_ = lean_array_push(v_x_352_, v_key_354_);
v_x_352_ = v___x_356_;
v_x_353_ = v_tail_355_;
goto _start;
}
else
{
return v_x_352_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(lean_object* v_as_358_, size_t v_i_359_, size_t v_stop_360_, lean_object* v_b_361_){
_start:
{
uint8_t v___x_362_; 
v___x_362_ = lean_usize_dec_eq(v_i_359_, v_stop_360_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; lean_object* v___x_364_; size_t v___x_365_; size_t v___x_366_; 
v___x_363_ = lean_array_uget_borrowed(v_as_358_, v_i_359_);
lean_inc(v___x_363_);
v___x_364_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(v_b_361_, v___x_363_);
v___x_365_ = ((size_t)1ULL);
v___x_366_ = lean_usize_add(v_i_359_, v___x_365_);
v_i_359_ = v___x_366_;
v_b_361_ = v___x_364_;
goto _start;
}
else
{
return v_b_361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12___boxed(lean_object* v_as_368_, lean_object* v_i_369_, lean_object* v_stop_370_, lean_object* v_b_371_){
_start:
{
size_t v_i_boxed_372_; size_t v_stop_boxed_373_; lean_object* v_res_374_; 
v_i_boxed_372_ = lean_unbox_usize(v_i_369_);
lean_dec(v_i_369_);
v_stop_boxed_373_ = lean_unbox_usize(v_stop_370_);
lean_dec(v_stop_370_);
v_res_374_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(v_as_368_, v_i_boxed_372_, v_stop_boxed_373_, v_b_371_);
lean_dec_ref(v_as_368_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(lean_object* v_a_375_, lean_object* v_x_376_){
_start:
{
if (!lean_is_scalar(v_x_376_))
{
lean_object* v_key_378_; lean_object* v_value_379_; lean_object* v_tail_380_; uint8_t v___x_381_; 
v_key_378_ = lean_ctor_get(v_x_376_, 0);
v_value_379_ = lean_ctor_get(v_x_376_, 1);
v_tail_380_ = lean_ctor_get(v_x_376_, 2);
v___x_381_ = lean_expr_eqv(v_key_378_, v_a_375_);
if (v___x_381_ == 0)
{
v_x_376_ = v_tail_380_;
goto _start;
}
else
{
lean_object* v___x_383_; 
lean_inc(v_value_379_);
v___x_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_383_, 0, v_value_379_);
return v___x_383_;
}
}
else
{
lean_object* v___x_377_; 
v___x_377_ = lean_box(0);
return v___x_377_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg___boxed(lean_object* v_a_384_, lean_object* v_x_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_384_, v_x_385_);
lean_dec(v_x_385_);
lean_dec_ref(v_a_384_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(lean_object* v_m_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_buckets_389_; lean_object* v___x_390_; uint64_t v___x_391_; uint64_t v___x_392_; uint64_t v___x_393_; uint64_t v_fold_394_; uint64_t v___x_395_; uint64_t v___x_396_; uint64_t v___x_397_; size_t v___x_398_; size_t v___x_399_; size_t v___x_400_; size_t v___x_401_; size_t v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_buckets_389_ = lean_ctor_get(v_m_387_, 1);
v___x_390_ = lean_array_get_size(v_buckets_389_);
v___x_391_ = l_Lean_Expr_hash(v_a_388_);
v___x_392_ = 32ULL;
v___x_393_ = lean_uint64_shift_right(v___x_391_, v___x_392_);
v_fold_394_ = lean_uint64_xor(v___x_391_, v___x_393_);
v___x_395_ = 16ULL;
v___x_396_ = lean_uint64_shift_right(v_fold_394_, v___x_395_);
v___x_397_ = lean_uint64_xor(v_fold_394_, v___x_396_);
v___x_398_ = lean_uint64_to_usize(v___x_397_);
v___x_399_ = lean_usize_of_nat(v___x_390_);
v___x_400_ = ((size_t)1ULL);
v___x_401_ = lean_usize_sub(v___x_399_, v___x_400_);
v___x_402_ = lean_usize_land(v___x_398_, v___x_401_);
v___x_403_ = lean_array_uget_borrowed(v_buckets_389_, v___x_402_);
v___x_404_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_388_, v___x_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg___boxed(lean_object* v_m_405_, lean_object* v_a_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_m_405_, v_a_406_);
lean_dec_ref(v_a_406_);
lean_dec_ref(v_m_405_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(lean_object* v_msgData_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v___x_414_; lean_object* v_env_415_; uint8_t v___x_416_; lean_object* v_env_417_; lean_object* v___x_418_; lean_object* v_toCold_419_; lean_object* v_mctx_420_; lean_object* v_lctx_421_; lean_object* v_options_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v_tag_425_; 
v___x_414_ = lean_st_ref_get(v___y_412_);
v_env_415_ = lean_ctor_get(v___x_414_, 0);
lean_inc_ref(v_env_415_);
lean_dec(v___x_414_);
v___x_416_ = 0;
v_env_417_ = l_Lean_Environment_setRecordingDeps(v_env_415_, v___x_416_);
v___x_418_ = lean_st_ref_get(v___y_410_);
v_toCold_419_ = lean_ctor_get(v___y_411_, 0);
v_mctx_420_ = lean_ctor_get(v___x_418_, 0);
lean_inc_ref(v_mctx_420_);
lean_dec(v___x_418_);
v_lctx_421_ = lean_ctor_get(v___y_409_, 2);
v_options_422_ = lean_ctor_get(v_toCold_419_, 2);
lean_inc_ref(v_options_422_);
lean_inc_ref(v_lctx_421_);
v___x_423_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_423_, 0, v_env_417_);
lean_ctor_set(v___x_423_, 1, v_mctx_420_);
lean_ctor_set(v___x_423_, 2, v_lctx_421_);
lean_ctor_set(v___x_423_, 3, v_options_422_);
v___x_424_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
lean_ctor_set(v___x_424_, 1, v_msgData_408_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_425_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0___boxed(lean_object* v_msgData_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
lean_object* v_res_432_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(v_msgData_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v_res_432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_432_, 0, _res.v0);
}
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
return v_res_432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(lean_object* v_cls_436_, lean_object* v_msg_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
lean_object* v_ref_443_; lean_object* v___y_444_; uint8_t v___y_445_; lean_object* v___x_446_; lean_object* v_traceState_447_; lean_object* v_env_448_; lean_object* v_nextMacroScope_449_; lean_object* v_ngen_450_; lean_object* v_auxDeclNGen_451_; lean_object* v_cache_452_; lean_object* v_recordedDeps_453_; lean_object* v_messages_454_; lean_object* v_infoState_455_; lean_object* v_snapshotTasks_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_484_; 
v_ref_443_ = lean_ctor_get(v___y_440_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(v_msg_437_, v___y_438_, v___y_439_, v___y_440_, v___y_441_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
v___x_446_ = lean_st_ref_take(v___y_441_);
v_traceState_447_ = lean_ctor_get(v___x_446_, 4);
v_env_448_ = lean_ctor_get(v___x_446_, 0);
v_nextMacroScope_449_ = lean_ctor_get(v___x_446_, 1);
v_ngen_450_ = lean_ctor_get(v___x_446_, 2);
v_auxDeclNGen_451_ = lean_ctor_get(v___x_446_, 3);
v_cache_452_ = lean_ctor_get(v___x_446_, 5);
v_recordedDeps_453_ = lean_ctor_get(v___x_446_, 6);
v_messages_454_ = lean_ctor_get(v___x_446_, 7);
v_infoState_455_ = lean_ctor_get(v___x_446_, 8);
v_snapshotTasks_456_ = lean_ctor_get(v___x_446_, 9);
v_isSharedCheck_484_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_484_ == 0)
{
v___x_458_ = v___x_446_;
v_isShared_459_ = v_isSharedCheck_484_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_snapshotTasks_456_);
lean_inc(v_infoState_455_);
lean_inc(v_messages_454_);
lean_inc(v_recordedDeps_453_);
lean_inc(v_cache_452_);
lean_inc(v_traceState_447_);
lean_inc(v_auxDeclNGen_451_);
lean_inc(v_ngen_450_);
lean_inc(v_nextMacroScope_449_);
lean_inc(v_env_448_);
lean_dec(v___x_446_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_484_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
uint64_t v_tid_460_; lean_object* v_traces_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_483_; 
v_tid_460_ = lean_ctor_get_uint64(v_traceState_447_, sizeof(void*)*1);
v_traces_461_ = lean_ctor_get(v_traceState_447_, 0);
v_isSharedCheck_483_ = !lean_is_exclusive(v_traceState_447_);
if (v_isSharedCheck_483_ == 0)
{
v___x_463_ = v_traceState_447_;
v_isShared_464_ = v_isSharedCheck_483_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_traces_461_);
lean_dec(v_traceState_447_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_483_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_465_; lean_object* v___x_466_; double v___x_467_; uint8_t v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_476_; 
v___x_465_ = lean_box(0);
v___x_466_ = lean_box(0);
v___x_467_ = lean_float_of_bits(0ULL);
v___x_468_ = 0;
v___x_469_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0));
v___x_470_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_470_, 0, v_cls_436_);
lean_ctor_set(v___x_470_, 1, v___x_466_);
lean_ctor_set(v___x_470_, 2, v___x_469_);
lean_ctor_set_float(v___x_470_, sizeof(void*)*3, v___x_467_);
lean_ctor_set_float(v___x_470_, sizeof(void*)*3 + 8, v___x_467_);
lean_ctor_set_uint8(v___x_470_, sizeof(void*)*3 + 16, v___x_468_);
v___x_471_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1));
v___x_472_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_472_, 0, v___x_470_);
lean_ctor_set(v___x_472_, 1, v___y_444_);
lean_ctor_set(v___x_472_, 2, v___x_471_);
lean_inc(v_ref_443_);
v___x_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_473_, 0, v_ref_443_);
lean_ctor_set(v___x_473_, 1, v___x_472_);
v___x_474_ = l_Lean_PersistentArray_push___redArg(v_traces_461_, v___x_473_);
if (v_isShared_464_ == 0)
{
lean_ctor_set(v___x_463_, 0, v___x_474_);
v___x_476_ = v___x_463_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v___x_474_);
lean_ctor_set_uint64(v_reuseFailAlloc_482_, sizeof(void*)*1, v_tid_460_);
v___x_476_ = v_reuseFailAlloc_482_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
lean_object* v___x_478_; 
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 4, v___x_476_);
v___x_478_ = v___x_458_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v_env_448_);
lean_ctor_set(v_reuseFailAlloc_481_, 1, v_nextMacroScope_449_);
lean_ctor_set(v_reuseFailAlloc_481_, 2, v_ngen_450_);
lean_ctor_set(v_reuseFailAlloc_481_, 3, v_auxDeclNGen_451_);
lean_ctor_set(v_reuseFailAlloc_481_, 4, v___x_476_);
lean_ctor_set(v_reuseFailAlloc_481_, 5, v_cache_452_);
lean_ctor_set(v_reuseFailAlloc_481_, 6, v_recordedDeps_453_);
lean_ctor_set(v_reuseFailAlloc_481_, 7, v_messages_454_);
lean_ctor_set(v_reuseFailAlloc_481_, 8, v_infoState_455_);
lean_ctor_set(v_reuseFailAlloc_481_, 9, v_snapshotTasks_456_);
v___x_478_ = v_reuseFailAlloc_481_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
lean_object* v___x_479_; uint8_t v_tag_480_; 
v___x_479_ = lean_st_ref_put(v___y_441_, v___x_478_);
v_tag_480_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_480_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___boxed(lean_object* v_cls_485_, lean_object* v_msg_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v_cls_485_, v_msg_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
return v_res_492_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(lean_object* v_a_493_, lean_object* v_x_494_){
_start:
{
if (!lean_is_scalar(v_x_494_))
{
lean_object* v_key_496_; lean_object* v_tail_497_; uint8_t v___x_498_; 
v_key_496_ = lean_ctor_get(v_x_494_, 0);
v_tail_497_ = lean_ctor_get(v_x_494_, 2);
v___x_498_ = l_Lean_Meta_Grind_SplitInfo_beq(v_key_496_, v_a_493_);
if (v___x_498_ == 0)
{
v_x_494_ = v_tail_497_;
goto _start;
}
else
{
return v___x_498_;
}
}
else
{
uint8_t v___x_495_; 
v___x_495_ = 0;
return v___x_495_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg___boxed(lean_object* v_a_500_, lean_object* v_x_501_){
_start:
{
uint8_t v_res_502_; lean_object* v_r_503_; 
v_res_502_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_500_, v_x_501_);
lean_dec(v_x_501_);
lean_dec_ref(v_a_500_);
v_r_503_ = lean_box(v_res_502_);
return v_r_503_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(lean_object* v_x_504_, lean_object* v_x_505_){
_start:
{
if (!lean_is_scalar(v_x_505_))
{
lean_object* v_key_506_; lean_object* v_value_507_; lean_object* v_tail_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_531_; 
v_key_506_ = lean_ctor_get(v_x_505_, 0);
v_value_507_ = lean_ctor_get(v_x_505_, 1);
v_tail_508_ = lean_ctor_get(v_x_505_, 2);
v_isSharedCheck_531_ = !lean_is_exclusive(v_x_505_);
if (v_isSharedCheck_531_ == 0)
{
v___x_510_ = v_x_505_;
v_isShared_511_ = v_isSharedCheck_531_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_tail_508_);
lean_inc(v_value_507_);
lean_inc(v_key_506_);
lean_dec(v_x_505_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_531_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; uint64_t v___x_513_; uint64_t v___x_514_; uint64_t v___x_515_; uint64_t v_fold_516_; uint64_t v___x_517_; uint64_t v___x_518_; uint64_t v___x_519_; size_t v___x_520_; size_t v___x_521_; size_t v___x_522_; size_t v___x_523_; size_t v___x_524_; lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_512_ = lean_array_get_size(v_x_504_);
v___x_513_ = l_Lean_Meta_Grind_SplitInfo_hash(v_key_506_);
v___x_514_ = 32ULL;
v___x_515_ = lean_uint64_shift_right(v___x_513_, v___x_514_);
v_fold_516_ = lean_uint64_xor(v___x_513_, v___x_515_);
v___x_517_ = 16ULL;
v___x_518_ = lean_uint64_shift_right(v_fold_516_, v___x_517_);
v___x_519_ = lean_uint64_xor(v_fold_516_, v___x_518_);
v___x_520_ = lean_uint64_to_usize(v___x_519_);
v___x_521_ = lean_usize_of_nat(v___x_512_);
v___x_522_ = ((size_t)1ULL);
v___x_523_ = lean_usize_sub(v___x_521_, v___x_522_);
v___x_524_ = lean_usize_land(v___x_520_, v___x_523_);
v___x_525_ = lean_array_uget_borrowed(v_x_504_, v___x_524_);
lean_inc(v___x_525_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 2, v___x_525_);
v___x_527_ = v___x_510_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_key_506_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v_value_507_);
lean_ctor_set(v_reuseFailAlloc_530_, 2, v___x_525_);
v___x_527_ = v_reuseFailAlloc_530_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
lean_object* v___x_528_; 
v___x_528_ = lean_array_uset(v_x_504_, v___x_524_, v___x_527_);
v_x_504_ = v___x_528_;
v_x_505_ = v_tail_508_;
goto _start;
}
}
}
else
{
return v_x_504_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(lean_object* v_i_532_, lean_object* v_source_533_, lean_object* v_target_534_){
_start:
{
lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_535_ = lean_array_get_size(v_source_533_);
v___x_536_ = lean_nat_dec_lt(v_i_532_, v___x_535_);
if (v___x_536_ == 0)
{
lean_dec_ref(v_source_533_);
lean_dec(v_i_532_);
return v_target_534_;
}
else
{
lean_object* v_xs_537_; lean_object* v_es_538_; lean_object* v___x_539_; lean_object* v_source_540_; lean_object* v_target_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v_xs_537_ = lean_ensure_exclusive_array(v_source_533_);
v_es_538_ = lean_array_fget_borrowed(v_xs_537_, v_i_532_);
v___x_539_ = lean_box(0);
v_source_540_ = lean_array_fset_exclusive_no_dec(v_xs_537_, v_i_532_, v___x_539_);
v_target_541_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(v_target_534_, v_es_538_);
v___x_542_ = lean_unsigned_to_nat(1u);
v___x_543_ = lean_nat_add(v_i_532_, v___x_542_);
lean_dec(v_i_532_);
v_i_532_ = v___x_543_;
v_source_533_ = v_source_540_;
v_target_534_ = v_target_541_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(lean_object* v_data_545_){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v_nbuckets_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_546_ = lean_array_get_size(v_data_545_);
v___x_547_ = lean_unsigned_to_nat(2u);
v_nbuckets_548_ = lean_nat_mul(v___x_546_, v___x_547_);
v___x_549_ = lean_unsigned_to_nat(0u);
v___x_550_ = lean_box(0);
v___x_551_ = lean_mk_array(v_nbuckets_548_, v___x_550_);
v___x_552_ = lean_array_propagate_mark(v_data_545_, v___x_551_);
v___x_553_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(v___x_549_, v_data_545_, v___x_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(lean_object* v_m_554_, lean_object* v_a_555_, lean_object* v_b_556_){
_start:
{
lean_object* v_size_557_; lean_object* v_buckets_558_; lean_object* v___x_559_; uint64_t v___x_560_; uint64_t v___x_561_; uint64_t v___x_562_; uint64_t v_fold_563_; uint64_t v___x_564_; uint64_t v___x_565_; uint64_t v___x_566_; size_t v___x_567_; size_t v___x_568_; size_t v___x_569_; size_t v___x_570_; size_t v___x_571_; lean_object* v_bkt_572_; uint8_t v___x_573_; 
v_size_557_ = lean_ctor_get(v_m_554_, 0);
v_buckets_558_ = lean_ctor_get(v_m_554_, 1);
v___x_559_ = lean_array_get_size(v_buckets_558_);
v___x_560_ = l_Lean_Meta_Grind_SplitInfo_hash(v_a_555_);
v___x_561_ = 32ULL;
v___x_562_ = lean_uint64_shift_right(v___x_560_, v___x_561_);
v_fold_563_ = lean_uint64_xor(v___x_560_, v___x_562_);
v___x_564_ = 16ULL;
v___x_565_ = lean_uint64_shift_right(v_fold_563_, v___x_564_);
v___x_566_ = lean_uint64_xor(v_fold_563_, v___x_565_);
v___x_567_ = lean_uint64_to_usize(v___x_566_);
v___x_568_ = lean_usize_of_nat(v___x_559_);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_sub(v___x_568_, v___x_569_);
v___x_571_ = lean_usize_land(v___x_567_, v___x_570_);
v_bkt_572_ = lean_array_uget_borrowed(v_buckets_558_, v___x_571_);
v___x_573_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_555_, v_bkt_572_);
if (v___x_573_ == 0)
{
lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_594_; 
lean_inc_ref(v_buckets_558_);
lean_inc(v_size_557_);
v_isSharedCheck_594_ = !lean_is_exclusive(v_m_554_);
if (v_isSharedCheck_594_ == 0)
{
lean_object* v_unused_595_; lean_object* v_unused_596_; 
v_unused_595_ = lean_ctor_get(v_m_554_, 1);
lean_dec(v_unused_595_);
v_unused_596_ = lean_ctor_get(v_m_554_, 0);
lean_dec(v_unused_596_);
v___x_575_ = v_m_554_;
v_isShared_576_ = v_isSharedCheck_594_;
goto v_resetjp_574_;
}
else
{
lean_dec(v_m_554_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_594_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_577_; lean_object* v_size_x27_578_; lean_object* v___x_579_; lean_object* v_buckets_x27_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_577_ = lean_unsigned_to_nat(1u);
v_size_x27_578_ = lean_nat_add(v_size_557_, v___x_577_);
lean_dec(v_size_557_);
lean_inc(v_bkt_572_);
v___x_579_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_579_, 0, v_a_555_);
lean_ctor_set(v___x_579_, 1, v_b_556_);
lean_ctor_set(v___x_579_, 2, v_bkt_572_);
v_buckets_x27_580_ = lean_array_uset(v_buckets_558_, v___x_571_, v___x_579_);
v___x_581_ = lean_unsigned_to_nat(4u);
v___x_582_ = lean_nat_mul(v_size_x27_578_, v___x_581_);
v___x_583_ = lean_unsigned_to_nat(3u);
v___x_584_ = lean_nat_div(v___x_582_, v___x_583_);
lean_dec(v___x_582_);
v___x_585_ = lean_array_get_size(v_buckets_x27_580_);
v___x_586_ = lean_nat_dec_le(v___x_584_, v___x_585_);
lean_dec(v___x_584_);
if (v___x_586_ == 0)
{
lean_object* v_val_587_; lean_object* v___x_589_; 
v_val_587_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(v_buckets_x27_580_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v_val_587_);
lean_ctor_set(v___x_575_, 0, v_size_x27_578_);
v___x_589_ = v___x_575_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_size_x27_578_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_val_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
else
{
lean_object* v___x_592_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v_buckets_x27_580_);
lean_ctor_set(v___x_575_, 0, v_size_x27_578_);
v___x_592_ = v___x_575_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_size_x27_578_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_buckets_x27_580_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
else
{
lean_dec(v_b_556_);
lean_dec_ref(v_a_555_);
return v_m_554_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(lean_object* v_ctx_597_, lean_object* v_val_598_, lean_object* v___x_599_, lean_object* v___x_600_, lean_object* v_as_x27_601_, lean_object* v_b_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
if (!lean_is_scalar(v_as_x27_601_))
{
lean_object* v_head_615_; lean_object* v_tail_616_; lean_object* v_eqAssignment_617_; lean_object* v_arg_618_; lean_object* v___x_619_; 
v_head_615_ = lean_ctor_get(v_as_x27_601_, 0);
v_tail_616_ = lean_ctor_get(v_as_x27_601_, 1);
v_eqAssignment_617_ = lean_ctor_get(v_ctx_597_, 2);
v_arg_618_ = lean_ctor_get(v_head_615_, 0);
lean_inc_ref(v_eqAssignment_617_);
lean_inc(v___y_612_);
lean_inc_ref(v___y_611_);
lean_inc(v___y_610_);
lean_inc_ref(v___y_609_);
lean_inc(v___y_608_);
lean_inc_ref(v___y_607_);
lean_inc(v___y_606_);
lean_inc_ref(v___y_605_);
lean_inc(v___y_604_);
lean_inc(v___y_603_);
lean_inc_ref(v_arg_618_);
lean_inc_ref(v_val_598_);
v___x_619_ = lean_apply_13(v_eqAssignment_617_, v_val_598_, v_arg_618_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, lean_box(0));
if (lean_ptr_tag(v___x_619_) == 0)
{
lean_object* v_a_620_; uint8_t v___x_621_; 
v_a_620_ = lean_ctor_get(v___x_619_, 0);
lean_inc(v_a_620_);
lean_dec_ref_known(v___x_619_, 1);
v___x_621_ = lean_unbox(v_a_620_);
lean_dec(v_a_620_);
if (v___x_621_ == 0)
{
v_as_x27_601_ = v_tail_616_;
goto _start;
}
else
{
lean_object* v___y_624_; uint8_t v___y_625_; 
lean_inc_ref(v_arg_618_);
lean_inc_ref(v_val_598_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_val_598_, v_arg_618_, v___y_609_, v___y_610_, v___y_611_, v___y_612_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
if (v___y_625_ == 0)
{
uint8_t v___x_626_; 
v___x_626_ = lean_unbox(v___y_624_);
lean_dec(v___y_624_);
if (v___x_626_ == 0)
{
v_as_x27_601_ = v_tail_616_;
goto _start;
}
else
{
lean_object* v___y_629_; uint8_t v___y_630_; 
lean_inc(v___x_600_);
lean_inc(v_head_615_);
lean_inc_ref(v___x_599_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(v___x_599_, v_head_615_, v___x_600_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
if (v___y_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = lean_box(0);
v___x_632_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(v_b_602_, v___y_629_, v___x_631_);
v_as_x27_601_ = v_tail_616_;
v_b_602_ = v___x_632_;
goto _start;
}
else
{
uint8_t v_tag_635_; 
lean_dec_ref(v_b_602_);
lean_dec(v___x_600_);
lean_dec_ref(v___x_599_);
lean_dec_ref(v_val_598_);
lean_dec_ref(v_ctx_597_);
v_tag_635_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_635_};
return _res;
}
}
}
else
{
uint8_t v_tag_636_; 
lean_dec_ref(v_b_602_);
lean_dec(v___x_600_);
lean_dec_ref(v___x_599_);
lean_dec_ref(v_val_598_);
lean_dec_ref(v_ctx_597_);
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_624_, v_tag_636_};
return _res;
}
}
}
else
{
lean_object* v_a_637_; uint8_t v_tag_638_; 
lean_dec_ref(v_b_602_);
lean_dec(v___x_600_);
lean_dec_ref(v___x_599_);
lean_dec_ref(v_val_598_);
lean_dec_ref(v_ctx_597_);
v_a_637_ = lean_ctor_get(v___x_619_, 0);
lean_inc(v_a_637_);
lean_dec_ref_known(v___x_619_, 1);
v_tag_638_ = 1;
struct lean_results_1 _res = {v_a_637_, v_tag_638_};
return _res;
}
}
else
{
uint8_t v_tag_614_; 
lean_dec(v___x_600_);
lean_dec_ref(v___x_599_);
lean_dec_ref(v_val_598_);
lean_dec_ref(v_ctx_597_);
v_tag_614_ = 0;
struct lean_results_1 _res = {v_b_602_, v_tag_614_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg___boxed(lean_object** _args){
lean_object* v_ctx_639_ = _args[0];
lean_object* v_val_640_ = _args[1];
lean_object* v___x_641_ = _args[2];
lean_object* v___x_642_ = _args[3];
lean_object* v_as_x27_643_ = _args[4];
lean_object* v_b_644_ = _args[5];
lean_object* v___y_645_ = _args[6];
lean_object* v___y_646_ = _args[7];
lean_object* v___y_647_ = _args[8];
lean_object* v___y_648_ = _args[9];
lean_object* v___y_649_ = _args[10];
lean_object* v___y_650_ = _args[11];
lean_object* v___y_651_ = _args[12];
lean_object* v___y_652_ = _args[13];
lean_object* v___y_653_ = _args[14];
lean_object* v___y_654_ = _args[15];
lean_object* v___y_655_ = _args[16];
_start:
{
lean_object* v_res_656_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_639_, v_val_640_, v___x_641_, v___x_642_, v_as_x27_643_, v_b_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v___y_652_);
lean_dec_ref(v___y_651_);
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec(v___y_645_);
lean_dec(v_as_x27_643_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(lean_object* v_a_657_, lean_object* v_b_658_, lean_object* v_x_659_){
_start:
{
if (!lean_is_scalar(v_x_659_))
{
lean_object* v_key_660_; lean_object* v_value_661_; lean_object* v_tail_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_674_; 
v_key_660_ = lean_ctor_get(v_x_659_, 0);
v_value_661_ = lean_ctor_get(v_x_659_, 1);
v_tail_662_ = lean_ctor_get(v_x_659_, 2);
v_isSharedCheck_674_ = !lean_is_exclusive(v_x_659_);
if (v_isSharedCheck_674_ == 0)
{
v___x_664_ = v_x_659_;
v_isShared_665_ = v_isSharedCheck_674_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_tail_662_);
lean_inc(v_value_661_);
lean_inc(v_key_660_);
lean_dec(v_x_659_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_674_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
uint8_t v___x_666_; 
v___x_666_ = lean_expr_eqv(v_key_660_, v_a_657_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; lean_object* v___x_669_; 
v___x_667_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_657_, v_b_658_, v_tail_662_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 2, v___x_667_);
v___x_669_ = v___x_664_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_key_660_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_value_661_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v___x_667_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
return v___x_669_;
}
}
else
{
lean_object* v___x_672_; 
lean_dec(v_value_661_);
lean_dec(v_key_660_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 1, v_b_658_);
lean_ctor_set(v___x_664_, 0, v_a_657_);
v___x_672_ = v___x_664_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_a_657_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_b_658_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v_tail_662_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
else
{
lean_dec(v_b_658_);
lean_dec_ref(v_a_657_);
return v_x_659_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(lean_object* v_a_675_, lean_object* v_x_676_){
_start:
{
if (!lean_is_scalar(v_x_676_))
{
lean_object* v_key_678_; lean_object* v_tail_679_; uint8_t v___x_680_; 
v_key_678_ = lean_ctor_get(v_x_676_, 0);
v_tail_679_ = lean_ctor_get(v_x_676_, 2);
v___x_680_ = lean_expr_eqv(v_key_678_, v_a_675_);
if (v___x_680_ == 0)
{
v_x_676_ = v_tail_679_;
goto _start;
}
else
{
return v___x_680_;
}
}
else
{
uint8_t v___x_677_; 
v___x_677_ = 0;
return v___x_677_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg___boxed(lean_object* v_a_682_, lean_object* v_x_683_){
_start:
{
uint8_t v_res_684_; lean_object* v_r_685_; 
v_res_684_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_682_, v_x_683_);
lean_dec(v_x_683_);
lean_dec_ref(v_a_682_);
v_r_685_ = lean_box(v_res_684_);
return v_r_685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(lean_object* v_x_686_, lean_object* v_x_687_){
_start:
{
if (!lean_is_scalar(v_x_687_))
{
lean_object* v_key_688_; lean_object* v_value_689_; lean_object* v_tail_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_713_; 
v_key_688_ = lean_ctor_get(v_x_687_, 0);
v_value_689_ = lean_ctor_get(v_x_687_, 1);
v_tail_690_ = lean_ctor_get(v_x_687_, 2);
v_isSharedCheck_713_ = !lean_is_exclusive(v_x_687_);
if (v_isSharedCheck_713_ == 0)
{
v___x_692_ = v_x_687_;
v_isShared_693_ = v_isSharedCheck_713_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_tail_690_);
lean_inc(v_value_689_);
lean_inc(v_key_688_);
lean_dec(v_x_687_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_713_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_694_; uint64_t v___x_695_; uint64_t v___x_696_; uint64_t v___x_697_; uint64_t v_fold_698_; uint64_t v___x_699_; uint64_t v___x_700_; uint64_t v___x_701_; size_t v___x_702_; size_t v___x_703_; size_t v___x_704_; size_t v___x_705_; size_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_709_; 
v___x_694_ = lean_array_get_size(v_x_686_);
v___x_695_ = l_Lean_Expr_hash(v_key_688_);
v___x_696_ = 32ULL;
v___x_697_ = lean_uint64_shift_right(v___x_695_, v___x_696_);
v_fold_698_ = lean_uint64_xor(v___x_695_, v___x_697_);
v___x_699_ = 16ULL;
v___x_700_ = lean_uint64_shift_right(v_fold_698_, v___x_699_);
v___x_701_ = lean_uint64_xor(v_fold_698_, v___x_700_);
v___x_702_ = lean_uint64_to_usize(v___x_701_);
v___x_703_ = lean_usize_of_nat(v___x_694_);
v___x_704_ = ((size_t)1ULL);
v___x_705_ = lean_usize_sub(v___x_703_, v___x_704_);
v___x_706_ = lean_usize_land(v___x_702_, v___x_705_);
v___x_707_ = lean_array_uget_borrowed(v_x_686_, v___x_706_);
lean_inc(v___x_707_);
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 2, v___x_707_);
v___x_709_ = v___x_692_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_key_688_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_value_689_);
lean_ctor_set(v_reuseFailAlloc_712_, 2, v___x_707_);
v___x_709_ = v_reuseFailAlloc_712_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
lean_object* v___x_710_; 
v___x_710_ = lean_array_uset(v_x_686_, v___x_706_, v___x_709_);
v_x_686_ = v___x_710_;
v_x_687_ = v_tail_690_;
goto _start;
}
}
}
else
{
return v_x_686_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(lean_object* v_i_714_, lean_object* v_source_715_, lean_object* v_target_716_){
_start:
{
lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_717_ = lean_array_get_size(v_source_715_);
v___x_718_ = lean_nat_dec_lt(v_i_714_, v___x_717_);
if (v___x_718_ == 0)
{
lean_dec_ref(v_source_715_);
lean_dec(v_i_714_);
return v_target_716_;
}
else
{
lean_object* v_xs_719_; lean_object* v_es_720_; lean_object* v___x_721_; lean_object* v_source_722_; lean_object* v_target_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v_xs_719_ = lean_ensure_exclusive_array(v_source_715_);
v_es_720_ = lean_array_fget_borrowed(v_xs_719_, v_i_714_);
v___x_721_ = lean_box(0);
v_source_722_ = lean_array_fset_exclusive_no_dec(v_xs_719_, v_i_714_, v___x_721_);
v_target_723_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(v_target_716_, v_es_720_);
v___x_724_ = lean_unsigned_to_nat(1u);
v___x_725_ = lean_nat_add(v_i_714_, v___x_724_);
lean_dec(v_i_714_);
v_i_714_ = v___x_725_;
v_source_715_ = v_source_722_;
v_target_716_ = v_target_723_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(lean_object* v_data_727_){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v_nbuckets_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_728_ = lean_array_get_size(v_data_727_);
v___x_729_ = lean_unsigned_to_nat(2u);
v_nbuckets_730_ = lean_nat_mul(v___x_728_, v___x_729_);
v___x_731_ = lean_unsigned_to_nat(0u);
v___x_732_ = lean_box(0);
v___x_733_ = lean_mk_array(v_nbuckets_730_, v___x_732_);
v___x_734_ = lean_array_propagate_mark(v_data_727_, v___x_733_);
v___x_735_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(v___x_731_, v_data_727_, v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(lean_object* v_m_736_, lean_object* v_a_737_, lean_object* v_b_738_){
_start:
{
lean_object* v_size_739_; lean_object* v_buckets_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_783_; 
v_size_739_ = lean_ctor_get(v_m_736_, 0);
v_buckets_740_ = lean_ctor_get(v_m_736_, 1);
v_isSharedCheck_783_ = !lean_is_exclusive(v_m_736_);
if (v_isSharedCheck_783_ == 0)
{
v___x_742_ = v_m_736_;
v_isShared_743_ = v_isSharedCheck_783_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_buckets_740_);
lean_inc(v_size_739_);
lean_dec(v_m_736_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_783_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_744_; uint64_t v___x_745_; uint64_t v___x_746_; uint64_t v___x_747_; uint64_t v_fold_748_; uint64_t v___x_749_; uint64_t v___x_750_; uint64_t v___x_751_; size_t v___x_752_; size_t v___x_753_; size_t v___x_754_; size_t v___x_755_; size_t v___x_756_; lean_object* v_bkt_757_; uint8_t v___x_758_; 
v___x_744_ = lean_array_get_size(v_buckets_740_);
v___x_745_ = l_Lean_Expr_hash(v_a_737_);
v___x_746_ = 32ULL;
v___x_747_ = lean_uint64_shift_right(v___x_745_, v___x_746_);
v_fold_748_ = lean_uint64_xor(v___x_745_, v___x_747_);
v___x_749_ = 16ULL;
v___x_750_ = lean_uint64_shift_right(v_fold_748_, v___x_749_);
v___x_751_ = lean_uint64_xor(v_fold_748_, v___x_750_);
v___x_752_ = lean_uint64_to_usize(v___x_751_);
v___x_753_ = lean_usize_of_nat(v___x_744_);
v___x_754_ = ((size_t)1ULL);
v___x_755_ = lean_usize_sub(v___x_753_, v___x_754_);
v___x_756_ = lean_usize_land(v___x_752_, v___x_755_);
v_bkt_757_ = lean_array_uget_borrowed(v_buckets_740_, v___x_756_);
v___x_758_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_737_, v_bkt_757_);
if (v___x_758_ == 0)
{
lean_object* v___x_759_; lean_object* v_size_x27_760_; lean_object* v___x_761_; lean_object* v_buckets_x27_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; uint8_t v___x_768_; 
v___x_759_ = lean_unsigned_to_nat(1u);
v_size_x27_760_ = lean_nat_add(v_size_739_, v___x_759_);
lean_dec(v_size_739_);
lean_inc(v_bkt_757_);
v___x_761_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_761_, 0, v_a_737_);
lean_ctor_set(v___x_761_, 1, v_b_738_);
lean_ctor_set(v___x_761_, 2, v_bkt_757_);
v_buckets_x27_762_ = lean_array_uset(v_buckets_740_, v___x_756_, v___x_761_);
v___x_763_ = lean_unsigned_to_nat(4u);
v___x_764_ = lean_nat_mul(v_size_x27_760_, v___x_763_);
v___x_765_ = lean_unsigned_to_nat(3u);
v___x_766_ = lean_nat_div(v___x_764_, v___x_765_);
lean_dec(v___x_764_);
v___x_767_ = lean_array_get_size(v_buckets_x27_762_);
v___x_768_ = lean_nat_dec_le(v___x_766_, v___x_767_);
lean_dec(v___x_766_);
if (v___x_768_ == 0)
{
lean_object* v_val_769_; lean_object* v___x_771_; 
v_val_769_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(v_buckets_x27_762_);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 1, v_val_769_);
lean_ctor_set(v___x_742_, 0, v_size_x27_760_);
v___x_771_ = v___x_742_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_size_x27_760_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v_val_769_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
else
{
lean_object* v___x_774_; 
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 1, v_buckets_x27_762_);
lean_ctor_set(v___x_742_, 0, v_size_x27_760_);
v___x_774_ = v___x_742_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_size_x27_760_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_buckets_x27_762_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
else
{
lean_object* v___x_776_; lean_object* v_buckets_x27_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_781_; 
lean_inc(v_bkt_757_);
v___x_776_ = lean_box(0);
v_buckets_x27_777_ = lean_array_uset(v_buckets_740_, v___x_756_, v___x_776_);
v___x_778_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_737_, v_b_738_, v_bkt_757_);
v___x_779_ = lean_array_uset(v_buckets_x27_777_, v___x_756_, v___x_778_);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 1, v___x_779_);
v___x_781_ = v___x_742_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v_size_739_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v___x_779_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(lean_object* v_val_784_, lean_object* v_x_785_){
_start:
{
if (!lean_is_scalar(v_x_785_))
{
lean_object* v_head_787_; lean_object* v_tail_788_; lean_object* v_arg_789_; size_t v___x_790_; size_t v___x_791_; uint8_t v___x_792_; 
v_head_787_ = lean_ctor_get(v_x_785_, 0);
v_tail_788_ = lean_ctor_get(v_x_785_, 1);
v_arg_789_ = lean_ctor_get(v_head_787_, 0);
v___x_790_ = lean_ptr_addr(v_val_784_);
v___x_791_ = lean_ptr_addr(v_arg_789_);
v___x_792_ = lean_usize_dec_eq(v___x_790_, v___x_791_);
if (v___x_792_ == 0)
{
v_x_785_ = v_tail_788_;
goto _start;
}
else
{
return v___x_792_;
}
}
else
{
uint8_t v___x_786_; 
v___x_786_ = 0;
return v___x_786_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3___boxed(lean_object* v_val_794_, lean_object* v_x_795_){
_start:
{
uint8_t v_res_796_; lean_object* v_r_797_; 
v_res_796_ = l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(v_val_794_, v_x_795_);
lean_dec(v_x_795_);
lean_dec_ref(v_val_794_);
v_r_797_ = lean_box(v_res_796_);
return v_r_797_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6(void){
_start:
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_808_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3));
v___x_809_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5));
v___x_810_ = l_Lean_Name_append(v___x_809_, v___x_808_);
return v___x_810_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8(void){
_start:
{
lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_812_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__7));
v___x_813_ = l_Lean_stringToMessageData(v___x_812_);
return v___x_813_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10(void){
_start:
{
lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_815_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__9));
v___x_816_ = l_Lean_stringToMessageData(v___x_815_);
return v___x_816_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(lean_object* v_e_817_, lean_object* v_ctx_818_, lean_object* v___x_819_, lean_object* v_as_820_, size_t v_sz_821_, size_t v_i_822_, lean_object* v_b_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_a_836_; uint8_t v___x_841_; 
v___x_841_ = lean_usize_dec_lt(v_i_822_, v_sz_821_);
if (v___x_841_ == 0)
{
uint8_t v_tag_842_; 
lean_dec_ref(v___x_819_);
lean_dec_ref(v_ctx_818_);
lean_dec_ref(v_e_817_);
v_tag_842_ = 0;
struct lean_results_1 _res = {v_b_823_, v_tag_842_};
return _res;
}
else
{
lean_object* v_snd_843_; lean_object* v_fst_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_936_; 
v_snd_843_ = lean_ctor_get(v_b_823_, 1);
v_fst_844_ = lean_ctor_get(v_b_823_, 0);
v_isSharedCheck_936_ = !lean_is_exclusive(v_b_823_);
if (v_isSharedCheck_936_ == 0)
{
v___x_846_ = v_b_823_;
v_isShared_847_ = v_isSharedCheck_936_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_snd_843_);
lean_inc(v_fst_844_);
lean_dec(v_b_823_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_936_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v_fst_848_; lean_object* v_snd_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_935_; 
v_fst_848_ = lean_ctor_get(v_snd_843_, 0);
v_snd_849_ = lean_ctor_get(v_snd_843_, 1);
v_isSharedCheck_935_ = !lean_is_exclusive(v_snd_843_);
if (v_isSharedCheck_935_ == 0)
{
v___x_851_ = v_snd_843_;
v_isShared_852_ = v_isSharedCheck_935_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_snd_849_);
lean_inc(v_fst_848_);
lean_dec(v_snd_843_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_935_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v_map_854_; lean_object* v_candidates_855_; lean_object* v_a_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v_a_864_ = lean_array_uget_borrowed(v_as_820_, v_i_822_);
v___x_865_ = lean_st_ref_get(v___y_824_);
v___x_866_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v___x_865_, v_a_864_);
lean_dec(v___x_865_);
if (lean_obj_tag(v___x_866_) == 1)
{
lean_object* v_val_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_932_; 
v_val_867_ = lean_ctor_get(v___x_866_, 0);
v_isSharedCheck_932_ = !lean_is_exclusive(v___x_866_);
if (v_isSharedCheck_932_ == 0)
{
v___x_869_ = v___x_866_;
v_isShared_870_ = v_isSharedCheck_932_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_val_867_);
lean_dec(v___x_866_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_932_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v_hasTheoryVar_897_; lean_object* v___x_898_; 
v_hasTheoryVar_897_ = lean_ctor_get(v_ctx_818_, 1);
lean_inc_ref(v_hasTheoryVar_897_);
lean_inc(v___y_833_);
lean_inc_ref(v___y_832_);
lean_inc(v___y_831_);
lean_inc_ref(v___y_830_);
lean_inc(v___y_829_);
lean_inc_ref(v___y_828_);
lean_inc(v___y_827_);
lean_inc_ref(v___y_826_);
lean_inc(v___y_825_);
lean_inc(v___y_824_);
lean_inc(v_val_867_);
v___x_898_ = lean_apply_12(v_hasTheoryVar_897_, v_val_867_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, lean_box(0));
if (lean_ptr_tag(v___x_898_) == 0)
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_929_; 
v_a_899_ = lean_ctor_get(v___x_898_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_929_ == 0)
{
v___x_901_ = v___x_898_;
v_isShared_902_ = v_isSharedCheck_929_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v___x_898_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_929_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
uint8_t v___x_903_; 
v___x_903_ = lean_unbox(v_a_899_);
lean_dec(v_a_899_);
if (v___x_903_ == 0)
{
lean_del_object(v___x_901_);
lean_del_object(v___x_869_);
lean_dec(v_val_867_);
v_map_854_ = v_fst_844_;
v_candidates_855_ = v_fst_848_;
goto v___jp_853_;
}
else
{
lean_object* v_toCold_904_; lean_object* v_options_905_; uint8_t v_hasTrace_906_; 
v_toCold_904_ = lean_ctor_get(v___y_832_, 0);
v_options_905_ = lean_ctor_get(v_toCold_904_, 2);
v_hasTrace_906_ = lean_ctor_get_uint8(v_options_905_, sizeof(void*)*1);
if (v_hasTrace_906_ == 0)
{
lean_del_object(v___x_901_);
lean_del_object(v___x_869_);
v___y_872_ = v___y_824_;
v___y_873_ = v___y_825_;
v___y_874_ = v___y_826_;
v___y_875_ = v___y_827_;
v___y_876_ = v___y_828_;
v___y_877_ = v___y_829_;
v___y_878_ = v___y_830_;
v___y_879_ = v___y_831_;
v___y_880_ = v___y_832_;
v___y_881_ = v___y_833_;
goto v___jp_871_;
}
else
{
lean_object* v_inheritedTraceOptions_907_; lean_object* v___x_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
v_inheritedTraceOptions_907_ = lean_ctor_get(v_toCold_904_, 11);
v___x_908_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3));
v___x_909_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6);
v___x_910_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_907_, v_options_905_, v___x_909_);
if (v___x_910_ == 0)
{
lean_del_object(v___x_901_);
lean_del_object(v___x_869_);
v___y_872_ = v___y_824_;
v___y_873_ = v___y_825_;
v___y_874_ = v___y_826_;
v___y_875_ = v___y_827_;
v___y_876_ = v___y_828_;
v___y_877_ = v___y_829_;
v___y_878_ = v___y_830_;
v___y_879_ = v___y_831_;
v___y_880_ = v___y_832_;
v___y_881_ = v___y_833_;
goto v___jp_871_;
}
else
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_920_; 
lean_inc(v_val_867_);
v___x_911_ = l_Lean_MessageData_ofExpr(v_val_867_);
v___x_912_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8);
v___x_913_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_911_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
lean_inc_ref(v___x_819_);
v___x_914_ = l_Lean_MessageData_ofExpr(v___x_819_);
v___x_915_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_913_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10);
v___x_917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_915_);
lean_ctor_set(v___x_917_, 1, v___x_916_);
v___x_918_ = l_Nat_reprFast(v_snd_849_);
if (v_isShared_902_ == 0)
{
lean_ctor_set_tag(v___x_901_, 3);
lean_ctor_set(v___x_901_, 0, v___x_918_);
v___x_920_ = v___x_901_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_918_);
v___x_920_ = v_reuseFailAlloc_928_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
lean_object* v___x_922_; 
if (v_isShared_870_ == 0)
{
lean_ctor_set_tag(v___x_869_, 0);
lean_ctor_set(v___x_869_, 0, v___x_920_);
v___x_922_ = v___x_869_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v___x_920_);
v___x_922_ = v_reuseFailAlloc_927_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
lean_object* v___x_923_; lean_object* v___y_924_; uint8_t v___y_925_; 
v___x_923_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_917_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v___x_908_, v___x_923_, v___y_830_, v___y_831_, v___y_832_, v___y_833_);
v___y_924_ = _res.v0;
v___y_925_ = _res.v1;
}
if (v___y_925_ == 0)
{
lean_dec(v___y_924_);
v___y_872_ = v___y_824_;
v___y_873_ = v___y_825_;
v___y_874_ = v___y_826_;
v___y_875_ = v___y_827_;
v___y_876_ = v___y_828_;
v___y_877_ = v___y_829_;
v___y_878_ = v___y_830_;
v___y_879_ = v___y_831_;
v___y_880_ = v___y_832_;
v___y_881_ = v___y_833_;
goto v___jp_871_;
}
else
{
uint8_t v_tag_926_; 
lean_dec(v_val_867_);
lean_del_object(v___x_851_);
lean_dec(v_snd_849_);
lean_dec(v_fst_848_);
lean_del_object(v___x_846_);
lean_dec(v_fst_844_);
lean_dec_ref(v___x_819_);
lean_dec_ref(v_ctx_818_);
lean_dec_ref(v_e_817_);
v_tag_926_ = 1;
struct lean_results_1 _res = {v___y_924_, v_tag_926_};
return _res;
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
lean_object* v_a_930_; uint8_t v_tag_931_; 
lean_del_object(v___x_869_);
lean_dec(v_val_867_);
lean_del_object(v___x_851_);
lean_dec(v_snd_849_);
lean_dec(v_fst_848_);
lean_del_object(v___x_846_);
lean_dec(v_fst_844_);
lean_dec_ref(v___x_819_);
lean_dec_ref(v_ctx_818_);
lean_dec_ref(v_e_817_);
v_a_930_ = lean_ctor_get(v___x_898_, 0);
lean_inc(v_a_930_);
lean_dec_ref_known(v___x_898_, 1);
v_tag_931_ = 1;
struct lean_results_1 _res = {v_a_930_, v_tag_931_};
return _res;
}
v___jp_871_:
{
lean_object* v___x_882_; lean_object* v___y_883_; uint8_t v___y_884_; 
lean_inc_ref(v_e_817_);
lean_inc(v_val_867_);
v___x_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_882_, 0, v_val_867_);
lean_ctor_set(v___x_882_, 1, v_e_817_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(v_e_817_, v_snd_849_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
v___y_883_ = _res.v0;
v___y_884_ = _res.v1;
}
if (v___y_884_ == 0)
{
lean_object* v___x_885_; 
v___x_885_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_fst_844_, v___y_883_);
if (lean_obj_tag(v___x_885_) == 1)
{
lean_object* v_val_886_; uint8_t v___x_887_; 
v_val_886_ = lean_ctor_get(v___x_885_, 0);
lean_inc(v_val_886_);
lean_dec_ref_known(v___x_885_, 1);
v___x_887_ = l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(v_val_867_, v_val_886_);
if (v___x_887_ == 0)
{
lean_object* v___y_888_; uint8_t v___y_889_; 
lean_inc(v_snd_849_);
lean_inc_ref(v___x_882_);
lean_inc_ref(v_ctx_818_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_818_, v_val_867_, v___x_882_, v_snd_849_, v_val_886_, v_fst_848_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
if (v___y_889_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_882_);
lean_ctor_set(v___x_890_, 1, v_val_886_);
v___x_891_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_fst_844_, v___y_883_, v___x_890_);
v_map_854_ = v___x_891_;
v_candidates_855_ = v___y_888_;
goto v___jp_853_;
}
else
{
uint8_t v_tag_892_; 
lean_dec(v_val_886_);
lean_dec(v___y_883_);
lean_dec_ref_known(v___x_882_, 2);
lean_del_object(v___x_851_);
lean_dec(v_snd_849_);
lean_del_object(v___x_846_);
lean_dec(v_fst_844_);
lean_dec_ref(v___x_819_);
lean_dec_ref(v_ctx_818_);
lean_dec_ref(v_e_817_);
v_tag_892_ = 1;
struct lean_results_1 _res = {v___y_888_, v_tag_892_};
return _res;
}
}
else
{
lean_dec(v_val_886_);
lean_dec(v___y_883_);
lean_dec_ref_known(v___x_882_, 2);
lean_dec(v_val_867_);
v_map_854_ = v_fst_844_;
v_candidates_855_ = v_fst_848_;
goto v___jp_853_;
}
}
else
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
lean_dec(v___x_885_);
lean_dec(v_val_867_);
v___x_893_ = lean_box(0);
v___x_894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_882_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_fst_844_, v___y_883_, v___x_894_);
v_map_854_ = v___x_895_;
v_candidates_855_ = v_fst_848_;
goto v___jp_853_;
}
}
else
{
uint8_t v_tag_896_; 
lean_dec_ref_known(v___x_882_, 2);
lean_dec(v_val_867_);
lean_del_object(v___x_851_);
lean_dec(v_snd_849_);
lean_dec(v_fst_848_);
lean_del_object(v___x_846_);
lean_dec(v_fst_844_);
lean_dec_ref(v___x_819_);
lean_dec_ref(v_ctx_818_);
lean_dec_ref(v_e_817_);
v_tag_896_ = 1;
struct lean_results_1 _res = {v___y_883_, v_tag_896_};
return _res;
}
}
}
}
else
{
lean_object* v___x_933_; lean_object* v___x_934_; 
lean_dec(v___x_866_);
lean_del_object(v___x_851_);
lean_del_object(v___x_846_);
v___x_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_933_, 0, v_fst_848_);
lean_ctor_set(v___x_933_, 1, v_snd_849_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v_fst_844_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v_a_836_ = v___x_934_;
goto v___jp_835_;
}
v___jp_853_:
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_859_; 
v___x_856_ = lean_unsigned_to_nat(1u);
v___x_857_ = lean_nat_add(v_snd_849_, v___x_856_);
lean_dec(v_snd_849_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 1, v___x_857_);
lean_ctor_set(v___x_851_, 0, v_candidates_855_);
v___x_859_ = v___x_851_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_candidates_855_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v___x_857_);
v___x_859_ = v_reuseFailAlloc_863_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
lean_object* v___x_861_; 
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 1, v___x_859_);
lean_ctor_set(v___x_846_, 0, v_map_854_);
v___x_861_ = v___x_846_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_map_854_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v___x_859_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
v_a_836_ = v___x_861_;
goto v___jp_835_;
}
}
}
}
}
}
v___jp_835_:
{
size_t v___x_837_; size_t v___x_838_; 
v___x_837_ = ((size_t)1ULL);
v___x_838_ = lean_usize_add(v_i_822_, v___x_837_);
v_i_822_ = v___x_838_;
v_b_823_ = v_a_836_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___boxed(lean_object** _args){
lean_object* v_e_937_ = _args[0];
lean_object* v_ctx_938_ = _args[1];
lean_object* v___x_939_ = _args[2];
lean_object* v_as_940_ = _args[3];
lean_object* v_sz_941_ = _args[4];
lean_object* v_i_942_ = _args[5];
lean_object* v_b_943_ = _args[6];
lean_object* v___y_944_ = _args[7];
lean_object* v___y_945_ = _args[8];
lean_object* v___y_946_ = _args[9];
lean_object* v___y_947_ = _args[10];
lean_object* v___y_948_ = _args[11];
lean_object* v___y_949_ = _args[12];
lean_object* v___y_950_ = _args[13];
lean_object* v___y_951_ = _args[14];
lean_object* v___y_952_ = _args[15];
lean_object* v___y_953_ = _args[16];
lean_object* v___y_954_ = _args[17];
_start:
{
size_t v_sz_boxed_955_; size_t v_i_boxed_956_; lean_object* v_res_957_; 
v_sz_boxed_955_ = lean_unbox_usize(v_sz_941_);
lean_dec(v_sz_941_);
v_i_boxed_956_ = lean_unbox_usize(v_i_942_);
lean_dec(v_i_942_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_e_937_, v_ctx_938_, v___x_939_, v_as_940_, v_sz_boxed_955_, v_i_boxed_956_, v_b_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_);
v_res_957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_957_, 0, _res.v0);
}
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
lean_dec(v___y_951_);
lean_dec_ref(v___y_950_);
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec(v___y_944_);
lean_dec_ref(v_as_940_);
return v_res_957_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(lean_object* v_ctx_958_, uint8_t v_a_959_, lean_object* v_as_960_, size_t v_sz_961_, size_t v_i_962_, lean_object* v_b_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
uint8_t v___x_975_; 
v___x_975_ = lean_usize_dec_lt(v_i_962_, v_sz_961_);
if (v___x_975_ == 0)
{
uint8_t v_tag_976_; 
lean_dec_ref(v_ctx_958_);
v_tag_976_ = 0;
struct lean_results_1 _res = {v_b_963_, v_tag_976_};
return _res;
}
else
{
lean_object* v_snd_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_1055_; 
v_snd_977_ = lean_ctor_get(v_b_963_, 1);
v_isSharedCheck_1055_ = !lean_is_exclusive(v_b_963_);
if (v_isSharedCheck_1055_ == 0)
{
lean_object* v_unused_1056_; 
v_unused_1056_ = lean_ctor_get(v_b_963_, 0);
lean_dec(v_unused_1056_);
v___x_979_ = v_b_963_;
v_isShared_980_ = v_isSharedCheck_1055_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_snd_977_);
lean_dec(v_b_963_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_1055_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v_fst_981_; lean_object* v_snd_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1054_; 
v_fst_981_ = lean_ctor_get(v_snd_977_, 0);
v_snd_982_ = lean_ctor_get(v_snd_977_, 1);
v_isSharedCheck_1054_ = !lean_is_exclusive(v_snd_977_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_984_ = v_snd_977_;
v_isShared_985_ = v_isSharedCheck_1054_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_snd_982_);
lean_inc(v_fst_981_);
lean_dec(v_snd_977_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1054_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_986_; lean_object* v_a_988_; lean_object* v_a_1002_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; uint8_t v___y_1051_; uint8_t v___x_1052_; 
v___x_986_ = lean_box(0);
v_a_1002_ = lean_array_uget_borrowed(v_as_960_, v_i_962_);
v___x_1052_ = l_Lean_Expr_isApp(v_a_1002_);
if (v___x_1052_ == 0)
{
v___y_1051_ = v_a_959_;
goto v___jp_1050_;
}
else
{
uint8_t v___x_1053_; 
v___x_1053_ = l_Lean_Expr_isEq(v_a_1002_);
if (v___x_1053_ == 0)
{
goto v___jp_1025_;
}
else
{
v___y_1051_ = v_a_959_;
goto v___jp_1050_;
}
}
v___jp_987_:
{
lean_object* v___x_990_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 1, v_a_988_);
lean_ctor_set(v___x_984_, 0, v___x_986_);
v___x_990_ = v___x_984_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v___x_986_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_a_988_);
v___x_990_ = v_reuseFailAlloc_995_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
size_t v___x_991_; size_t v___x_992_; 
v___x_991_ = ((size_t)1ULL);
v___x_992_ = lean_usize_add(v_i_962_, v___x_991_);
v_i_962_ = v___x_992_;
v_b_963_ = v___x_990_;
goto _start;
}
}
v___jp_996_:
{
lean_object* v___x_998_; 
if (v_isShared_980_ == 0)
{
lean_ctor_set(v___x_979_, 1, v_snd_982_);
lean_ctor_set(v___x_979_, 0, v_fst_981_);
v___x_998_ = v___x_979_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v_fst_981_);
lean_ctor_set(v_reuseFailAlloc_999_, 1, v_snd_982_);
v___x_998_ = v_reuseFailAlloc_999_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
v_a_988_ = v___x_998_;
goto v___jp_987_;
}
}
v___jp_1000_:
{
lean_object* v___x_1001_; 
v___x_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1001_, 0, v_fst_981_);
lean_ctor_set(v___x_1001_, 1, v_snd_982_);
v_a_988_ = v___x_1001_;
goto v___jp_987_;
}
v___jp_1003_:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; size_t v_sz_1009_; size_t v___x_1010_; lean_object* v___y_1011_; uint8_t v___y_1012_; 
v___x_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1007_, 0, v_snd_982_);
lean_ctor_set(v___x_1007_, 1, v___y_1004_);
v___x_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1008_, 0, v_fst_981_);
lean_ctor_set(v___x_1008_, 1, v___x_1007_);
v_sz_1009_ = lean_array_size(v___y_1006_);
v___x_1010_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_958_);
lean_inc(v_a_1002_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1002_, v_ctx_958_, v___y_1005_, v___y_1006_, v_sz_1009_, v___x_1010_, v___x_1008_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
lean_dec_ref(v___y_1006_);
if (v___y_1012_ == 0)
{
lean_object* v_snd_1013_; lean_object* v_fst_1014_; lean_object* v_fst_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1022_; 
v_snd_1013_ = lean_ctor_get(v___y_1011_, 1);
lean_inc(v_snd_1013_);
v_fst_1014_ = lean_ctor_get(v___y_1011_, 0);
lean_inc(v_fst_1014_);
lean_dec(v___y_1011_);
v_fst_1015_ = lean_ctor_get(v_snd_1013_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v_snd_1013_);
if (v_isSharedCheck_1022_ == 0)
{
lean_object* v_unused_1023_; 
v_unused_1023_ = lean_ctor_get(v_snd_1013_, 1);
lean_dec(v_unused_1023_);
v___x_1017_ = v_snd_1013_;
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_fst_1015_);
lean_dec(v_snd_1013_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1020_; 
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 1, v_fst_1015_);
lean_ctor_set(v___x_1017_, 0, v_fst_1014_);
v___x_1020_ = v___x_1017_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v_fst_1014_);
lean_ctor_set(v_reuseFailAlloc_1021_, 1, v_fst_1015_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
v_a_988_ = v___x_1020_;
goto v___jp_987_;
}
}
}
else
{
uint8_t v_tag_1024_; 
lean_del_object(v___x_984_);
lean_dec_ref(v_ctx_958_);
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_1011_, v_tag_1024_};
return _res;
}
}
v___jp_1025_:
{
uint8_t v___x_1026_; 
v___x_1026_ = l_Lean_Expr_isHEq(v_a_1002_);
if (v___x_1026_ == 0)
{
lean_object* v___y_1027_; uint8_t v___y_1028_; 
lean_inc(v_a_1002_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1002_, v___y_964_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
if (v___y_1028_ == 0)
{
uint8_t v___x_1029_; 
v___x_1029_ = lean_unbox(v___y_1027_);
lean_dec(v___y_1027_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; 
lean_del_object(v___x_979_);
v___x_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1030_, 0, v_fst_981_);
lean_ctor_set(v___x_1030_, 1, v_snd_982_);
v_a_988_ = v___x_1030_;
goto v___jp_987_;
}
else
{
lean_object* v_isInterpreted_1031_; lean_object* v___x_1032_; 
v_isInterpreted_1031_ = lean_ctor_get(v_ctx_958_, 0);
lean_inc_ref(v_isInterpreted_1031_);
lean_inc(v___y_973_);
lean_inc_ref(v___y_972_);
lean_inc(v___y_971_);
lean_inc_ref(v___y_970_);
lean_inc(v___y_969_);
lean_inc_ref(v___y_968_);
lean_inc(v___y_967_);
lean_inc_ref(v___y_966_);
lean_inc(v___y_965_);
lean_inc(v___y_964_);
lean_inc(v_a_1002_);
v___x_1032_ = lean_apply_12(v_isInterpreted_1031_, v_a_1002_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, lean_box(0));
if (lean_ptr_tag(v___x_1032_) == 0)
{
lean_object* v_a_1033_; uint8_t v___x_1034_; 
v_a_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1033_);
lean_dec_ref_known(v___x_1032_, 1);
v___x_1034_ = lean_unbox(v_a_1033_);
lean_dec(v_a_1033_);
if (v___x_1034_ == 0)
{
lean_object* v___x_1035_; lean_object* v___y_1036_; uint8_t v___y_1037_; 
v___x_1035_ = l_Lean_Expr_getAppFn(v_a_1002_);
lean_inc_ref(v___x_1035_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1035_, v___y_972_, v___y_973_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
if (v___y_1037_ == 0)
{
uint8_t v___x_1038_; 
v___x_1038_ = lean_unbox(v___y_1036_);
lean_dec(v___y_1036_);
if (v___x_1038_ == 0)
{
uint8_t v___x_1039_; 
v___x_1039_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1035_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; uint8_t v___x_1041_; 
lean_del_object(v___x_979_);
v___x_1040_ = lean_unsigned_to_nat(0u);
v___x_1041_ = l_Lean_Expr_isApp(v_a_1002_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; 
v___x_1042_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1004_ = v___x_1040_;
v___y_1005_ = v___x_1035_;
v___y_1006_ = v___x_1042_;
goto v___jp_1003_;
}
else
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = l_Lean_Expr_getAppNumArgs(v_a_1002_);
v___x_1044_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1043_, v_a_1002_);
lean_dec(v___x_1043_);
v___y_1004_ = v___x_1040_;
v___y_1005_ = v___x_1035_;
v___y_1006_ = v___x_1044_;
goto v___jp_1003_;
}
}
else
{
lean_dec_ref(v___x_1035_);
goto v___jp_996_;
}
}
else
{
lean_dec_ref(v___x_1035_);
goto v___jp_996_;
}
}
else
{
uint8_t v_tag_1045_; 
lean_dec_ref(v___x_1035_);
lean_del_object(v___x_984_);
lean_dec(v_snd_982_);
lean_dec(v_fst_981_);
lean_del_object(v___x_979_);
lean_dec_ref(v_ctx_958_);
v_tag_1045_ = 1;
struct lean_results_1 _res = {v___y_1036_, v_tag_1045_};
return _res;
}
}
else
{
lean_object* v___x_1046_; 
lean_del_object(v___x_979_);
v___x_1046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1046_, 0, v_fst_981_);
lean_ctor_set(v___x_1046_, 1, v_snd_982_);
v_a_988_ = v___x_1046_;
goto v___jp_987_;
}
}
else
{
lean_object* v_a_1047_; uint8_t v_tag_1048_; 
lean_del_object(v___x_984_);
lean_dec(v_snd_982_);
lean_dec(v_fst_981_);
lean_del_object(v___x_979_);
lean_dec_ref(v_ctx_958_);
v_a_1047_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1047_);
lean_dec_ref_known(v___x_1032_, 1);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v_a_1047_, v_tag_1048_};
return _res;
}
}
}
else
{
uint8_t v_tag_1049_; 
lean_del_object(v___x_984_);
lean_dec(v_snd_982_);
lean_dec(v_fst_981_);
lean_del_object(v___x_979_);
lean_dec_ref(v_ctx_958_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1049_};
return _res;
}
}
else
{
lean_del_object(v___x_979_);
goto v___jp_1000_;
}
}
v___jp_1050_:
{
if (v___y_1051_ == 0)
{
lean_del_object(v___x_979_);
goto v___jp_1000_;
}
else
{
goto v___jp_1025_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20___boxed(lean_object** _args){
lean_object* v_ctx_1057_ = _args[0];
lean_object* v_a_1058_ = _args[1];
lean_object* v_as_1059_ = _args[2];
lean_object* v_sz_1060_ = _args[3];
lean_object* v_i_1061_ = _args[4];
lean_object* v_b_1062_ = _args[5];
lean_object* v___y_1063_ = _args[6];
lean_object* v___y_1064_ = _args[7];
lean_object* v___y_1065_ = _args[8];
lean_object* v___y_1066_ = _args[9];
lean_object* v___y_1067_ = _args[10];
lean_object* v___y_1068_ = _args[11];
lean_object* v___y_1069_ = _args[12];
lean_object* v___y_1070_ = _args[13];
lean_object* v___y_1071_ = _args[14];
lean_object* v___y_1072_ = _args[15];
lean_object* v___y_1073_ = _args[16];
_start:
{
uint8_t v_a_128945__boxed_1074_; size_t v_sz_boxed_1075_; size_t v_i_boxed_1076_; lean_object* v_res_1077_; 
v_a_128945__boxed_1074_ = lean_unbox(v_a_1058_);
v_sz_boxed_1075_ = lean_unbox_usize(v_sz_1060_);
lean_dec(v_sz_1060_);
v_i_boxed_1076_ = lean_unbox_usize(v_i_1061_);
lean_dec(v_i_1061_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(v_ctx_1057_, v_a_128945__boxed_1074_, v_as_1059_, v_sz_boxed_1075_, v_i_boxed_1076_, v_b_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
v_res_1077_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1077_, 0, _res.v0);
}
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec_ref(v_as_1059_);
return v_res_1077_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(lean_object* v_ctx_1078_, uint8_t v_a_1079_, lean_object* v_as_1080_, size_t v_sz_1081_, size_t v_i_1082_, lean_object* v_b_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
uint8_t v___x_1095_; 
v___x_1095_ = lean_usize_dec_lt(v_i_1082_, v_sz_1081_);
if (v___x_1095_ == 0)
{
uint8_t v_tag_1096_; 
lean_dec_ref(v_ctx_1078_);
v_tag_1096_ = 0;
struct lean_results_1 _res = {v_b_1083_, v_tag_1096_};
return _res;
}
else
{
lean_object* v_snd_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1175_; 
v_snd_1097_ = lean_ctor_get(v_b_1083_, 1);
v_isSharedCheck_1175_ = !lean_is_exclusive(v_b_1083_);
if (v_isSharedCheck_1175_ == 0)
{
lean_object* v_unused_1176_; 
v_unused_1176_ = lean_ctor_get(v_b_1083_, 0);
lean_dec(v_unused_1176_);
v___x_1099_ = v_b_1083_;
v_isShared_1100_ = v_isSharedCheck_1175_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_snd_1097_);
lean_dec(v_b_1083_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1175_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v_fst_1101_; lean_object* v_snd_1102_; lean_object* v___x_1104_; uint8_t v_isShared_1105_; uint8_t v_isSharedCheck_1174_; 
v_fst_1101_ = lean_ctor_get(v_snd_1097_, 0);
v_snd_1102_ = lean_ctor_get(v_snd_1097_, 1);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_snd_1097_);
if (v_isSharedCheck_1174_ == 0)
{
v___x_1104_ = v_snd_1097_;
v_isShared_1105_ = v_isSharedCheck_1174_;
goto v_resetjp_1103_;
}
else
{
lean_inc(v_snd_1102_);
lean_inc(v_fst_1101_);
lean_dec(v_snd_1097_);
v___x_1104_ = lean_box(0);
v_isShared_1105_ = v_isSharedCheck_1174_;
goto v_resetjp_1103_;
}
v_resetjp_1103_:
{
lean_object* v___x_1106_; lean_object* v_a_1108_; lean_object* v_a_1122_; lean_object* v___y_1124_; lean_object* v___y_1125_; lean_object* v___y_1126_; uint8_t v___y_1171_; uint8_t v___x_1172_; 
v___x_1106_ = lean_box(0);
v_a_1122_ = lean_array_uget_borrowed(v_as_1080_, v_i_1082_);
v___x_1172_ = l_Lean_Expr_isApp(v_a_1122_);
if (v___x_1172_ == 0)
{
v___y_1171_ = v_a_1079_;
goto v___jp_1170_;
}
else
{
uint8_t v___x_1173_; 
v___x_1173_ = l_Lean_Expr_isEq(v_a_1122_);
if (v___x_1173_ == 0)
{
goto v___jp_1145_;
}
else
{
v___y_1171_ = v_a_1079_;
goto v___jp_1170_;
}
}
v___jp_1107_:
{
lean_object* v___x_1110_; 
if (v_isShared_1105_ == 0)
{
lean_ctor_set(v___x_1104_, 1, v_a_1108_);
lean_ctor_set(v___x_1104_, 0, v___x_1106_);
v___x_1110_ = v___x_1104_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v___x_1106_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_a_1108_);
v___x_1110_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
size_t v___x_1111_; size_t v___x_1112_; 
v___x_1111_ = ((size_t)1ULL);
v___x_1112_ = lean_usize_add(v_i_1082_, v___x_1111_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(v_ctx_1078_, v_a_1079_, v_as_1080_, v_sz_1081_, v___x_1112_, v___x_1110_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
}
}
v___jp_1116_:
{
lean_object* v___x_1118_; 
if (v_isShared_1100_ == 0)
{
lean_ctor_set(v___x_1099_, 1, v_snd_1102_);
lean_ctor_set(v___x_1099_, 0, v_fst_1101_);
v___x_1118_ = v___x_1099_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_fst_1101_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v_snd_1102_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
v_a_1108_ = v___x_1118_;
goto v___jp_1107_;
}
}
v___jp_1120_:
{
lean_object* v___x_1121_; 
v___x_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1121_, 0, v_fst_1101_);
lean_ctor_set(v___x_1121_, 1, v_snd_1102_);
v_a_1108_ = v___x_1121_;
goto v___jp_1107_;
}
v___jp_1123_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; size_t v_sz_1129_; size_t v___x_1130_; lean_object* v___y_1131_; uint8_t v___y_1132_; 
v___x_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1127_, 0, v_snd_1102_);
lean_ctor_set(v___x_1127_, 1, v___y_1125_);
v___x_1128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1128_, 0, v_fst_1101_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
v_sz_1129_ = lean_array_size(v___y_1126_);
v___x_1130_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1078_);
lean_inc(v_a_1122_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1122_, v_ctx_1078_, v___y_1124_, v___y_1126_, v_sz_1129_, v___x_1130_, v___x_1128_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
v___y_1131_ = _res.v0;
v___y_1132_ = _res.v1;
}
lean_dec_ref(v___y_1126_);
if (v___y_1132_ == 0)
{
lean_object* v_snd_1133_; lean_object* v_fst_1134_; lean_object* v_fst_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1142_; 
v_snd_1133_ = lean_ctor_get(v___y_1131_, 1);
lean_inc(v_snd_1133_);
v_fst_1134_ = lean_ctor_get(v___y_1131_, 0);
lean_inc(v_fst_1134_);
lean_dec(v___y_1131_);
v_fst_1135_ = lean_ctor_get(v_snd_1133_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_snd_1133_);
if (v_isSharedCheck_1142_ == 0)
{
lean_object* v_unused_1143_; 
v_unused_1143_ = lean_ctor_get(v_snd_1133_, 1);
lean_dec(v_unused_1143_);
v___x_1137_ = v_snd_1133_;
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_fst_1135_);
lean_dec(v_snd_1133_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1140_; 
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 1, v_fst_1135_);
lean_ctor_set(v___x_1137_, 0, v_fst_1134_);
v___x_1140_ = v___x_1137_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_fst_1134_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v_fst_1135_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
v_a_1108_ = v___x_1140_;
goto v___jp_1107_;
}
}
}
else
{
uint8_t v_tag_1144_; 
lean_del_object(v___x_1104_);
lean_dec_ref(v_ctx_1078_);
v_tag_1144_ = 1;
struct lean_results_1 _res = {v___y_1131_, v_tag_1144_};
return _res;
}
}
v___jp_1145_:
{
uint8_t v___x_1146_; 
v___x_1146_ = l_Lean_Expr_isHEq(v_a_1122_);
if (v___x_1146_ == 0)
{
lean_object* v___y_1147_; uint8_t v___y_1148_; 
lean_inc(v_a_1122_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1122_, v___y_1084_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
v___y_1147_ = _res.v0;
v___y_1148_ = _res.v1;
}
if (v___y_1148_ == 0)
{
uint8_t v___x_1149_; 
v___x_1149_ = lean_unbox(v___y_1147_);
lean_dec(v___y_1147_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; 
lean_del_object(v___x_1099_);
v___x_1150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1150_, 0, v_fst_1101_);
lean_ctor_set(v___x_1150_, 1, v_snd_1102_);
v_a_1108_ = v___x_1150_;
goto v___jp_1107_;
}
else
{
lean_object* v_isInterpreted_1151_; lean_object* v___x_1152_; 
v_isInterpreted_1151_ = lean_ctor_get(v_ctx_1078_, 0);
lean_inc_ref(v_isInterpreted_1151_);
lean_inc(v___y_1093_);
lean_inc_ref(v___y_1092_);
lean_inc(v___y_1091_);
lean_inc_ref(v___y_1090_);
lean_inc(v___y_1089_);
lean_inc_ref(v___y_1088_);
lean_inc(v___y_1087_);
lean_inc_ref(v___y_1086_);
lean_inc(v___y_1085_);
lean_inc(v___y_1084_);
lean_inc(v_a_1122_);
v___x_1152_ = lean_apply_12(v_isInterpreted_1151_, v_a_1122_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, lean_box(0));
if (lean_ptr_tag(v___x_1152_) == 0)
{
lean_object* v_a_1153_; uint8_t v___x_1154_; 
v_a_1153_ = lean_ctor_get(v___x_1152_, 0);
lean_inc(v_a_1153_);
lean_dec_ref_known(v___x_1152_, 1);
v___x_1154_ = lean_unbox(v_a_1153_);
lean_dec(v_a_1153_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; lean_object* v___y_1156_; uint8_t v___y_1157_; 
v___x_1155_ = l_Lean_Expr_getAppFn(v_a_1122_);
lean_inc_ref(v___x_1155_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1155_, v___y_1092_, v___y_1093_);
v___y_1156_ = _res.v0;
v___y_1157_ = _res.v1;
}
if (v___y_1157_ == 0)
{
uint8_t v___x_1158_; 
v___x_1158_ = lean_unbox(v___y_1156_);
lean_dec(v___y_1156_);
if (v___x_1158_ == 0)
{
uint8_t v___x_1159_; 
v___x_1159_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1155_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; uint8_t v___x_1161_; 
lean_del_object(v___x_1099_);
v___x_1160_ = lean_unsigned_to_nat(0u);
v___x_1161_ = l_Lean_Expr_isApp(v_a_1122_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; 
v___x_1162_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1124_ = v___x_1155_;
v___y_1125_ = v___x_1160_;
v___y_1126_ = v___x_1162_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = l_Lean_Expr_getAppNumArgs(v_a_1122_);
v___x_1164_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1163_, v_a_1122_);
lean_dec(v___x_1163_);
v___y_1124_ = v___x_1155_;
v___y_1125_ = v___x_1160_;
v___y_1126_ = v___x_1164_;
goto v___jp_1123_;
}
}
else
{
lean_dec_ref(v___x_1155_);
goto v___jp_1116_;
}
}
else
{
lean_dec_ref(v___x_1155_);
goto v___jp_1116_;
}
}
else
{
uint8_t v_tag_1165_; 
lean_dec_ref(v___x_1155_);
lean_del_object(v___x_1104_);
lean_dec(v_snd_1102_);
lean_dec(v_fst_1101_);
lean_del_object(v___x_1099_);
lean_dec_ref(v_ctx_1078_);
v_tag_1165_ = 1;
struct lean_results_1 _res = {v___y_1156_, v_tag_1165_};
return _res;
}
}
else
{
lean_object* v___x_1166_; 
lean_del_object(v___x_1099_);
v___x_1166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1166_, 0, v_fst_1101_);
lean_ctor_set(v___x_1166_, 1, v_snd_1102_);
v_a_1108_ = v___x_1166_;
goto v___jp_1107_;
}
}
else
{
lean_object* v_a_1167_; uint8_t v_tag_1168_; 
lean_del_object(v___x_1104_);
lean_dec(v_snd_1102_);
lean_dec(v_fst_1101_);
lean_del_object(v___x_1099_);
lean_dec_ref(v_ctx_1078_);
v_a_1167_ = lean_ctor_get(v___x_1152_, 0);
lean_inc(v_a_1167_);
lean_dec_ref_known(v___x_1152_, 1);
v_tag_1168_ = 1;
struct lean_results_1 _res = {v_a_1167_, v_tag_1168_};
return _res;
}
}
}
else
{
uint8_t v_tag_1169_; 
lean_del_object(v___x_1104_);
lean_dec(v_snd_1102_);
lean_dec(v_fst_1101_);
lean_del_object(v___x_1099_);
lean_dec_ref(v_ctx_1078_);
v_tag_1169_ = 1;
struct lean_results_1 _res = {v___y_1147_, v_tag_1169_};
return _res;
}
}
else
{
lean_del_object(v___x_1099_);
goto v___jp_1120_;
}
}
v___jp_1170_:
{
if (v___y_1171_ == 0)
{
lean_del_object(v___x_1099_);
goto v___jp_1120_;
}
else
{
goto v___jp_1145_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15___boxed(lean_object** _args){
lean_object* v_ctx_1177_ = _args[0];
lean_object* v_a_1178_ = _args[1];
lean_object* v_as_1179_ = _args[2];
lean_object* v_sz_1180_ = _args[3];
lean_object* v_i_1181_ = _args[4];
lean_object* v_b_1182_ = _args[5];
lean_object* v___y_1183_ = _args[6];
lean_object* v___y_1184_ = _args[7];
lean_object* v___y_1185_ = _args[8];
lean_object* v___y_1186_ = _args[9];
lean_object* v___y_1187_ = _args[10];
lean_object* v___y_1188_ = _args[11];
lean_object* v___y_1189_ = _args[12];
lean_object* v___y_1190_ = _args[13];
lean_object* v___y_1191_ = _args[14];
lean_object* v___y_1192_ = _args[15];
lean_object* v___y_1193_ = _args[16];
_start:
{
uint8_t v_a_129142__boxed_1194_; size_t v_sz_boxed_1195_; size_t v_i_boxed_1196_; lean_object* v_res_1197_; 
v_a_129142__boxed_1194_ = lean_unbox(v_a_1178_);
v_sz_boxed_1195_ = lean_unbox_usize(v_sz_1180_);
lean_dec(v_sz_1180_);
v_i_boxed_1196_ = lean_unbox_usize(v_i_1181_);
lean_dec(v_i_1181_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(v_ctx_1177_, v_a_129142__boxed_1194_, v_as_1179_, v_sz_boxed_1195_, v_i_boxed_1196_, v_b_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
v_res_1197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1197_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v_as_1179_);
return v_res_1197_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(lean_object* v_ctx_1198_, uint8_t v_a_1199_, lean_object* v_as_1200_, size_t v_sz_1201_, size_t v_i_1202_, lean_object* v_b_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
uint8_t v___x_1215_; 
v___x_1215_ = lean_usize_dec_lt(v_i_1202_, v_sz_1201_);
if (v___x_1215_ == 0)
{
uint8_t v_tag_1216_; 
lean_dec_ref(v_ctx_1198_);
v_tag_1216_ = 0;
struct lean_results_1 _res = {v_b_1203_, v_tag_1216_};
return _res;
}
else
{
lean_object* v_snd_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1295_; 
v_snd_1217_ = lean_ctor_get(v_b_1203_, 1);
v_isSharedCheck_1295_ = !lean_is_exclusive(v_b_1203_);
if (v_isSharedCheck_1295_ == 0)
{
lean_object* v_unused_1296_; 
v_unused_1296_ = lean_ctor_get(v_b_1203_, 0);
lean_dec(v_unused_1296_);
v___x_1219_ = v_b_1203_;
v_isShared_1220_ = v_isSharedCheck_1295_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_snd_1217_);
lean_dec(v_b_1203_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1295_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v_fst_1221_; lean_object* v_snd_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1294_; 
v_fst_1221_ = lean_ctor_get(v_snd_1217_, 0);
v_snd_1222_ = lean_ctor_get(v_snd_1217_, 1);
v_isSharedCheck_1294_ = !lean_is_exclusive(v_snd_1217_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1224_ = v_snd_1217_;
v_isShared_1225_ = v_isSharedCheck_1294_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_snd_1222_);
lean_inc(v_fst_1221_);
lean_dec(v_snd_1217_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1294_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; lean_object* v_a_1228_; lean_object* v_a_1242_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; uint8_t v___y_1291_; uint8_t v___x_1292_; 
v___x_1226_ = lean_box(0);
v_a_1242_ = lean_array_uget_borrowed(v_as_1200_, v_i_1202_);
v___x_1292_ = l_Lean_Expr_isApp(v_a_1242_);
if (v___x_1292_ == 0)
{
v___y_1291_ = v_a_1199_;
goto v___jp_1290_;
}
else
{
uint8_t v___x_1293_; 
v___x_1293_ = l_Lean_Expr_isEq(v_a_1242_);
if (v___x_1293_ == 0)
{
goto v___jp_1265_;
}
else
{
v___y_1291_ = v_a_1199_;
goto v___jp_1290_;
}
}
v___jp_1227_:
{
lean_object* v___x_1230_; 
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 1, v_a_1228_);
lean_ctor_set(v___x_1224_, 0, v___x_1226_);
v___x_1230_ = v___x_1224_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1226_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_a_1228_);
v___x_1230_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
size_t v___x_1231_; size_t v___x_1232_; 
v___x_1231_ = ((size_t)1ULL);
v___x_1232_ = lean_usize_add(v_i_1202_, v___x_1231_);
v_i_1202_ = v___x_1232_;
v_b_1203_ = v___x_1230_;
goto _start;
}
}
v___jp_1236_:
{
lean_object* v___x_1238_; 
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 1, v_snd_1222_);
lean_ctor_set(v___x_1219_, 0, v_fst_1221_);
v___x_1238_ = v___x_1219_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_fst_1221_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_snd_1222_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
v_a_1228_ = v___x_1238_;
goto v___jp_1227_;
}
}
v___jp_1240_:
{
lean_object* v___x_1241_; 
v___x_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1241_, 0, v_fst_1221_);
lean_ctor_set(v___x_1241_, 1, v_snd_1222_);
v_a_1228_ = v___x_1241_;
goto v___jp_1227_;
}
v___jp_1243_:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; size_t v_sz_1249_; size_t v___x_1250_; lean_object* v___y_1251_; uint8_t v___y_1252_; 
v___x_1247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1247_, 0, v_snd_1222_);
lean_ctor_set(v___x_1247_, 1, v___y_1245_);
v___x_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1248_, 0, v_fst_1221_);
lean_ctor_set(v___x_1248_, 1, v___x_1247_);
v_sz_1249_ = lean_array_size(v___y_1246_);
v___x_1250_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1198_);
lean_inc(v_a_1242_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1242_, v_ctx_1198_, v___y_1244_, v___y_1246_, v_sz_1249_, v___x_1250_, v___x_1248_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1251_ = _res.v0;
v___y_1252_ = _res.v1;
}
lean_dec_ref(v___y_1246_);
if (v___y_1252_ == 0)
{
lean_object* v_snd_1253_; lean_object* v_fst_1254_; lean_object* v_fst_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1262_; 
v_snd_1253_ = lean_ctor_get(v___y_1251_, 1);
lean_inc(v_snd_1253_);
v_fst_1254_ = lean_ctor_get(v___y_1251_, 0);
lean_inc(v_fst_1254_);
lean_dec(v___y_1251_);
v_fst_1255_ = lean_ctor_get(v_snd_1253_, 0);
v_isSharedCheck_1262_ = !lean_is_exclusive(v_snd_1253_);
if (v_isSharedCheck_1262_ == 0)
{
lean_object* v_unused_1263_; 
v_unused_1263_ = lean_ctor_get(v_snd_1253_, 1);
lean_dec(v_unused_1263_);
v___x_1257_ = v_snd_1253_;
v_isShared_1258_ = v_isSharedCheck_1262_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_fst_1255_);
lean_dec(v_snd_1253_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1262_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v___x_1260_; 
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v_fst_1255_);
lean_ctor_set(v___x_1257_, 0, v_fst_1254_);
v___x_1260_ = v___x_1257_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_fst_1254_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_fst_1255_);
v___x_1260_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
v_a_1228_ = v___x_1260_;
goto v___jp_1227_;
}
}
}
else
{
uint8_t v_tag_1264_; 
lean_del_object(v___x_1224_);
lean_dec_ref(v_ctx_1198_);
v_tag_1264_ = 1;
struct lean_results_1 _res = {v___y_1251_, v_tag_1264_};
return _res;
}
}
v___jp_1265_:
{
uint8_t v___x_1266_; 
v___x_1266_ = l_Lean_Expr_isHEq(v_a_1242_);
if (v___x_1266_ == 0)
{
lean_object* v___y_1267_; uint8_t v___y_1268_; 
lean_inc(v_a_1242_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1242_, v___y_1204_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
if (v___y_1268_ == 0)
{
uint8_t v___x_1269_; 
v___x_1269_ = lean_unbox(v___y_1267_);
lean_dec(v___y_1267_);
if (v___x_1269_ == 0)
{
lean_object* v___x_1270_; 
lean_del_object(v___x_1219_);
v___x_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1270_, 0, v_fst_1221_);
lean_ctor_set(v___x_1270_, 1, v_snd_1222_);
v_a_1228_ = v___x_1270_;
goto v___jp_1227_;
}
else
{
lean_object* v_isInterpreted_1271_; lean_object* v___x_1272_; 
v_isInterpreted_1271_ = lean_ctor_get(v_ctx_1198_, 0);
lean_inc_ref(v_isInterpreted_1271_);
lean_inc(v___y_1213_);
lean_inc_ref(v___y_1212_);
lean_inc(v___y_1211_);
lean_inc_ref(v___y_1210_);
lean_inc(v___y_1209_);
lean_inc_ref(v___y_1208_);
lean_inc(v___y_1207_);
lean_inc_ref(v___y_1206_);
lean_inc(v___y_1205_);
lean_inc(v___y_1204_);
lean_inc(v_a_1242_);
v___x_1272_ = lean_apply_12(v_isInterpreted_1271_, v_a_1242_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, lean_box(0));
if (lean_ptr_tag(v___x_1272_) == 0)
{
lean_object* v_a_1273_; uint8_t v___x_1274_; 
v_a_1273_ = lean_ctor_get(v___x_1272_, 0);
lean_inc(v_a_1273_);
lean_dec_ref_known(v___x_1272_, 1);
v___x_1274_ = lean_unbox(v_a_1273_);
lean_dec(v_a_1273_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1275_; lean_object* v___y_1276_; uint8_t v___y_1277_; 
v___x_1275_ = l_Lean_Expr_getAppFn(v_a_1242_);
lean_inc_ref(v___x_1275_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1275_, v___y_1212_, v___y_1213_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
uint8_t v___x_1278_; 
v___x_1278_ = lean_unbox(v___y_1276_);
lean_dec(v___y_1276_);
if (v___x_1278_ == 0)
{
uint8_t v___x_1279_; 
v___x_1279_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1275_);
if (v___x_1279_ == 0)
{
lean_object* v___x_1280_; uint8_t v___x_1281_; 
lean_del_object(v___x_1219_);
v___x_1280_ = lean_unsigned_to_nat(0u);
v___x_1281_ = l_Lean_Expr_isApp(v_a_1242_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; 
v___x_1282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1244_ = v___x_1275_;
v___y_1245_ = v___x_1280_;
v___y_1246_ = v___x_1282_;
goto v___jp_1243_;
}
else
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = l_Lean_Expr_getAppNumArgs(v_a_1242_);
v___x_1284_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1283_, v_a_1242_);
lean_dec(v___x_1283_);
v___y_1244_ = v___x_1275_;
v___y_1245_ = v___x_1280_;
v___y_1246_ = v___x_1284_;
goto v___jp_1243_;
}
}
else
{
lean_dec_ref(v___x_1275_);
goto v___jp_1236_;
}
}
else
{
lean_dec_ref(v___x_1275_);
goto v___jp_1236_;
}
}
else
{
uint8_t v_tag_1285_; 
lean_dec_ref(v___x_1275_);
lean_del_object(v___x_1224_);
lean_dec(v_snd_1222_);
lean_dec(v_fst_1221_);
lean_del_object(v___x_1219_);
lean_dec_ref(v_ctx_1198_);
v_tag_1285_ = 1;
struct lean_results_1 _res = {v___y_1276_, v_tag_1285_};
return _res;
}
}
else
{
lean_object* v___x_1286_; 
lean_del_object(v___x_1219_);
v___x_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1286_, 0, v_fst_1221_);
lean_ctor_set(v___x_1286_, 1, v_snd_1222_);
v_a_1228_ = v___x_1286_;
goto v___jp_1227_;
}
}
else
{
lean_object* v_a_1287_; uint8_t v_tag_1288_; 
lean_del_object(v___x_1224_);
lean_dec(v_snd_1222_);
lean_dec(v_fst_1221_);
lean_del_object(v___x_1219_);
lean_dec_ref(v_ctx_1198_);
v_a_1287_ = lean_ctor_get(v___x_1272_, 0);
lean_inc(v_a_1287_);
lean_dec_ref_known(v___x_1272_, 1);
v_tag_1288_ = 1;
struct lean_results_1 _res = {v_a_1287_, v_tag_1288_};
return _res;
}
}
}
else
{
uint8_t v_tag_1289_; 
lean_del_object(v___x_1224_);
lean_dec(v_snd_1222_);
lean_dec(v_fst_1221_);
lean_del_object(v___x_1219_);
lean_dec_ref(v_ctx_1198_);
v_tag_1289_ = 1;
struct lean_results_1 _res = {v___y_1267_, v_tag_1289_};
return _res;
}
}
else
{
lean_del_object(v___x_1219_);
goto v___jp_1240_;
}
}
v___jp_1290_:
{
if (v___y_1291_ == 0)
{
lean_del_object(v___x_1219_);
goto v___jp_1240_;
}
else
{
goto v___jp_1265_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26___boxed(lean_object** _args){
lean_object* v_ctx_1297_ = _args[0];
lean_object* v_a_1298_ = _args[1];
lean_object* v_as_1299_ = _args[2];
lean_object* v_sz_1300_ = _args[3];
lean_object* v_i_1301_ = _args[4];
lean_object* v_b_1302_ = _args[5];
lean_object* v___y_1303_ = _args[6];
lean_object* v___y_1304_ = _args[7];
lean_object* v___y_1305_ = _args[8];
lean_object* v___y_1306_ = _args[9];
lean_object* v___y_1307_ = _args[10];
lean_object* v___y_1308_ = _args[11];
lean_object* v___y_1309_ = _args[12];
lean_object* v___y_1310_ = _args[13];
lean_object* v___y_1311_ = _args[14];
lean_object* v___y_1312_ = _args[15];
lean_object* v___y_1313_ = _args[16];
_start:
{
uint8_t v_a_129339__boxed_1314_; size_t v_sz_boxed_1315_; size_t v_i_boxed_1316_; lean_object* v_res_1317_; 
v_a_129339__boxed_1314_ = lean_unbox(v_a_1298_);
v_sz_boxed_1315_ = lean_unbox_usize(v_sz_1300_);
lean_dec(v_sz_1300_);
v_i_boxed_1316_ = lean_unbox_usize(v_i_1301_);
lean_dec(v_i_1301_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(v_ctx_1297_, v_a_129339__boxed_1314_, v_as_1299_, v_sz_boxed_1315_, v_i_boxed_1316_, v_b_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
v_res_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1317_, 0, _res.v0);
}
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec_ref(v___y_1309_);
lean_dec(v___y_1308_);
lean_dec_ref(v___y_1307_);
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
lean_dec(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v_as_1299_);
return v_res_1317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(lean_object* v_ctx_1318_, uint8_t v_a_1319_, lean_object* v_as_1320_, size_t v_sz_1321_, size_t v_i_1322_, lean_object* v_b_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
uint8_t v___x_1335_; 
v___x_1335_ = lean_usize_dec_lt(v_i_1322_, v_sz_1321_);
if (v___x_1335_ == 0)
{
uint8_t v_tag_1336_; 
lean_dec_ref(v_ctx_1318_);
v_tag_1336_ = 0;
struct lean_results_1 _res = {v_b_1323_, v_tag_1336_};
return _res;
}
else
{
lean_object* v_snd_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1415_; 
v_snd_1337_ = lean_ctor_get(v_b_1323_, 1);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_b_1323_);
if (v_isSharedCheck_1415_ == 0)
{
lean_object* v_unused_1416_; 
v_unused_1416_ = lean_ctor_get(v_b_1323_, 0);
lean_dec(v_unused_1416_);
v___x_1339_ = v_b_1323_;
v_isShared_1340_ = v_isSharedCheck_1415_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_snd_1337_);
lean_dec(v_b_1323_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1415_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v_fst_1341_; lean_object* v_snd_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1414_; 
v_fst_1341_ = lean_ctor_get(v_snd_1337_, 0);
v_snd_1342_ = lean_ctor_get(v_snd_1337_, 1);
v_isSharedCheck_1414_ = !lean_is_exclusive(v_snd_1337_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1344_ = v_snd_1337_;
v_isShared_1345_ = v_isSharedCheck_1414_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_snd_1342_);
lean_inc(v_fst_1341_);
lean_dec(v_snd_1337_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1414_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1346_; lean_object* v_a_1348_; lean_object* v_a_1362_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1366_; uint8_t v___y_1411_; uint8_t v___x_1412_; 
v___x_1346_ = lean_box(0);
v_a_1362_ = lean_array_uget_borrowed(v_as_1320_, v_i_1322_);
v___x_1412_ = l_Lean_Expr_isApp(v_a_1362_);
if (v___x_1412_ == 0)
{
v___y_1411_ = v_a_1319_;
goto v___jp_1410_;
}
else
{
uint8_t v___x_1413_; 
v___x_1413_ = l_Lean_Expr_isEq(v_a_1362_);
if (v___x_1413_ == 0)
{
goto v___jp_1385_;
}
else
{
v___y_1411_ = v_a_1319_;
goto v___jp_1410_;
}
}
v___jp_1347_:
{
lean_object* v___x_1350_; 
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 1, v_a_1348_);
lean_ctor_set(v___x_1344_, 0, v___x_1346_);
v___x_1350_ = v___x_1344_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1346_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_a_1348_);
v___x_1350_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
size_t v___x_1351_; size_t v___x_1352_; 
v___x_1351_ = ((size_t)1ULL);
v___x_1352_ = lean_usize_add(v_i_1322_, v___x_1351_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(v_ctx_1318_, v_a_1319_, v_as_1320_, v_sz_1321_, v___x_1352_, v___x_1350_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
}
}
v___jp_1356_:
{
lean_object* v___x_1358_; 
if (v_isShared_1340_ == 0)
{
lean_ctor_set(v___x_1339_, 1, v_snd_1342_);
lean_ctor_set(v___x_1339_, 0, v_fst_1341_);
v___x_1358_ = v___x_1339_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_fst_1341_);
lean_ctor_set(v_reuseFailAlloc_1359_, 1, v_snd_1342_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
v_a_1348_ = v___x_1358_;
goto v___jp_1347_;
}
}
v___jp_1360_:
{
lean_object* v___x_1361_; 
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v_fst_1341_);
lean_ctor_set(v___x_1361_, 1, v_snd_1342_);
v_a_1348_ = v___x_1361_;
goto v___jp_1347_;
}
v___jp_1363_:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; size_t v_sz_1369_; size_t v___x_1370_; lean_object* v___y_1371_; uint8_t v___y_1372_; 
v___x_1367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1367_, 0, v_snd_1342_);
lean_ctor_set(v___x_1367_, 1, v___y_1365_);
v___x_1368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1368_, 0, v_fst_1341_);
lean_ctor_set(v___x_1368_, 1, v___x_1367_);
v_sz_1369_ = lean_array_size(v___y_1366_);
v___x_1370_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1318_);
lean_inc(v_a_1362_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1362_, v_ctx_1318_, v___y_1364_, v___y_1366_, v_sz_1369_, v___x_1370_, v___x_1368_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
v___y_1371_ = _res.v0;
v___y_1372_ = _res.v1;
}
lean_dec_ref(v___y_1366_);
if (v___y_1372_ == 0)
{
lean_object* v_snd_1373_; lean_object* v_fst_1374_; lean_object* v_fst_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1382_; 
v_snd_1373_ = lean_ctor_get(v___y_1371_, 1);
lean_inc(v_snd_1373_);
v_fst_1374_ = lean_ctor_get(v___y_1371_, 0);
lean_inc(v_fst_1374_);
lean_dec(v___y_1371_);
v_fst_1375_ = lean_ctor_get(v_snd_1373_, 0);
v_isSharedCheck_1382_ = !lean_is_exclusive(v_snd_1373_);
if (v_isSharedCheck_1382_ == 0)
{
lean_object* v_unused_1383_; 
v_unused_1383_ = lean_ctor_get(v_snd_1373_, 1);
lean_dec(v_unused_1383_);
v___x_1377_ = v_snd_1373_;
v_isShared_1378_ = v_isSharedCheck_1382_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_fst_1375_);
lean_dec(v_snd_1373_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1382_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1380_; 
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 1, v_fst_1375_);
lean_ctor_set(v___x_1377_, 0, v_fst_1374_);
v___x_1380_ = v___x_1377_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v_fst_1374_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_fst_1375_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
v_a_1348_ = v___x_1380_;
goto v___jp_1347_;
}
}
}
else
{
uint8_t v_tag_1384_; 
lean_del_object(v___x_1344_);
lean_dec_ref(v_ctx_1318_);
v_tag_1384_ = 1;
struct lean_results_1 _res = {v___y_1371_, v_tag_1384_};
return _res;
}
}
v___jp_1385_:
{
uint8_t v___x_1386_; 
v___x_1386_ = l_Lean_Expr_isHEq(v_a_1362_);
if (v___x_1386_ == 0)
{
lean_object* v___y_1387_; uint8_t v___y_1388_; 
lean_inc(v_a_1362_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1362_, v___y_1324_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
v___y_1387_ = _res.v0;
v___y_1388_ = _res.v1;
}
if (v___y_1388_ == 0)
{
uint8_t v___x_1389_; 
v___x_1389_ = lean_unbox(v___y_1387_);
lean_dec(v___y_1387_);
if (v___x_1389_ == 0)
{
lean_object* v___x_1390_; 
lean_del_object(v___x_1339_);
v___x_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1390_, 0, v_fst_1341_);
lean_ctor_set(v___x_1390_, 1, v_snd_1342_);
v_a_1348_ = v___x_1390_;
goto v___jp_1347_;
}
else
{
lean_object* v_isInterpreted_1391_; lean_object* v___x_1392_; 
v_isInterpreted_1391_ = lean_ctor_get(v_ctx_1318_, 0);
lean_inc_ref(v_isInterpreted_1391_);
lean_inc(v___y_1333_);
lean_inc_ref(v___y_1332_);
lean_inc(v___y_1331_);
lean_inc_ref(v___y_1330_);
lean_inc(v___y_1329_);
lean_inc_ref(v___y_1328_);
lean_inc(v___y_1327_);
lean_inc_ref(v___y_1326_);
lean_inc(v___y_1325_);
lean_inc(v___y_1324_);
lean_inc(v_a_1362_);
v___x_1392_ = lean_apply_12(v_isInterpreted_1391_, v_a_1362_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, lean_box(0));
if (lean_ptr_tag(v___x_1392_) == 0)
{
lean_object* v_a_1393_; uint8_t v___x_1394_; 
v_a_1393_ = lean_ctor_get(v___x_1392_, 0);
lean_inc(v_a_1393_);
lean_dec_ref_known(v___x_1392_, 1);
v___x_1394_ = lean_unbox(v_a_1393_);
lean_dec(v_a_1393_);
if (v___x_1394_ == 0)
{
lean_object* v___x_1395_; lean_object* v___y_1396_; uint8_t v___y_1397_; 
v___x_1395_ = l_Lean_Expr_getAppFn(v_a_1362_);
lean_inc_ref(v___x_1395_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1395_, v___y_1332_, v___y_1333_);
v___y_1396_ = _res.v0;
v___y_1397_ = _res.v1;
}
if (v___y_1397_ == 0)
{
uint8_t v___x_1398_; 
v___x_1398_ = lean_unbox(v___y_1396_);
lean_dec(v___y_1396_);
if (v___x_1398_ == 0)
{
uint8_t v___x_1399_; 
v___x_1399_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1395_);
if (v___x_1399_ == 0)
{
lean_object* v___x_1400_; uint8_t v___x_1401_; 
lean_del_object(v___x_1339_);
v___x_1400_ = lean_unsigned_to_nat(0u);
v___x_1401_ = l_Lean_Expr_isApp(v_a_1362_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; 
v___x_1402_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1364_ = v___x_1395_;
v___y_1365_ = v___x_1400_;
v___y_1366_ = v___x_1402_;
goto v___jp_1363_;
}
else
{
lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1403_ = l_Lean_Expr_getAppNumArgs(v_a_1362_);
v___x_1404_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1403_, v_a_1362_);
lean_dec(v___x_1403_);
v___y_1364_ = v___x_1395_;
v___y_1365_ = v___x_1400_;
v___y_1366_ = v___x_1404_;
goto v___jp_1363_;
}
}
else
{
lean_dec_ref(v___x_1395_);
goto v___jp_1356_;
}
}
else
{
lean_dec_ref(v___x_1395_);
goto v___jp_1356_;
}
}
else
{
uint8_t v_tag_1405_; 
lean_dec_ref(v___x_1395_);
lean_del_object(v___x_1344_);
lean_dec(v_snd_1342_);
lean_dec(v_fst_1341_);
lean_del_object(v___x_1339_);
lean_dec_ref(v_ctx_1318_);
v_tag_1405_ = 1;
struct lean_results_1 _res = {v___y_1396_, v_tag_1405_};
return _res;
}
}
else
{
lean_object* v___x_1406_; 
lean_del_object(v___x_1339_);
v___x_1406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1406_, 0, v_fst_1341_);
lean_ctor_set(v___x_1406_, 1, v_snd_1342_);
v_a_1348_ = v___x_1406_;
goto v___jp_1347_;
}
}
else
{
lean_object* v_a_1407_; uint8_t v_tag_1408_; 
lean_del_object(v___x_1344_);
lean_dec(v_snd_1342_);
lean_dec(v_fst_1341_);
lean_del_object(v___x_1339_);
lean_dec_ref(v_ctx_1318_);
v_a_1407_ = lean_ctor_get(v___x_1392_, 0);
lean_inc(v_a_1407_);
lean_dec_ref_known(v___x_1392_, 1);
v_tag_1408_ = 1;
struct lean_results_1 _res = {v_a_1407_, v_tag_1408_};
return _res;
}
}
}
else
{
uint8_t v_tag_1409_; 
lean_del_object(v___x_1344_);
lean_dec(v_snd_1342_);
lean_dec(v_fst_1341_);
lean_del_object(v___x_1339_);
lean_dec_ref(v_ctx_1318_);
v_tag_1409_ = 1;
struct lean_results_1 _res = {v___y_1387_, v_tag_1409_};
return _res;
}
}
else
{
lean_del_object(v___x_1339_);
goto v___jp_1360_;
}
}
v___jp_1410_:
{
if (v___y_1411_ == 0)
{
lean_del_object(v___x_1339_);
goto v___jp_1360_;
}
else
{
goto v___jp_1385_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18___boxed(lean_object** _args){
lean_object* v_ctx_1417_ = _args[0];
lean_object* v_a_1418_ = _args[1];
lean_object* v_as_1419_ = _args[2];
lean_object* v_sz_1420_ = _args[3];
lean_object* v_i_1421_ = _args[4];
lean_object* v_b_1422_ = _args[5];
lean_object* v___y_1423_ = _args[6];
lean_object* v___y_1424_ = _args[7];
lean_object* v___y_1425_ = _args[8];
lean_object* v___y_1426_ = _args[9];
lean_object* v___y_1427_ = _args[10];
lean_object* v___y_1428_ = _args[11];
lean_object* v___y_1429_ = _args[12];
lean_object* v___y_1430_ = _args[13];
lean_object* v___y_1431_ = _args[14];
lean_object* v___y_1432_ = _args[15];
lean_object* v___y_1433_ = _args[16];
_start:
{
uint8_t v_a_129536__boxed_1434_; size_t v_sz_boxed_1435_; size_t v_i_boxed_1436_; lean_object* v_res_1437_; 
v_a_129536__boxed_1434_ = lean_unbox(v_a_1418_);
v_sz_boxed_1435_ = lean_unbox_usize(v_sz_1420_);
lean_dec(v_sz_1420_);
v_i_boxed_1436_ = lean_unbox_usize(v_i_1421_);
lean_dec(v_i_1421_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(v_ctx_1417_, v_a_129536__boxed_1434_, v_as_1419_, v_sz_boxed_1435_, v_i_boxed_1436_, v_b_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_);
v_res_1437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1437_, 0, _res.v0);
}
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec(v___y_1430_);
lean_dec_ref(v___y_1429_);
lean_dec(v___y_1428_);
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec(v___y_1423_);
lean_dec_ref(v_as_1419_);
return v_res_1437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(lean_object* v_init_1438_, lean_object* v_ctx_1439_, uint8_t v_a_1440_, lean_object* v_n_1441_, lean_object* v_b_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
if (lean_ptr_tag(v_n_1441_) == 0)
{
lean_object* v_cs_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; size_t v_sz_1457_; size_t v___x_1458_; lean_object* v___y_1459_; uint8_t v___y_1460_; 
v_cs_1454_ = lean_ctor_get(v_n_1441_, 0);
v___x_1455_ = lean_box(0);
v___x_1456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
lean_ctor_set(v___x_1456_, 1, v_b_1442_);
v_sz_1457_ = lean_array_size(v_cs_1454_);
v___x_1458_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(v_init_1438_, v_ctx_1439_, v_a_1440_, v_cs_1454_, v_sz_1457_, v___x_1458_, v___x_1456_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
v___y_1459_ = _res.v0;
v___y_1460_ = _res.v1;
}
if (v___y_1460_ == 0)
{
lean_object* v_fst_1461_; 
v_fst_1461_ = lean_ctor_get(v___y_1459_, 0);
if (!lean_is_scalar(v_fst_1461_))
{
lean_object* v_val_1465_; uint8_t v_tag_1466_; 
lean_inc_ref(v_fst_1461_);
lean_dec(v___y_1459_);
v_val_1465_ = lean_ctor_get(v_fst_1461_, 0);
lean_inc(v_val_1465_);
lean_dec_ref_known(v_fst_1461_, 1);
v_tag_1466_ = 0;
struct lean_results_1 _res = {v_val_1465_, v_tag_1466_};
return _res;
}
else
{
lean_object* v_snd_1462_; lean_object* v___x_1463_; uint8_t v_tag_1464_; 
v_snd_1462_ = lean_ctor_get(v___y_1459_, 1);
lean_inc(v_snd_1462_);
lean_dec(v___y_1459_);
v___x_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1463_, 0, v_snd_1462_);
v_tag_1464_ = 0;
struct lean_results_1 _res = {v___x_1463_, v_tag_1464_};
return _res;
}
}
else
{
uint8_t v_tag_1467_; 
v_tag_1467_ = 1;
struct lean_results_1 _res = {v___y_1459_, v_tag_1467_};
return _res;
}
}
else
{
lean_object* v_vs_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; size_t v_sz_1471_; size_t v___x_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; 
v_vs_1468_ = lean_ctor_get(v_n_1441_, 0);
v___x_1469_ = lean_box(0);
v___x_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1469_);
lean_ctor_set(v___x_1470_, 1, v_b_1442_);
v_sz_1471_ = lean_array_size(v_vs_1468_);
v___x_1472_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(v_ctx_1439_, v_a_1440_, v_vs_1468_, v_sz_1471_, v___x_1472_, v___x_1470_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
if (v___y_1474_ == 0)
{
lean_object* v_fst_1475_; 
v_fst_1475_ = lean_ctor_get(v___y_1473_, 0);
if (!lean_is_scalar(v_fst_1475_))
{
lean_object* v_val_1479_; uint8_t v_tag_1480_; 
lean_inc_ref(v_fst_1475_);
lean_dec(v___y_1473_);
v_val_1479_ = lean_ctor_get(v_fst_1475_, 0);
lean_inc(v_val_1479_);
lean_dec_ref_known(v_fst_1475_, 1);
v_tag_1480_ = 0;
struct lean_results_1 _res = {v_val_1479_, v_tag_1480_};
return _res;
}
else
{
lean_object* v_snd_1476_; lean_object* v___x_1477_; uint8_t v_tag_1478_; 
v_snd_1476_ = lean_ctor_get(v___y_1473_, 1);
lean_inc(v_snd_1476_);
lean_dec(v___y_1473_);
v___x_1477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1477_, 0, v_snd_1476_);
v_tag_1478_ = 0;
struct lean_results_1 _res = {v___x_1477_, v_tag_1478_};
return _res;
}
}
else
{
uint8_t v_tag_1481_; 
v_tag_1481_ = 1;
struct lean_results_1 _res = {v___y_1473_, v_tag_1481_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(lean_object* v_init_1482_, lean_object* v_ctx_1483_, uint8_t v_a_1484_, lean_object* v_as_1485_, size_t v_sz_1486_, size_t v_i_1487_, lean_object* v_b_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
uint8_t v___x_1500_; 
v___x_1500_ = lean_usize_dec_lt(v_i_1487_, v_sz_1486_);
if (v___x_1500_ == 0)
{
uint8_t v_tag_1501_; 
lean_dec_ref(v_ctx_1483_);
v_tag_1501_ = 0;
struct lean_results_1 _res = {v_b_1488_, v_tag_1501_};
return _res;
}
else
{
lean_object* v_snd_1502_; lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1524_; 
v_snd_1502_ = lean_ctor_get(v_b_1488_, 1);
v_isSharedCheck_1524_ = !lean_is_exclusive(v_b_1488_);
if (v_isSharedCheck_1524_ == 0)
{
lean_object* v_unused_1525_; 
v_unused_1525_ = lean_ctor_get(v_b_1488_, 0);
lean_dec(v_unused_1525_);
v___x_1504_ = v_b_1488_;
v_isShared_1505_ = v_isSharedCheck_1524_;
goto v_resetjp_1503_;
}
else
{
lean_inc(v_snd_1502_);
lean_dec(v_b_1488_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1524_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___x_1506_; lean_object* v_a_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; 
v___x_1506_ = lean_box(0);
v_a_1507_ = lean_array_uget_borrowed(v_as_1485_, v_i_1487_);
lean_inc(v_snd_1502_);
lean_inc_ref(v_ctx_1483_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1482_, v_ctx_1483_, v_a_1484_, v_a_1507_, v_snd_1502_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
if (lean_obj_tag(v___y_1508_) == 0)
{
lean_object* v___x_1510_; lean_object* v___x_1512_; 
lean_dec_ref(v_ctx_1483_);
v___x_1510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1510_, 0, v___y_1508_);
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 0, v___x_1510_);
v___x_1512_ = v___x_1504_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v___x_1510_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v_snd_1502_);
v___x_1512_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
uint8_t v_tag_1513_; 
v_tag_1513_ = 0;
struct lean_results_1 _res = {v___x_1512_, v_tag_1513_};
return _res;
}
}
else
{
lean_object* v_a_1515_; lean_object* v___x_1517_; 
lean_dec(v_snd_1502_);
v_a_1515_ = lean_ctor_get(v___y_1508_, 0);
lean_inc(v_a_1515_);
lean_dec_ref_known(v___y_1508_, 1);
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 1, v_a_1515_);
lean_ctor_set(v___x_1504_, 0, v___x_1506_);
v___x_1517_ = v___x_1504_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v___x_1506_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v_a_1515_);
v___x_1517_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
size_t v___x_1518_; size_t v___x_1519_; 
v___x_1518_ = ((size_t)1ULL);
v___x_1519_ = lean_usize_add(v_i_1487_, v___x_1518_);
v_i_1487_ = v___x_1519_;
v_b_1488_ = v___x_1517_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1523_; 
lean_del_object(v___x_1504_);
lean_dec(v_snd_1502_);
lean_dec_ref(v_ctx_1483_);
v_tag_1523_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1523_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17___boxed(lean_object** _args){
lean_object* v_init_1526_ = _args[0];
lean_object* v_ctx_1527_ = _args[1];
lean_object* v_a_1528_ = _args[2];
lean_object* v_as_1529_ = _args[3];
lean_object* v_sz_1530_ = _args[4];
lean_object* v_i_1531_ = _args[5];
lean_object* v_b_1532_ = _args[6];
lean_object* v___y_1533_ = _args[7];
lean_object* v___y_1534_ = _args[8];
lean_object* v___y_1535_ = _args[9];
lean_object* v___y_1536_ = _args[10];
lean_object* v___y_1537_ = _args[11];
lean_object* v___y_1538_ = _args[12];
lean_object* v___y_1539_ = _args[13];
lean_object* v___y_1540_ = _args[14];
lean_object* v___y_1541_ = _args[15];
lean_object* v___y_1542_ = _args[16];
lean_object* v___y_1543_ = _args[17];
_start:
{
uint8_t v_a_129735__boxed_1544_; size_t v_sz_boxed_1545_; size_t v_i_boxed_1546_; lean_object* v_res_1547_; 
v_a_129735__boxed_1544_ = lean_unbox(v_a_1528_);
v_sz_boxed_1545_ = lean_unbox_usize(v_sz_1530_);
lean_dec(v_sz_1530_);
v_i_boxed_1546_ = lean_unbox_usize(v_i_1531_);
lean_dec(v_i_1531_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(v_init_1526_, v_ctx_1527_, v_a_129735__boxed_1544_, v_as_1529_, v_sz_boxed_1545_, v_i_boxed_1546_, v_b_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
v_res_1547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1547_, 0, _res.v0);
}
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec_ref(v___y_1535_);
lean_dec(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec_ref(v_as_1529_);
lean_dec_ref(v_init_1526_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14___boxed(lean_object* v_init_1548_, lean_object* v_ctx_1549_, lean_object* v_a_1550_, lean_object* v_n_1551_, lean_object* v_b_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_){
_start:
{
uint8_t v_a_129763__boxed_1564_; lean_object* v_res_1565_; 
v_a_129763__boxed_1564_ = lean_unbox(v_a_1550_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1548_, v_ctx_1549_, v_a_129763__boxed_1564_, v_n_1551_, v_b_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
v_res_1565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1565_, 0, _res.v0);
}
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v_n_1551_);
lean_dec_ref(v_init_1548_);
return v_res_1565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(lean_object* v_ctx_1566_, uint8_t v_a_1567_, lean_object* v_t_1568_, lean_object* v_init_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_){
_start:
{
lean_object* v_root_1581_; lean_object* v_tail_1582_; lean_object* v___y_1583_; uint8_t v___y_1584_; 
v_root_1581_ = lean_ctor_get(v_t_1568_, 0);
v_tail_1582_ = lean_ctor_get(v_t_1568_, 1);
lean_inc_ref(v_ctx_1566_);
lean_inc_ref(v_init_1569_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1569_, v_ctx_1566_, v_a_1567_, v_root_1581_, v_init_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
v___y_1583_ = _res.v0;
v___y_1584_ = _res.v1;
}
lean_dec_ref(v_init_1569_);
if (v___y_1584_ == 0)
{
if (lean_obj_tag(v___y_1583_) == 0)
{
lean_object* v_a_1585_; uint8_t v_tag_1586_; 
lean_dec_ref(v_ctx_1566_);
v_a_1585_ = lean_ctor_get(v___y_1583_, 0);
lean_inc(v_a_1585_);
lean_dec_ref_known(v___y_1583_, 1);
v_tag_1586_ = 0;
struct lean_results_1 _res = {v_a_1585_, v_tag_1586_};
return _res;
}
else
{
lean_object* v_a_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; size_t v_sz_1590_; size_t v___x_1591_; lean_object* v___y_1592_; uint8_t v___y_1593_; 
v_a_1587_ = lean_ctor_get(v___y_1583_, 0);
lean_inc(v_a_1587_);
lean_dec_ref_known(v___y_1583_, 1);
v___x_1588_ = lean_box(0);
v___x_1589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1588_);
lean_ctor_set(v___x_1589_, 1, v_a_1587_);
v_sz_1590_ = lean_array_size(v_tail_1582_);
v___x_1591_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(v_ctx_1566_, v_a_1567_, v_tail_1582_, v_sz_1590_, v___x_1591_, v___x_1589_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
v___y_1592_ = _res.v0;
v___y_1593_ = _res.v1;
}
if (v___y_1593_ == 0)
{
lean_object* v_fst_1594_; 
v_fst_1594_ = lean_ctor_get(v___y_1592_, 0);
if (!lean_is_scalar(v_fst_1594_))
{
lean_object* v_val_1597_; uint8_t v_tag_1598_; 
lean_inc_ref(v_fst_1594_);
lean_dec(v___y_1592_);
v_val_1597_ = lean_ctor_get(v_fst_1594_, 0);
lean_inc(v_val_1597_);
lean_dec_ref_known(v_fst_1594_, 1);
v_tag_1598_ = 0;
struct lean_results_1 _res = {v_val_1597_, v_tag_1598_};
return _res;
}
else
{
lean_object* v_snd_1595_; uint8_t v_tag_1596_; 
v_snd_1595_ = lean_ctor_get(v___y_1592_, 1);
lean_inc(v_snd_1595_);
lean_dec(v___y_1592_);
v_tag_1596_ = 0;
struct lean_results_1 _res = {v_snd_1595_, v_tag_1596_};
return _res;
}
}
else
{
uint8_t v_tag_1599_; 
v_tag_1599_ = 1;
struct lean_results_1 _res = {v___y_1592_, v_tag_1599_};
return _res;
}
}
}
else
{
uint8_t v_tag_1600_; 
lean_dec_ref(v_ctx_1566_);
v_tag_1600_ = 1;
struct lean_results_1 _res = {v___y_1583_, v_tag_1600_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7___boxed(lean_object* v_ctx_1601_, lean_object* v_a_1602_, lean_object* v_t_1603_, lean_object* v_init_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
uint8_t v_a_129909__boxed_1616_; lean_object* v_res_1617_; 
v_a_129909__boxed_1616_ = lean_unbox(v_a_1602_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(v_ctx_1601_, v_a_129909__boxed_1616_, v_t_1603_, v_init_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_);
v_res_1617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1617_, 0, _res.v0);
}
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec(v___y_1608_);
lean_dec_ref(v___y_1607_);
lean_dec(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v_t_1603_);
return v_res_1617_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1(void){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1621_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0));
v___x_1622_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5));
v___x_1623_ = l_Lean_Name_append(v___x_1622_, v___x_1621_);
return v___x_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(lean_object* v_as_1624_, size_t v_i_1625_, size_t v_stop_1626_, lean_object* v_b_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
lean_object* v_a_1640_; uint8_t v___x_1645_; 
v___x_1645_ = lean_usize_dec_eq(v_i_1625_, v_stop_1626_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; lean_object* v___y_1647_; uint8_t v___y_1648_; 
v___x_1646_ = lean_array_uget_borrowed(v_as_1624_, v_i_1625_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isKnownCaseSplit___redArg(v___x_1646_, v___y_1628_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
uint8_t v___x_1649_; 
v___x_1649_ = lean_unbox(v___y_1647_);
lean_dec(v___y_1647_);
if (v___x_1649_ == 0)
{
if (lean_obj_tag(v___x_1646_) == 2)
{
lean_object* v_a_1650_; lean_object* v_b_1651_; lean_object* v_eq_1652_; lean_object* v___y_1654_; lean_object* v___y_1655_; lean_object* v___y_1656_; lean_object* v___y_1657_; lean_object* v___y_1658_; lean_object* v___y_1659_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v_toCold_1688_; lean_object* v_options_1689_; uint8_t v_hasTrace_1690_; 
v_a_1650_ = lean_ctor_get(v___x_1646_, 0);
v_b_1651_ = lean_ctor_get(v___x_1646_, 1);
v_eq_1652_ = lean_ctor_get(v___x_1646_, 3);
v_toCold_1688_ = lean_ctor_get(v___y_1636_, 0);
v_options_1689_ = lean_ctor_get(v_toCold_1688_, 2);
v_hasTrace_1690_ = lean_ctor_get_uint8(v_options_1689_, sizeof(void*)*1);
if (v_hasTrace_1690_ == 0)
{
v___y_1671_ = v___y_1628_;
v___y_1672_ = v___y_1629_;
v___y_1673_ = v___y_1630_;
v___y_1674_ = v___y_1631_;
v___y_1675_ = v___y_1632_;
v___y_1676_ = v___y_1633_;
v___y_1677_ = v___y_1634_;
v___y_1678_ = v___y_1635_;
v___y_1679_ = v___y_1636_;
v___y_1680_ = v___y_1637_;
goto v___jp_1670_;
}
else
{
lean_object* v_inheritedTraceOptions_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; uint8_t v___x_1694_; 
v_inheritedTraceOptions_1691_ = lean_ctor_get(v_toCold_1688_, 11);
v___x_1692_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0));
v___x_1693_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1);
v___x_1694_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1691_, v_options_1689_, v___x_1693_);
if (v___x_1694_ == 0)
{
v___y_1671_ = v___y_1628_;
v___y_1672_ = v___y_1629_;
v___y_1673_ = v___y_1630_;
v___y_1674_ = v___y_1631_;
v___y_1675_ = v___y_1632_;
v___y_1676_ = v___y_1633_;
v___y_1677_ = v___y_1634_;
v___y_1678_ = v___y_1635_;
v___y_1679_ = v___y_1636_;
v___y_1680_ = v___y_1637_;
goto v___jp_1670_;
}
else
{
lean_object* v___x_1695_; lean_object* v___y_1696_; uint8_t v___y_1697_; 
lean_inc_ref(v_eq_1652_);
v___x_1695_ = l_Lean_MessageData_ofExpr(v_eq_1652_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v___x_1692_, v___x_1695_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_);
v___y_1696_ = _res.v0;
v___y_1697_ = _res.v1;
}
if (v___y_1697_ == 0)
{
lean_dec(v___y_1696_);
v___y_1671_ = v___y_1628_;
v___y_1672_ = v___y_1629_;
v___y_1673_ = v___y_1630_;
v___y_1674_ = v___y_1631_;
v___y_1675_ = v___y_1632_;
v___y_1676_ = v___y_1633_;
v___y_1677_ = v___y_1634_;
v___y_1678_ = v___y_1635_;
v___y_1679_ = v___y_1636_;
v___y_1680_ = v___y_1637_;
goto v___jp_1670_;
}
else
{
uint8_t v_tag_1698_; 
lean_dec_ref(v_b_1627_);
v_tag_1698_ = 1;
struct lean_results_1 _res = {v___y_1696_, v_tag_1698_};
return _res;
}
}
}
v___jp_1653_:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = lean_box(0);
lean_inc_ref(v_eq_1652_);
v___x_1666_ = lean_grind_internalize(v_eq_1652_, v___y_1664_, v___x_1665_, v___y_1655_, v___y_1662_, v___y_1661_, v___y_1657_, v___y_1654_, v___y_1656_, v___y_1663_, v___y_1660_, v___y_1659_, v___y_1658_);
if (lean_ptr_tag(v___x_1666_) == 0)
{
lean_object* v___x_1667_; 
lean_dec_ref_known(v___x_1666_, 1);
lean_inc_ref(v___x_1646_);
v___x_1667_ = lean_array_push(v_b_1627_, v___x_1646_);
v_a_1640_ = v___x_1667_;
goto v___jp_1639_;
}
else
{
lean_object* v_a_1668_; uint8_t v_tag_1669_; 
lean_dec_ref(v_b_1627_);
v_a_1668_ = lean_ctor_get(v___x_1666_, 0);
lean_inc(v_a_1668_);
lean_dec_ref_known(v___x_1666_, 1);
v_tag_1669_ = 1;
struct lean_results_1 _res = {v_a_1668_, v_tag_1669_};
return _res;
}
}
v___jp_1670_:
{
lean_object* v___y_1681_; uint8_t v___y_1682_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_a_1650_, v___y_1671_);
v___y_1681_ = _res.v0;
v___y_1682_ = _res.v1;
}
if (v___y_1682_ == 0)
{
lean_object* v___y_1683_; uint8_t v___y_1684_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_b_1651_, v___y_1671_);
v___y_1683_ = _res.v0;
v___y_1684_ = _res.v1;
}
if (v___y_1684_ == 0)
{
uint8_t v___x_1685_; 
v___x_1685_ = lean_nat_dec_le(v___y_1681_, v___y_1683_);
if (v___x_1685_ == 0)
{
lean_dec(v___y_1683_);
v___y_1654_ = v___y_1675_;
v___y_1655_ = v___y_1671_;
v___y_1656_ = v___y_1676_;
v___y_1657_ = v___y_1674_;
v___y_1658_ = v___y_1680_;
v___y_1659_ = v___y_1679_;
v___y_1660_ = v___y_1678_;
v___y_1661_ = v___y_1673_;
v___y_1662_ = v___y_1672_;
v___y_1663_ = v___y_1677_;
v___y_1664_ = v___y_1681_;
goto v___jp_1653_;
}
else
{
lean_dec(v___y_1681_);
v___y_1654_ = v___y_1675_;
v___y_1655_ = v___y_1671_;
v___y_1656_ = v___y_1676_;
v___y_1657_ = v___y_1674_;
v___y_1658_ = v___y_1680_;
v___y_1659_ = v___y_1679_;
v___y_1660_ = v___y_1678_;
v___y_1661_ = v___y_1673_;
v___y_1662_ = v___y_1672_;
v___y_1663_ = v___y_1677_;
v___y_1664_ = v___y_1683_;
goto v___jp_1653_;
}
}
else
{
uint8_t v_tag_1686_; 
lean_dec(v___y_1681_);
lean_dec_ref(v_b_1627_);
v_tag_1686_ = 1;
struct lean_results_1 _res = {v___y_1683_, v_tag_1686_};
return _res;
}
}
else
{
uint8_t v_tag_1687_; 
lean_dec_ref(v_b_1627_);
v_tag_1687_ = 1;
struct lean_results_1 _res = {v___y_1681_, v_tag_1687_};
return _res;
}
}
}
else
{
v_a_1640_ = v_b_1627_;
goto v___jp_1639_;
}
}
else
{
v_a_1640_ = v_b_1627_;
goto v___jp_1639_;
}
}
else
{
uint8_t v_tag_1699_; 
lean_dec_ref(v_b_1627_);
v_tag_1699_ = 1;
struct lean_results_1 _res = {v___y_1647_, v_tag_1699_};
return _res;
}
}
else
{
uint8_t v_tag_1700_; 
v_tag_1700_ = 0;
struct lean_results_1 _res = {v_b_1627_, v_tag_1700_};
return _res;
}
v___jp_1639_:
{
size_t v___x_1641_; size_t v___x_1642_; 
v___x_1641_ = ((size_t)1ULL);
v___x_1642_ = lean_usize_add(v_i_1625_, v___x_1641_);
v_i_1625_ = v___x_1642_;
v_b_1627_ = v_a_1640_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___boxed(lean_object* v_as_1701_, lean_object* v_i_1702_, lean_object* v_stop_1703_, lean_object* v_b_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_){
_start:
{
size_t v_i_boxed_1716_; size_t v_stop_boxed_1717_; lean_object* v_res_1718_; 
v_i_boxed_1716_ = lean_unbox_usize(v_i_1702_);
lean_dec(v_i_1702_);
v_stop_boxed_1717_ = lean_unbox_usize(v_stop_1703_);
lean_dec(v_stop_1703_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_1701_, v_i_boxed_1716_, v_stop_boxed_1717_, v_b_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
v_res_1718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1718_, 0, _res.v0);
}
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec(v___y_1710_);
lean_dec_ref(v___y_1709_);
lean_dec(v___y_1708_);
lean_dec_ref(v___y_1707_);
lean_dec(v___y_1706_);
lean_dec(v___y_1705_);
lean_dec_ref(v_as_1701_);
return v_res_1718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(lean_object* v_as_1721_, lean_object* v_start_1722_, lean_object* v_stop_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
lean_object* v___x_1735_; uint8_t v___x_1736_; 
v___x_1735_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0));
v___x_1736_ = lean_nat_dec_lt(v_start_1722_, v_stop_1723_);
if (v___x_1736_ == 0)
{
uint8_t v_tag_1737_; 
v_tag_1737_ = 0;
struct lean_results_1 _res = {v___x_1735_, v_tag_1737_};
return _res;
}
else
{
lean_object* v___x_1738_; uint8_t v___x_1739_; 
v___x_1738_ = lean_array_get_size(v_as_1721_);
v___x_1739_ = lean_nat_dec_le(v_stop_1723_, v___x_1738_);
if (v___x_1739_ == 0)
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_nat_dec_lt(v_start_1722_, v___x_1738_);
if (v___x_1740_ == 0)
{
uint8_t v_tag_1741_; 
v_tag_1741_ = 0;
struct lean_results_1 _res = {v___x_1735_, v_tag_1741_};
return _res;
}
else
{
size_t v___x_1742_; size_t v___x_1743_; 
v___x_1742_ = lean_usize_of_nat(v_start_1722_);
v___x_1743_ = lean_usize_of_nat(v___x_1738_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_1721_, v___x_1742_, v___x_1743_, v___x_1735_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
}
}
else
{
size_t v___x_1746_; size_t v___x_1747_; 
v___x_1746_ = lean_usize_of_nat(v_start_1722_);
v___x_1747_ = lean_usize_of_nat(v_stop_1723_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_1721_, v___x_1746_, v___x_1747_, v___x_1735_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___boxed(lean_object* v_as_1750_, lean_object* v_start_1751_, lean_object* v_stop_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v_res_1764_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(v_as_1750_, v_start_1751_, v_stop_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec(v___y_1756_);
lean_dec_ref(v___y_1755_);
lean_dec(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec(v_stop_1752_);
lean_dec(v_start_1751_);
lean_dec_ref(v_as_1750_);
return v_res_1764_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__1(void){
_start:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1766_ = lean_box(0);
v___x_1767_ = lean_unsigned_to_nat(16u);
v___x_1768_ = lean_mk_array(v___x_1767_, v___x_1766_);
return v___x_1768_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__2(void){
_start:
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1769_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__1, &l_Lean_Meta_Grind_mbtc___closed__1_once, _init_l_Lean_Meta_Grind_mbtc___closed__1);
v___x_1770_ = lean_unsigned_to_nat(0u);
v___x_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
lean_ctor_set(v___x_1771_, 1, v___x_1769_);
return v___x_1771_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__3(void){
_start:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; 
v___x_1772_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__2, &l_Lean_Meta_Grind_mbtc___closed__2_once, _init_l_Lean_Meta_Grind_mbtc___closed__2);
v___x_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1772_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
return v___x_1773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mbtc(lean_object* v_ctx_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_){
_start:
{
lean_object* v___f_1786_; lean_object* v___y_1787_; uint8_t v___y_1788_; 
v___f_1786_ = ((lean_object*)(l_Lean_Meta_Grind_mbtc___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1777_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
uint8_t v_mbtc_1789_; 
v_mbtc_1789_ = lean_ctor_get_uint8(v___y_1787_, sizeof(void*)*19 + 19);
lean_dec(v___y_1787_);
if (v_mbtc_1789_ == 0)
{
uint8_t v_tag_1790_; lean_object* v___x_1791_; 
lean_dec_ref(v_ctx_1774_);
v_tag_1790_ = 0;
v___x_1791_ = lean_box(v_mbtc_1789_);
struct lean_results_1 _res = {v___x_1791_, v_tag_1790_};
return _res;
}
else
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(v_a_1777_, v_a_1778_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
if (v___y_1793_ == 0)
{
uint8_t v___x_1794_; 
v___x_1794_ = lean_unbox(v___y_1792_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v_toGoalState_1797_; lean_object* v_exprs_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; lean_object* v___y_1801_; uint8_t v___y_1802_; 
v___x_1795_ = lean_unsigned_to_nat(0u);
v___x_1796_ = lean_st_ref_get(v_a_1775_);
v_toGoalState_1797_ = lean_ctor_get(v___x_1796_, 0);
lean_inc_ref(v_toGoalState_1797_);
lean_dec(v___x_1796_);
v_exprs_1798_ = lean_ctor_get(v_toGoalState_1797_, 2);
lean_inc_ref(v_exprs_1798_);
lean_dec_ref(v_toGoalState_1797_);
v___x_1799_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__3, &l_Lean_Meta_Grind_mbtc___closed__3_once, _init_l_Lean_Meta_Grind_mbtc___closed__3);
v___x_1800_ = lean_unbox(v___y_1792_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(v_ctx_1774_, v___x_1800_, v_exprs_1798_, v___x_1799_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
lean_dec_ref(v_exprs_1798_);
if (v___y_1802_ == 0)
{
lean_object* v_snd_1803_; lean_object* v_size_1804_; lean_object* v_buckets_1805_; uint8_t v___x_1806_; lean_object* v___y_1808_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___y_1838_; lean_object* v___y_1839_; lean_object* v___y_1840_; lean_object* v___y_1841_; lean_object* v___y_1844_; 
v_snd_1803_ = lean_ctor_get(v___y_1801_, 1);
lean_inc(v_snd_1803_);
lean_dec(v___y_1801_);
v_size_1804_ = lean_ctor_get(v_snd_1803_, 0);
lean_inc(v_size_1804_);
v_buckets_1805_ = lean_ctor_get(v_snd_1803_, 1);
lean_inc_ref(v_buckets_1805_);
lean_dec(v_snd_1803_);
v___x_1806_ = lean_nat_dec_eq(v_size_1804_, v___x_1795_);
if (v___x_1806_ == 0)
{
lean_object* v___x_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
lean_dec(v___y_1792_);
v___x_1850_ = lean_mk_empty_array_with_capacity(v_size_1804_);
lean_dec(v_size_1804_);
v___x_1851_ = lean_array_get_size(v_buckets_1805_);
v___x_1852_ = lean_nat_dec_lt(v___x_1795_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_dec_ref(v_buckets_1805_);
v___y_1844_ = v___x_1850_;
goto v___jp_1843_;
}
else
{
size_t v___x_1853_; size_t v___x_1854_; lean_object* v___x_1855_; 
v___x_1853_ = ((size_t)0ULL);
v___x_1854_ = lean_usize_of_nat(v___x_1851_);
v___x_1855_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(v_buckets_1805_, v___x_1853_, v___x_1854_, v___x_1850_);
lean_dec_ref(v_buckets_1805_);
v___y_1844_ = v___x_1855_;
goto v___jp_1843_;
}
}
else
{
uint8_t v_tag_1856_; 
lean_dec_ref(v_buckets_1805_);
lean_dec(v_size_1804_);
v_tag_1856_ = 0;
struct lean_results_1 _res = {v___y_1792_, v_tag_1856_};
return _res;
}
v___jp_1807_:
{
lean_object* v___x_1809_; lean_object* v___y_1810_; uint8_t v___y_1811_; 
v___x_1809_ = lean_array_get_size(v___y_1808_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(v___y_1808_, v___x_1795_, v___x_1809_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_);
v___y_1810_ = _res.v0;
v___y_1811_ = _res.v1;
}
lean_dec_ref(v___y_1808_);
if (v___y_1811_ == 0)
{
lean_object* v___x_1812_; uint8_t v___x_1813_; 
v___x_1812_ = lean_array_get_size(v___y_1810_);
v___x_1813_ = lean_nat_dec_eq(v___x_1812_, v___x_1795_);
if (v___x_1813_ == 0)
{
lean_object* v___x_1814_; size_t v_sz_1815_; size_t v___x_1816_; lean_object* v___y_1817_; uint8_t v___y_1818_; 
v___x_1814_ = lean_box(0);
v_sz_1815_ = lean_array_size(v___y_1810_);
v___x_1816_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(v___y_1810_, v_sz_1815_, v___x_1816_, v___x_1814_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_);
v___y_1817_ = _res.v0;
v___y_1818_ = _res.v1;
}
lean_dec(v___y_1810_);
if (v___y_1818_ == 0)
{
uint8_t v_tag_1819_; lean_object* v___x_1820_; 
lean_dec(v___y_1817_);
v_tag_1819_ = 0;
v___x_1820_ = lean_box(v_mbtc_1789_);
struct lean_results_1 _res = {v___x_1820_, v_tag_1819_};
return _res;
}
else
{
uint8_t v_tag_1821_; 
v_tag_1821_ = 1;
struct lean_results_1 _res = {v___y_1817_, v_tag_1821_};
return _res;
}
}
else
{
uint8_t v_tag_1822_; lean_object* v___x_1823_; 
lean_dec(v___y_1810_);
v_tag_1822_ = 0;
v___x_1823_ = lean_box(v___x_1806_);
struct lean_results_1 _res = {v___x_1823_, v_tag_1822_};
return _res;
}
}
else
{
uint8_t v_tag_1824_; 
v_tag_1824_ = 1;
struct lean_results_1 _res = {v___y_1810_, v_tag_1824_};
return _res;
}
}
v___jp_1825_:
{
size_t v___x_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1830_ = lean_usize_of_nat(v___y_1826_);
v___x_1831_ = lean_usize_to_nat(v___x_1830_);
v___x_1832_ = lean_nat_dec_eq(v___x_1831_, v___y_1826_);
lean_dec(v___x_1831_);
if (v___x_1832_ == 0)
{
lean_object* v___x_1833_; 
v___x_1833_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1786_, v___y_1826_, v___y_1828_, v___y_1827_, v___y_1829_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1829_);
lean_dec(v___y_1826_);
v___y_1808_ = v___x_1833_;
goto v___jp_1807_;
}
else
{
size_t v_lo_1834_; size_t v_hi_1835_; lean_object* v___x_1836_; 
lean_dec(v___y_1826_);
v_lo_1834_ = lean_usize_of_nat(v___y_1827_);
lean_dec(v___y_1827_);
v_hi_1835_ = lean_usize_of_nat(v___y_1829_);
lean_dec(v___y_1829_);
v___x_1836_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v___y_1828_, v_lo_1834_, v_hi_1835_, v_lo_1834_, v_lo_1834_);
v___y_1808_ = v___x_1836_;
goto v___jp_1807_;
}
}
v___jp_1837_:
{
uint8_t v___x_1842_; 
v___x_1842_ = lean_nat_dec_le(v___y_1841_, v___y_1838_);
if (v___x_1842_ == 0)
{
lean_dec(v___y_1838_);
lean_inc(v___y_1841_);
v___y_1826_ = v___y_1839_;
v___y_1827_ = v___y_1841_;
v___y_1828_ = v___y_1840_;
v___y_1829_ = v___y_1841_;
goto v___jp_1825_;
}
else
{
v___y_1826_ = v___y_1839_;
v___y_1827_ = v___y_1841_;
v___y_1828_ = v___y_1840_;
v___y_1829_ = v___y_1838_;
goto v___jp_1825_;
}
}
v___jp_1843_:
{
lean_object* v___x_1845_; uint8_t v___x_1846_; 
v___x_1845_ = lean_array_get_size(v___y_1844_);
v___x_1846_ = lean_nat_dec_eq(v___x_1845_, v___x_1795_);
if (v___x_1846_ == 0)
{
lean_object* v___x_1847_; lean_object* v___x_1848_; uint8_t v___x_1849_; 
v___x_1847_ = lean_unsigned_to_nat(1u);
v___x_1848_ = lean_nat_sub(v___x_1845_, v___x_1847_);
v___x_1849_ = lean_nat_dec_le(v___x_1795_, v___x_1848_);
if (v___x_1849_ == 0)
{
lean_inc(v___x_1848_);
v___y_1838_ = v___x_1848_;
v___y_1839_ = v___x_1845_;
v___y_1840_ = v___y_1844_;
v___y_1841_ = v___x_1848_;
goto v___jp_1837_;
}
else
{
v___y_1838_ = v___x_1848_;
v___y_1839_ = v___x_1845_;
v___y_1840_ = v___y_1844_;
v___y_1841_ = v___x_1795_;
goto v___jp_1837_;
}
}
else
{
v___y_1808_ = v___y_1844_;
goto v___jp_1807_;
}
}
}
else
{
uint8_t v_tag_1857_; 
lean_dec(v___y_1792_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1801_, v_tag_1857_};
return _res;
}
}
else
{
uint8_t v___x_1858_; uint8_t v_tag_1859_; lean_object* v___x_1860_; 
lean_dec(v___y_1792_);
lean_dec_ref(v_ctx_1774_);
v___x_1858_ = 0;
v_tag_1859_ = 0;
v___x_1860_ = lean_box(v___x_1858_);
struct lean_results_1 _res = {v___x_1860_, v_tag_1859_};
return _res;
}
}
else
{
lean_dec_ref(v_ctx_1774_);
struct lean_results_1 _res = {v___y_1792_, v___y_1793_};
return _res;
}
}
}
else
{
uint8_t v_tag_1861_; 
lean_dec_ref(v_ctx_1774_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1787_, v_tag_1861_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc___boxed(lean_object* v_ctx_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_){
_start:
{
lean_object* v_res_1874_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mbtc(v_ctx_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec(v_a_1872_);
lean_dec_ref(v_a_1871_);
lean_dec(v_a_1870_);
lean_dec_ref(v_a_1869_);
lean_dec(v_a_1868_);
lean_dec_ref(v_a_1867_);
lean_dec(v_a_1866_);
lean_dec_ref(v_a_1865_);
lean_dec(v_a_1864_);
lean_dec(v_a_1863_);
return v_res_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(lean_object* v_cls_1875_, lean_object* v_msg_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v_cls_1875_, v_msg_1876_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___boxed(lean_object* v_cls_1890_, lean_object* v_msg_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(v_cls_1890_, v_msg_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_);
v_res_1903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1903_, 0, _res.v0);
}
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
lean_dec(v___y_1897_);
lean_dec_ref(v___y_1896_);
lean_dec(v___y_1895_);
lean_dec_ref(v___y_1894_);
lean_dec(v___y_1893_);
lean_dec(v___y_1892_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1(lean_object* v_00_u03b2_1904_, lean_object* v_m_1905_, lean_object* v_a_1906_, lean_object* v_b_1907_){
_start:
{
lean_object* v___x_1908_; 
v___x_1908_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(v_m_1905_, v_a_1906_, v_b_1907_);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(lean_object* v_00_u03b2_1909_, lean_object* v_m_1910_, lean_object* v_a_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_m_1910_, v_a_1911_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___boxed(lean_object* v_00_u03b2_1913_, lean_object* v_m_1914_, lean_object* v_a_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(v_00_u03b2_1913_, v_m_1914_, v_a_1915_);
lean_dec_ref(v_a_1915_);
lean_dec_ref(v_m_1914_);
return v_res_1916_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(lean_object* v_ctx_1917_, lean_object* v_val_1918_, lean_object* v___x_1919_, lean_object* v___x_1920_, lean_object* v_as_1921_, lean_object* v_as_x27_1922_, lean_object* v_b_1923_, lean_object* v_a_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_1917_, v_val_1918_, v___x_1919_, v___x_1920_, v_as_x27_1922_, v_b_1923_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___boxed(lean_object** _args){
lean_object* v_ctx_1938_ = _args[0];
lean_object* v_val_1939_ = _args[1];
lean_object* v___x_1940_ = _args[2];
lean_object* v___x_1941_ = _args[3];
lean_object* v_as_1942_ = _args[4];
lean_object* v_as_x27_1943_ = _args[5];
lean_object* v_b_1944_ = _args[6];
lean_object* v_a_1945_ = _args[7];
lean_object* v___y_1946_ = _args[8];
lean_object* v___y_1947_ = _args[9];
lean_object* v___y_1948_ = _args[10];
lean_object* v___y_1949_ = _args[11];
lean_object* v___y_1950_ = _args[12];
lean_object* v___y_1951_ = _args[13];
lean_object* v___y_1952_ = _args[14];
lean_object* v___y_1953_ = _args[15];
lean_object* v___y_1954_ = _args[16];
lean_object* v___y_1955_ = _args[17];
lean_object* v___y_1956_ = _args[18];
_start:
{
lean_object* v_res_1957_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(v_ctx_1938_, v_val_1939_, v___x_1940_, v___x_1941_, v_as_1942_, v_as_x27_1943_, v_b_1944_, v_a_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v_res_1957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1957_, 0, _res.v0);
}
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
lean_dec(v___y_1951_);
lean_dec_ref(v___y_1950_);
lean_dec(v___y_1949_);
lean_dec_ref(v___y_1948_);
lean_dec(v___y_1947_);
lean_dec(v___y_1946_);
lean_dec(v_as_x27_1943_);
lean_dec(v_as_1942_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5(lean_object* v_00_u03b2_1958_, lean_object* v_m_1959_, lean_object* v_a_1960_, lean_object* v_b_1961_){
_start:
{
lean_object* v___x_1962_; 
v___x_1962_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_m_1959_, v_a_1960_, v_b_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10(lean_object* v_n_1963_, lean_object* v_as_1964_, size_t v_lo_1965_, size_t v_hi_1966_, size_t v_i_1967_, size_t v_k_1968_, lean_object* v_hli_1969_, lean_object* v_hik_1970_, lean_object* v_hkh_1971_, lean_object* v_hhn_1972_){
_start:
{
lean_object* v___x_1973_; 
v___x_1973_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_as_1964_, v_lo_1965_, v_hi_1966_, v_i_1967_, v_k_1968_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___boxed(lean_object* v_n_1974_, lean_object* v_as_1975_, lean_object* v_lo_1976_, lean_object* v_hi_1977_, lean_object* v_i_1978_, lean_object* v_k_1979_, lean_object* v_hli_1980_, lean_object* v_hik_1981_, lean_object* v_hkh_1982_, lean_object* v_hhn_1983_){
_start:
{
size_t v_lo_boxed_1984_; size_t v_hi_boxed_1985_; size_t v_i_boxed_1986_; size_t v_k_boxed_1987_; lean_object* v_res_1988_; 
v_lo_boxed_1984_ = lean_unbox_usize(v_lo_1976_);
lean_dec(v_lo_1976_);
v_hi_boxed_1985_ = lean_unbox_usize(v_hi_1977_);
lean_dec(v_hi_1977_);
v_i_boxed_1986_ = lean_unbox_usize(v_i_1978_);
lean_dec(v_i_1978_);
v_k_boxed_1987_ = lean_unbox_usize(v_k_1979_);
lean_dec(v_k_1979_);
v_res_1988_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10(v_n_1974_, v_as_1975_, v_lo_boxed_1984_, v_hi_boxed_1985_, v_i_boxed_1986_, v_k_boxed_1987_, v_hli_1980_, v_hik_1981_, v_hkh_1982_, v_hhn_1983_);
lean_dec(v_n_1974_);
return v_res_1988_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(lean_object* v_00_u03b2_1989_, lean_object* v_a_1990_, lean_object* v_x_1991_){
_start:
{
uint8_t v___x_1992_; 
v___x_1992_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_1990_, v_x_1991_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1993_, lean_object* v_a_1994_, lean_object* v_x_1995_){
_start:
{
uint8_t v_res_1996_; lean_object* v_r_1997_; 
v_res_1996_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(v_00_u03b2_1993_, v_a_1994_, v_x_1995_);
lean_dec(v_x_1995_);
lean_dec_ref(v_a_1994_);
v_r_1997_ = lean_box(v_res_1996_);
return v_r_1997_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3(lean_object* v_00_u03b2_1998_, lean_object* v_data_1999_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(v_data_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(lean_object* v_00_u03b2_2001_, lean_object* v_a_2002_, lean_object* v_x_2003_){
_start:
{
lean_object* v___x_2004_; 
v___x_2004_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_2002_, v_x_2003_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2005_, lean_object* v_a_2006_, lean_object* v_x_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(v_00_u03b2_2005_, v_a_2006_, v_x_2007_);
lean_dec(v_x_2007_);
lean_dec_ref(v_a_2006_);
return v_res_2008_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(lean_object* v_00_u03b2_2009_, lean_object* v_a_2010_, lean_object* v_x_2011_){
_start:
{
uint8_t v___x_2012_; 
v___x_2012_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_2010_, v_x_2011_);
return v___x_2012_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2013_, lean_object* v_a_2014_, lean_object* v_x_2015_){
_start:
{
uint8_t v_res_2016_; lean_object* v_r_2017_; 
v_res_2016_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(v_00_u03b2_2013_, v_a_2014_, v_x_2015_);
lean_dec(v_x_2015_);
lean_dec_ref(v_a_2014_);
v_r_2017_ = lean_box(v_res_2016_);
return v_r_2017_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10(lean_object* v_00_u03b2_2018_, lean_object* v_data_2019_){
_start:
{
lean_object* v___x_2020_; 
v___x_2020_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(v_data_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11(lean_object* v_00_u03b2_2021_, lean_object* v_a_2022_, lean_object* v_b_2023_, lean_object* v_x_2024_){
_start:
{
lean_object* v___x_2025_; 
v___x_2025_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_2022_, v_b_2023_, v_x_2024_);
return v___x_2025_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2026_, lean_object* v_i_2027_, lean_object* v_source_2028_, lean_object* v_target_2029_){
_start:
{
lean_object* v___x_2030_; 
v___x_2030_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(v_i_2027_, v_source_2028_, v_target_2029_);
return v___x_2030_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12(lean_object* v_00_u03b2_2031_, lean_object* v_i_2032_, lean_object* v_source_2033_, lean_object* v_target_2034_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(v_i_2032_, v_source_2033_, v_target_2034_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16(lean_object* v_00_u03b2_2036_, lean_object* v_x_2037_, lean_object* v_x_2038_){
_start:
{
lean_object* v___x_2039_; 
v___x_2039_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(v_x_2037_, v_x_2038_);
return v___x_2039_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21(lean_object* v_00_u03b2_2040_, lean_object* v_x_2041_, lean_object* v_x_2042_){
_start:
{
lean_object* v___x_2043_; 
v___x_2043_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(v_x_2041_, v_x_2042_);
return v___x_2043_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_CastLike(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_MBTC(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_CastLike(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark = _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark);
l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark = _init_l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_MBTC(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_CastLike(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_MBTC(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_CastLike(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_MBTC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_MBTC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_MBTC(builtin);
}
#ifdef __cplusplus
}
#endif
