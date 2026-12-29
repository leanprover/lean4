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
lean_object* l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Canon_isSupport(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
lean_object* l_Lean_Meta_Grind_isCongrRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isInstanceReducibleCore(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(lean_object*);
uint8_t l_Lean_Expr_isEq(lean_object*);
lean_object* l_Lean_Meta_Grind_isKnownCaseSplit___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SplitInfo_lt___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_addSplitCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(241, 58, 101, 243, 41, 236, 253, 51)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_mbtc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_SplitInfo_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mbtc___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mbtc___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(lean_object* v_upperBound_31_, lean_object* v_i_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_b_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
lean_object* v_a_42_; uint8_t v___x_46_; 
v___x_46_ = lean_nat_dec_lt(v_a_34_, v_upperBound_31_);
if (v___x_46_ == 0)
{
lean_object* v___x_47_; 
lean_dec(v_a_34_);
v___x_47_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_47_, 0, v_b_35_);
return v___x_47_;
}
else
{
uint8_t v___x_48_; 
v___x_48_ = lean_nat_dec_eq(v_i_32_, v_a_34_);
if (v___x_48_ == 0)
{
lean_object* v_paramInfo_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v_paramInfo_49_ = lean_ctor_get(v_a_33_, 0);
v___x_50_ = lean_array_fget_borrowed(v_b_35_, v_a_34_);
lean_inc(v___x_50_);
v___x_51_ = l_Lean_Meta_Sym_Canon_isSupport(v_paramInfo_49_, v_a_34_, v___x_50_, v___y_36_, v___y_37_, v___y_38_, v___y_39_);
if (lean_ptr_tag(v___x_51_) == 0)
{
lean_object* v_a_52_; uint8_t v___x_53_; 
v_a_52_ = lean_ctor_get(v___x_51_, 0);
lean_inc(v_a_52_);
lean_dec_ref_known(v___x_51_, 1);
v___x_53_ = lean_unbox(v_a_52_);
lean_dec(v_a_52_);
if (v___x_53_ == 0)
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_otherMark;
v___x_55_ = lean_array_fset(v_b_35_, v_a_34_, v___x_54_);
v_a_42_ = v___x_55_;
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
lean_object* v_a_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_63_; 
lean_dec_ref(v_b_35_);
lean_dec(v_a_34_);
v_a_56_ = lean_ctor_get(v___x_51_, 0);
v_isSharedCheck_63_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_63_ == 0)
{
v___x_58_ = v___x_51_;
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_a_56_);
lean_dec(v___x_51_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_61_; 
if (v_isShared_59_ == 0)
{
v___x_61_ = v___x_58_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_a_56_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
return v___x_61_;
}
}
}
}
else
{
lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_64_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mainMark;
v___x_65_ = lean_array_fset(v_b_35_, v_a_34_, v___x_64_);
v_a_42_ = v___x_65_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg___boxed(lean_object* v_upperBound_66_, lean_object* v_i_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_b_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(v_upperBound_66_, v_i_67_, v_a_68_, v_a_69_, v_b_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
lean_dec_ref(v_a_68_);
lean_dec(v_i_67_);
lean_dec(v_upperBound_66_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(lean_object* v_e_79_, lean_object* v_i_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
lean_object* v_f_87_; lean_object* v_args_88_; lean_object* v___y_89_; lean_object* v___y_90_; lean_object* v___y_91_; lean_object* v___y_92_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_124_ = l_Lean_Expr_getAppFn(v_e_79_);
v___x_125_ = l_Lean_Expr_isApp(v_e_79_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; 
v___x_126_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v_f_87_ = v___x_124_;
v_args_88_ = v___x_126_;
v___y_89_ = v_a_81_;
v___y_90_ = v_a_82_;
v___y_91_ = v_a_83_;
v___y_92_ = v_a_84_;
goto v___jp_86_;
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = l_Lean_Expr_getAppNumArgs(v_e_79_);
v___x_128_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_127_, v_e_79_);
lean_dec(v___x_127_);
v_f_87_ = v___x_124_;
v_args_88_ = v___x_128_;
v___y_89_ = v_a_81_;
v___y_90_ = v_a_82_;
v___y_91_ = v_a_83_;
v___y_92_ = v_a_84_;
goto v___jp_86_;
}
v___jp_86_:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = lean_box(0);
lean_inc_ref(v_f_87_);
v___x_94_ = l_Lean_Meta_getFunInfo(v_f_87_, v___x_93_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
if (lean_ptr_tag(v___x_94_) == 0)
{
lean_object* v_a_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v_a_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_a_95_);
lean_dec_ref_known(v___x_94_, 1);
v___x_96_ = lean_array_get_size(v_args_88_);
v___x_97_ = lean_unsigned_to_nat(0u);
v___x_98_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(v___x_96_, v_i_80_, v_a_95_, v___x_97_, v_args_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
lean_dec(v_a_95_);
if (lean_ptr_tag(v___x_98_) == 0)
{
lean_object* v_a_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_107_; 
v_a_99_ = lean_ctor_get(v___x_98_, 0);
v_isSharedCheck_107_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_107_ == 0)
{
v___x_101_ = v___x_98_;
v_isShared_102_ = v_isSharedCheck_107_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_a_99_);
lean_dec(v___x_98_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_107_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v___x_103_; lean_object* v___x_105_; 
v___x_103_ = l_Lean_mkAppN(v_f_87_, v_a_99_);
lean_dec(v_a_99_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 0, v___x_103_);
v___x_105_ = v___x_101_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_103_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
}
else
{
lean_object* v_a_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_115_; 
lean_dec_ref(v_f_87_);
v_a_108_ = lean_ctor_get(v___x_98_, 0);
v_isSharedCheck_115_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_115_ == 0)
{
v___x_110_ = v___x_98_;
v_isShared_111_ = v_isSharedCheck_115_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_a_108_);
lean_dec(v___x_98_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_115_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_113_; 
if (v_isShared_111_ == 0)
{
v___x_113_ = v___x_110_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v_a_108_);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
return v___x_113_;
}
}
}
}
else
{
lean_object* v_a_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_123_; 
lean_dec_ref(v_args_88_);
lean_dec_ref(v_f_87_);
v_a_116_ = lean_ctor_get(v___x_94_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v___x_94_);
if (v_isSharedCheck_123_ == 0)
{
v___x_118_ = v___x_94_;
v_isShared_119_ = v_isSharedCheck_123_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_a_116_);
lean_dec(v___x_94_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_123_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v___x_121_; 
if (v_isShared_119_ == 0)
{
v___x_121_ = v___x_118_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v_a_116_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
return v___x_121_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___boxed(lean_object* v_e_129_, lean_object* v_i_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(v_e_129_, v_i_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec(v_i_130_);
lean_dec_ref(v_e_129_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0(lean_object* v_upperBound_137_, lean_object* v_i_138_, lean_object* v_a_139_, lean_object* v___x_140_, lean_object* v_inst_141_, lean_object* v_R_142_, lean_object* v_a_143_, lean_object* v_b_144_, lean_object* v_c_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(v_upperBound_137_, v_i_138_, v_a_139_, v_a_143_, v_b_144_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___boxed(lean_object* v_upperBound_152_, lean_object* v_i_153_, lean_object* v_a_154_, lean_object* v___x_155_, lean_object* v_inst_156_, lean_object* v_R_157_, lean_object* v_a_158_, lean_object* v_b_159_, lean_object* v_c_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0(v_upperBound_152_, v_i_153_, v_a_154_, v___x_155_, v_inst_156_, v_R_157_, v_a_158_, v_b_159_, v_c_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
lean_dec(v___x_155_);
lean_dec_ref(v_a_154_);
lean_dec(v_i_153_);
lean_dec(v_upperBound_152_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(lean_object* v_a_167_, lean_object* v_b_168_, lean_object* v_i_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
lean_object* v_arg_177_; lean_object* v_app_178_; lean_object* v_arg_179_; lean_object* v_app_180_; lean_object* v_fst_182_; lean_object* v_snd_183_; uint8_t v___x_223_; 
v_arg_177_ = lean_ctor_get(v_a_167_, 0);
lean_inc_ref(v_arg_177_);
v_app_178_ = lean_ctor_get(v_a_167_, 1);
lean_inc_ref(v_app_178_);
lean_dec_ref(v_a_167_);
v_arg_179_ = lean_ctor_get(v_b_168_, 0);
lean_inc_ref(v_arg_179_);
v_app_180_ = lean_ctor_get(v_b_168_, 1);
lean_inc_ref(v_app_180_);
lean_dec_ref(v_b_168_);
v___x_223_ = lean_expr_lt(v_arg_177_, v_arg_179_);
if (v___x_223_ == 0)
{
v_fst_182_ = v_arg_179_;
v_snd_183_ = v_arg_177_;
goto v___jp_181_;
}
else
{
v_fst_182_ = v_arg_177_;
v_snd_183_ = v_arg_179_;
goto v___jp_181_;
}
v___jp_181_:
{
lean_object* v___x_184_; 
v___x_184_ = l_Lean_Meta_mkEq(v_fst_182_, v_snd_183_, v_a_172_, v_a_173_, v_a_174_, v_a_175_);
if (lean_ptr_tag(v___x_184_) == 0)
{
lean_object* v_a_185_; lean_object* v___x_186_; 
v_a_185_ = lean_ctor_get(v___x_184_, 0);
lean_inc(v_a_185_);
lean_dec_ref_known(v___x_184_, 1);
v___x_186_ = l_Lean_Meta_Sym_canon(v_a_185_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_);
if (lean_ptr_tag(v___x_186_) == 0)
{
lean_object* v_a_187_; lean_object* v___x_188_; 
v_a_187_ = lean_ctor_get(v___x_186_, 0);
lean_inc(v_a_187_);
lean_dec_ref_known(v___x_186_, 1);
v___x_188_ = l_Lean_Meta_Sym_shareCommon(v_a_187_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_);
if (lean_ptr_tag(v___x_188_) == 0)
{
lean_object* v_a_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_198_; 
v_a_189_ = lean_ctor_get(v___x_188_, 0);
v_isSharedCheck_198_ = !lean_is_exclusive(v___x_188_);
if (v_isSharedCheck_198_ == 0)
{
v___x_191_ = v___x_188_;
v_isShared_192_ = v_isSharedCheck_198_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_a_189_);
lean_dec(v___x_188_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_198_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_196_; 
lean_inc(v_i_169_);
lean_inc_ref(v_app_180_);
lean_inc_ref(v_app_178_);
v___x_193_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_193_, 0, v_app_178_);
lean_ctor_set(v___x_193_, 1, v_app_180_);
lean_ctor_set(v___x_193_, 2, v_i_169_);
v___x_194_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_194_, 0, v_app_178_);
lean_ctor_set(v___x_194_, 1, v_app_180_);
lean_ctor_set(v___x_194_, 2, v_i_169_);
lean_ctor_set(v___x_194_, 3, v_a_189_);
lean_ctor_set(v___x_194_, 4, v___x_193_);
if (v_isShared_192_ == 0)
{
lean_ctor_set(v___x_191_, 0, v___x_194_);
v___x_196_ = v___x_191_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_194_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
}
else
{
lean_object* v_a_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_206_; 
lean_dec_ref(v_app_180_);
lean_dec_ref(v_app_178_);
lean_dec(v_i_169_);
v_a_199_ = lean_ctor_get(v___x_188_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v___x_188_);
if (v_isSharedCheck_206_ == 0)
{
v___x_201_ = v___x_188_;
v_isShared_202_ = v_isSharedCheck_206_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_a_199_);
lean_dec(v___x_188_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_206_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_204_; 
if (v_isShared_202_ == 0)
{
v___x_204_ = v___x_201_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_a_199_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
}
else
{
lean_object* v_a_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_214_; 
lean_dec_ref(v_app_180_);
lean_dec_ref(v_app_178_);
lean_dec(v_i_169_);
v_a_207_ = lean_ctor_get(v___x_186_, 0);
v_isSharedCheck_214_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_214_ == 0)
{
v___x_209_ = v___x_186_;
v_isShared_210_ = v_isSharedCheck_214_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_a_207_);
lean_dec(v___x_186_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_214_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_212_; 
if (v_isShared_210_ == 0)
{
v___x_212_ = v___x_209_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v_a_207_);
v___x_212_ = v_reuseFailAlloc_213_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
return v___x_212_;
}
}
}
}
else
{
lean_object* v_a_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_222_; 
lean_dec_ref(v_app_180_);
lean_dec_ref(v_app_178_);
lean_dec(v_i_169_);
v_a_215_ = lean_ctor_get(v___x_184_, 0);
v_isSharedCheck_222_ = !lean_is_exclusive(v___x_184_);
if (v_isSharedCheck_222_ == 0)
{
v___x_217_ = v___x_184_;
v_isShared_218_ = v_isSharedCheck_222_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_a_215_);
lean_dec(v___x_184_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_222_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v___x_220_; 
if (v_isShared_218_ == 0)
{
v___x_220_ = v___x_217_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v_a_215_);
v___x_220_ = v_reuseFailAlloc_221_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
return v___x_220_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg___boxed(lean_object* v_a_224_, lean_object* v_b_225_, lean_object* v_i_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(v_a_224_, v_b_225_, v_i_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec(v_a_228_);
lean_dec_ref(v_a_227_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate(lean_object* v_a_235_, lean_object* v_b_236_, lean_object* v_i_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v___x_249_; 
v___x_249_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(v_a_235_, v_b_236_, v_i_237_, v_a_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___boxed(lean_object* v_a_250_, lean_object* v_b_251_, lean_object* v_i_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
v_res_264_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate(v_a_250_, v_b_251_, v_i_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_);
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
lean_dec(v_a_260_);
lean_dec_ref(v_a_259_);
lean_dec(v_a_258_);
lean_dec_ref(v_a_257_);
lean_dec(v_a_256_);
lean_dec_ref(v_a_255_);
lean_dec(v_a_254_);
lean_dec(v_a_253_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(lean_object* v_declName_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___x_268_; lean_object* v_env_269_; uint8_t v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_268_ = lean_st_ref_get(v___y_266_);
v_env_269_ = lean_ctor_get(v___x_268_, 0);
lean_inc_ref(v_env_269_);
lean_dec(v___x_268_);
v___x_270_ = l_Lean_isInstanceReducibleCore(v_env_269_, v_declName_265_);
lean_dec_ref(v_env_269_);
v___x_271_ = lean_box(v___x_270_);
v___x_272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_272_, 0, v___x_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg___boxed(lean_object* v_declName_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(v_declName_273_, v___y_274_);
lean_dec(v___y_274_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0(lean_object* v_declName_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(v_declName_277_, v___y_279_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___boxed(lean_object* v_declName_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0(v_declName_282_, v___y_283_, v___y_284_);
lean_dec(v___y_284_);
lean_dec_ref(v___y_283_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(lean_object* v_f_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
if (lean_ptr_tag(v_f_287_) == 4)
{
lean_object* v_declName_291_; lean_object* v___x_292_; 
v_declName_291_ = lean_ctor_get(v_f_287_, 0);
lean_inc(v_declName_291_);
lean_dec_ref_known(v_f_287_, 2);
v___x_292_ = l_Lean_isInstanceReducible___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance_spec__0___redArg(v_declName_291_, v_a_289_);
return v___x_292_;
}
else
{
uint8_t v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
lean_dec_ref(v_f_287_);
v___x_293_ = 0;
v___x_294_ = lean_box(v___x_293_);
v___x_295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
return v___x_295_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance___boxed(lean_object* v_f_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v_f_296_, v_a_297_, v_a_298_);
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(lean_object* v_as_301_, size_t v_lo_302_, size_t v_hi_303_, size_t v_i_304_, size_t v_k_305_){
_start:
{
lean_object* v___y_307_; uint8_t v___x_319_; 
v___x_319_ = lean_usize_dec_lt(v_k_305_, v_hi_303_);
if (v___x_319_ == 0)
{
uint8_t v___x_320_; 
v___x_320_ = lean_usize_dec_eq(v_lo_302_, v_hi_303_);
if (v___x_320_ == 0)
{
lean_object* v_as_321_; uint8_t v___x_322_; 
v_as_321_ = lean_array_uswap(v_as_301_, v_i_304_, v_hi_303_);
v___x_322_ = lean_usize_dec_le(v_hi_303_, v_i_304_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; size_t v___x_324_; size_t v___x_325_; 
v___x_323_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_as_321_, v_lo_302_, v_i_304_, v_lo_302_, v_lo_302_);
v___x_324_ = ((size_t)1ULL);
v___x_325_ = lean_usize_add(v_i_304_, v___x_324_);
v_as_301_ = v___x_323_;
v_lo_302_ = v___x_325_;
v_i_304_ = v___x_325_;
v_k_305_ = v___x_325_;
goto _start;
}
else
{
return v_as_321_;
}
}
else
{
return v_as_301_;
}
}
else
{
uint8_t v___x_327_; 
v___x_327_ = lean_usize_dec_eq(v_k_305_, v_lo_302_);
if (v___x_327_ == 0)
{
v___y_307_ = v_as_301_;
goto v___jp_306_;
}
else
{
size_t v___x_328_; size_t v___x_329_; size_t v___x_330_; size_t v_mid_331_; lean_object* v___y_333_; lean_object* v___y_339_; lean_object* v___x_344_; lean_object* v___x_345_; uint8_t v___x_346_; 
v___x_328_ = lean_usize_sub(v_hi_303_, v_lo_302_);
v___x_329_ = ((size_t)1ULL);
v___x_330_ = lean_usize_shift_right(v___x_328_, v___x_329_);
v_mid_331_ = lean_usize_add(v_lo_302_, v___x_330_);
v___x_344_ = lean_array_uget_borrowed(v_as_301_, v_mid_331_);
v___x_345_ = lean_array_uget_borrowed(v_as_301_, v_lo_302_);
v___x_346_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_344_, v___x_345_);
if (v___x_346_ == 0)
{
v___y_339_ = v_as_301_;
goto v___jp_338_;
}
else
{
lean_object* v___x_347_; 
v___x_347_ = lean_array_uswap(v_as_301_, v_lo_302_, v_mid_331_);
v___y_339_ = v___x_347_;
goto v___jp_338_;
}
v___jp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_334_ = lean_array_uget_borrowed(v___y_333_, v_mid_331_);
v___x_335_ = lean_array_uget_borrowed(v___y_333_, v_hi_303_);
v___x_336_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_334_, v___x_335_);
if (v___x_336_ == 0)
{
v___y_307_ = v___y_333_;
goto v___jp_306_;
}
else
{
lean_object* v___x_337_; 
v___x_337_ = lean_array_uswap(v___y_333_, v_mid_331_, v_hi_303_);
v___y_307_ = v___x_337_;
goto v___jp_306_;
}
}
v___jp_338_:
{
lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_340_ = lean_array_uget_borrowed(v___y_339_, v_hi_303_);
v___x_341_ = lean_array_uget_borrowed(v___y_339_, v_lo_302_);
v___x_342_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_340_, v___x_341_);
if (v___x_342_ == 0)
{
v___y_333_ = v___y_339_;
goto v___jp_332_;
}
else
{
lean_object* v___x_343_; 
v___x_343_ = lean_array_uswap(v___y_339_, v_lo_302_, v_hi_303_);
v___y_333_ = v___x_343_;
goto v___jp_332_;
}
}
}
}
v___jp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_308_ = lean_array_uget_borrowed(v___y_307_, v_k_305_);
v___x_309_ = lean_array_uget_borrowed(v___y_307_, v_hi_303_);
v___x_310_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_308_, v___x_309_);
if (v___x_310_ == 0)
{
size_t v___x_311_; size_t v___x_312_; 
v___x_311_ = ((size_t)1ULL);
v___x_312_ = lean_usize_add(v_k_305_, v___x_311_);
v_as_301_ = v___y_307_;
v_k_305_ = v___x_312_;
goto _start;
}
else
{
lean_object* v___x_314_; size_t v___x_315_; size_t v___x_316_; size_t v___x_317_; 
v___x_314_ = lean_array_uswap(v___y_307_, v_i_304_, v_k_305_);
v___x_315_ = ((size_t)1ULL);
v___x_316_ = lean_usize_add(v_i_304_, v___x_315_);
v___x_317_ = lean_usize_add(v_k_305_, v___x_315_);
v_as_301_ = v___x_314_;
v_i_304_ = v___x_316_;
v_k_305_ = v___x_317_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg___boxed(lean_object* v_as_348_, lean_object* v_lo_349_, lean_object* v_hi_350_, lean_object* v_i_351_, lean_object* v_k_352_){
_start:
{
size_t v_lo_boxed_353_; size_t v_hi_boxed_354_; size_t v_i_boxed_355_; size_t v_k_boxed_356_; lean_object* v_res_357_; 
v_lo_boxed_353_ = lean_unbox_usize(v_lo_349_);
lean_dec(v_lo_349_);
v_hi_boxed_354_ = lean_unbox_usize(v_hi_350_);
lean_dec(v_hi_350_);
v_i_boxed_355_ = lean_unbox_usize(v_i_351_);
lean_dec(v_i_351_);
v_k_boxed_356_ = lean_unbox_usize(v_k_352_);
lean_dec(v_k_352_);
v_res_357_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_as_348_, v_lo_boxed_353_, v_hi_boxed_354_, v_i_boxed_355_, v_k_boxed_356_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(lean_object* v_as_358_, size_t v_sz_359_, size_t v_i_360_, lean_object* v_b_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
uint8_t v___x_373_; 
v___x_373_ = lean_usize_dec_lt(v_i_360_, v_sz_359_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; 
v___x_374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_374_, 0, v_b_361_);
return v___x_374_;
}
else
{
lean_object* v___x_375_; lean_object* v_a_376_; lean_object* v___x_377_; 
v___x_375_ = lean_box(0);
v_a_376_ = lean_array_uget_borrowed(v_as_358_, v_i_360_);
lean_inc(v_a_376_);
v___x_377_ = l_Lean_Meta_Grind_addSplitCandidate(v_a_376_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
if (lean_ptr_tag(v___x_377_) == 0)
{
size_t v___x_378_; size_t v___x_379_; 
lean_dec_ref_known(v___x_377_, 1);
v___x_378_ = ((size_t)1ULL);
v___x_379_ = lean_usize_add(v_i_360_, v___x_378_);
v_i_360_ = v___x_379_;
v_b_361_ = v___x_375_;
goto _start;
}
else
{
return v___x_377_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9___boxed(lean_object* v_as_381_, lean_object* v_sz_382_, lean_object* v_i_383_, lean_object* v_b_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
size_t v_sz_boxed_396_; size_t v_i_boxed_397_; lean_object* v_res_398_; 
v_sz_boxed_396_ = lean_unbox_usize(v_sz_382_);
lean_dec(v_sz_382_);
v_i_boxed_397_ = lean_unbox_usize(v_i_383_);
lean_dec(v_i_383_);
v_res_398_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(v_as_381_, v_sz_boxed_396_, v_i_boxed_397_, v_b_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v_as_381_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(lean_object* v_x_399_, lean_object* v_x_400_){
_start:
{
if (!lean_is_scalar(v_x_400_))
{
lean_object* v_key_401_; lean_object* v_tail_402_; lean_object* v___x_403_; 
v_key_401_ = lean_ctor_get(v_x_400_, 0);
lean_inc(v_key_401_);
v_tail_402_ = lean_ctor_get(v_x_400_, 2);
lean_inc(v_tail_402_);
lean_dec_ref_known(v_x_400_, 3);
v___x_403_ = lean_array_push(v_x_399_, v_key_401_);
v_x_399_ = v___x_403_;
v_x_400_ = v_tail_402_;
goto _start;
}
else
{
return v_x_399_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(lean_object* v_as_405_, size_t v_i_406_, size_t v_stop_407_, lean_object* v_b_408_){
_start:
{
uint8_t v___x_409_; 
v___x_409_ = lean_usize_dec_eq(v_i_406_, v_stop_407_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; lean_object* v___x_411_; size_t v___x_412_; size_t v___x_413_; 
v___x_410_ = lean_array_uget_borrowed(v_as_405_, v_i_406_);
lean_inc(v___x_410_);
v___x_411_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(v_b_408_, v___x_410_);
v___x_412_ = ((size_t)1ULL);
v___x_413_ = lean_usize_add(v_i_406_, v___x_412_);
v_i_406_ = v___x_413_;
v_b_408_ = v___x_411_;
goto _start;
}
else
{
return v_b_408_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12___boxed(lean_object* v_as_415_, lean_object* v_i_416_, lean_object* v_stop_417_, lean_object* v_b_418_){
_start:
{
size_t v_i_boxed_419_; size_t v_stop_boxed_420_; lean_object* v_res_421_; 
v_i_boxed_419_ = lean_unbox_usize(v_i_416_);
lean_dec(v_i_416_);
v_stop_boxed_420_ = lean_unbox_usize(v_stop_417_);
lean_dec(v_stop_417_);
v_res_421_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(v_as_415_, v_i_boxed_419_, v_stop_boxed_420_, v_b_418_);
lean_dec_ref(v_as_415_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(lean_object* v_a_422_, lean_object* v_x_423_){
_start:
{
if (!lean_is_scalar(v_x_423_))
{
lean_object* v_key_425_; lean_object* v_value_426_; lean_object* v_tail_427_; uint8_t v___x_428_; 
v_key_425_ = lean_ctor_get(v_x_423_, 0);
v_value_426_ = lean_ctor_get(v_x_423_, 1);
v_tail_427_ = lean_ctor_get(v_x_423_, 2);
v___x_428_ = lean_expr_eqv(v_key_425_, v_a_422_);
if (v___x_428_ == 0)
{
v_x_423_ = v_tail_427_;
goto _start;
}
else
{
lean_object* v___x_430_; 
lean_inc(v_value_426_);
v___x_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_430_, 0, v_value_426_);
return v___x_430_;
}
}
else
{
lean_object* v___x_424_; 
v___x_424_ = lean_box(0);
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg___boxed(lean_object* v_a_431_, lean_object* v_x_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_431_, v_x_432_);
lean_dec(v_x_432_);
lean_dec_ref(v_a_431_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(lean_object* v_m_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_buckets_436_; lean_object* v___x_437_; uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v_fold_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; size_t v___x_445_; size_t v___x_446_; size_t v___x_447_; size_t v___x_448_; size_t v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v_buckets_436_ = lean_ctor_get(v_m_434_, 1);
v___x_437_ = lean_array_get_size(v_buckets_436_);
v___x_438_ = l_Lean_Expr_hash(v_a_435_);
v___x_439_ = 32ULL;
v___x_440_ = lean_uint64_shift_right(v___x_438_, v___x_439_);
v_fold_441_ = lean_uint64_xor(v___x_438_, v___x_440_);
v___x_442_ = 16ULL;
v___x_443_ = lean_uint64_shift_right(v_fold_441_, v___x_442_);
v___x_444_ = lean_uint64_xor(v_fold_441_, v___x_443_);
v___x_445_ = lean_uint64_to_usize(v___x_444_);
v___x_446_ = lean_usize_of_nat(v___x_437_);
v___x_447_ = ((size_t)1ULL);
v___x_448_ = lean_usize_sub(v___x_446_, v___x_447_);
v___x_449_ = lean_usize_land(v___x_445_, v___x_448_);
v___x_450_ = lean_array_uget_borrowed(v_buckets_436_, v___x_449_);
v___x_451_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_435_, v___x_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg___boxed(lean_object* v_m_452_, lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_m_452_, v_a_453_);
lean_dec_ref(v_a_453_);
lean_dec_ref(v_m_452_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(lean_object* v_msgData_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
lean_object* v___x_461_; lean_object* v_env_462_; uint8_t v___x_463_; lean_object* v_env_464_; lean_object* v___x_465_; lean_object* v_toCold_466_; lean_object* v_mctx_467_; lean_object* v_lctx_468_; lean_object* v_options_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_461_ = lean_st_ref_get(v___y_459_);
v_env_462_ = lean_ctor_get(v___x_461_, 0);
lean_inc_ref(v_env_462_);
lean_dec(v___x_461_);
v___x_463_ = 0;
v_env_464_ = l_Lean_Environment_setRecordingDeps(v_env_462_, v___x_463_);
v___x_465_ = lean_st_ref_get(v___y_457_);
v_toCold_466_ = lean_ctor_get(v___y_458_, 0);
v_mctx_467_ = lean_ctor_get(v___x_465_, 0);
lean_inc_ref(v_mctx_467_);
lean_dec(v___x_465_);
v_lctx_468_ = lean_ctor_get(v___y_456_, 2);
v_options_469_ = lean_ctor_get(v_toCold_466_, 2);
lean_inc_ref(v_options_469_);
lean_inc_ref(v_lctx_468_);
v___x_470_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_470_, 0, v_env_464_);
lean_ctor_set(v___x_470_, 1, v_mctx_467_);
lean_ctor_set(v___x_470_, 2, v_lctx_468_);
lean_ctor_set(v___x_470_, 3, v_options_469_);
v___x_471_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
lean_ctor_set(v___x_471_, 1, v_msgData_455_);
v___x_472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0___boxed(lean_object* v_msgData_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(v_msgData_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(lean_object* v_cls_483_, lean_object* v_msg_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
lean_object* v_ref_490_; lean_object* v___x_491_; lean_object* v_a_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_537_; 
v_ref_490_ = lean_ctor_get(v___y_487_, 2);
v___x_491_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(v_msg_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
v_a_492_ = lean_ctor_get(v___x_491_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_491_);
if (v_isSharedCheck_537_ == 0)
{
v___x_494_ = v___x_491_;
v_isShared_495_ = v_isSharedCheck_537_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_a_492_);
lean_dec(v___x_491_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_537_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v___x_496_; lean_object* v_traceState_497_; lean_object* v_env_498_; lean_object* v_nextMacroScope_499_; lean_object* v_ngen_500_; lean_object* v_auxDeclNGen_501_; lean_object* v_cache_502_; lean_object* v_recordedDeps_503_; lean_object* v_messages_504_; lean_object* v_infoState_505_; lean_object* v_snapshotTasks_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_536_; 
v___x_496_ = lean_st_ref_take(v___y_488_);
v_traceState_497_ = lean_ctor_get(v___x_496_, 4);
v_env_498_ = lean_ctor_get(v___x_496_, 0);
v_nextMacroScope_499_ = lean_ctor_get(v___x_496_, 1);
v_ngen_500_ = lean_ctor_get(v___x_496_, 2);
v_auxDeclNGen_501_ = lean_ctor_get(v___x_496_, 3);
v_cache_502_ = lean_ctor_get(v___x_496_, 5);
v_recordedDeps_503_ = lean_ctor_get(v___x_496_, 6);
v_messages_504_ = lean_ctor_get(v___x_496_, 7);
v_infoState_505_ = lean_ctor_get(v___x_496_, 8);
v_snapshotTasks_506_ = lean_ctor_get(v___x_496_, 9);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_496_);
if (v_isSharedCheck_536_ == 0)
{
v___x_508_ = v___x_496_;
v_isShared_509_ = v_isSharedCheck_536_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_snapshotTasks_506_);
lean_inc(v_infoState_505_);
lean_inc(v_messages_504_);
lean_inc(v_recordedDeps_503_);
lean_inc(v_cache_502_);
lean_inc(v_traceState_497_);
lean_inc(v_auxDeclNGen_501_);
lean_inc(v_ngen_500_);
lean_inc(v_nextMacroScope_499_);
lean_inc(v_env_498_);
lean_dec(v___x_496_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_536_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
uint64_t v_tid_510_; lean_object* v_traces_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_535_; 
v_tid_510_ = lean_ctor_get_uint64(v_traceState_497_, sizeof(void*)*1);
v_traces_511_ = lean_ctor_get(v_traceState_497_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v_traceState_497_);
if (v_isSharedCheck_535_ == 0)
{
v___x_513_ = v_traceState_497_;
v_isShared_514_ = v_isSharedCheck_535_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_traces_511_);
lean_dec(v_traceState_497_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_535_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_515_; lean_object* v___x_516_; double v___x_517_; uint8_t v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_515_ = lean_box(0);
v___x_516_ = lean_box(0);
v___x_517_ = lean_float_of_bits(0ULL);
v___x_518_ = 0;
v___x_519_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0));
v___x_520_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_520_, 0, v_cls_483_);
lean_ctor_set(v___x_520_, 1, v___x_516_);
lean_ctor_set(v___x_520_, 2, v___x_519_);
lean_ctor_set_float(v___x_520_, sizeof(void*)*3, v___x_517_);
lean_ctor_set_float(v___x_520_, sizeof(void*)*3 + 8, v___x_517_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*3 + 16, v___x_518_);
v___x_521_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1));
v___x_522_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_522_, 0, v___x_520_);
lean_ctor_set(v___x_522_, 1, v_a_492_);
lean_ctor_set(v___x_522_, 2, v___x_521_);
lean_inc(v_ref_490_);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v_ref_490_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
v___x_524_ = l_Lean_PersistentArray_push___redArg(v_traces_511_, v___x_523_);
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 0, v___x_524_);
v___x_526_ = v___x_513_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_524_);
lean_ctor_set_uint64(v_reuseFailAlloc_534_, sizeof(void*)*1, v_tid_510_);
v___x_526_ = v_reuseFailAlloc_534_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
lean_object* v___x_528_; 
if (v_isShared_509_ == 0)
{
lean_ctor_set(v___x_508_, 4, v___x_526_);
v___x_528_ = v___x_508_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_env_498_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v_nextMacroScope_499_);
lean_ctor_set(v_reuseFailAlloc_533_, 2, v_ngen_500_);
lean_ctor_set(v_reuseFailAlloc_533_, 3, v_auxDeclNGen_501_);
lean_ctor_set(v_reuseFailAlloc_533_, 4, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_533_, 5, v_cache_502_);
lean_ctor_set(v_reuseFailAlloc_533_, 6, v_recordedDeps_503_);
lean_ctor_set(v_reuseFailAlloc_533_, 7, v_messages_504_);
lean_ctor_set(v_reuseFailAlloc_533_, 8, v_infoState_505_);
lean_ctor_set(v_reuseFailAlloc_533_, 9, v_snapshotTasks_506_);
v___x_528_ = v_reuseFailAlloc_533_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
lean_object* v___x_529_; lean_object* v___x_531_; 
v___x_529_ = lean_st_ref_put(v___y_488_, v___x_528_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 0, v___x_515_);
v___x_531_ = v___x_494_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___x_515_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___boxed(lean_object* v_cls_538_, lean_object* v_msg_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v_cls_538_, v_msg_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_);
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
return v_res_545_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(lean_object* v_a_546_, lean_object* v_x_547_){
_start:
{
if (!lean_is_scalar(v_x_547_))
{
lean_object* v_key_549_; lean_object* v_tail_550_; uint8_t v___x_551_; 
v_key_549_ = lean_ctor_get(v_x_547_, 0);
v_tail_550_ = lean_ctor_get(v_x_547_, 2);
v___x_551_ = l_Lean_Meta_Grind_SplitInfo_beq(v_key_549_, v_a_546_);
if (v___x_551_ == 0)
{
v_x_547_ = v_tail_550_;
goto _start;
}
else
{
return v___x_551_;
}
}
else
{
uint8_t v___x_548_; 
v___x_548_ = 0;
return v___x_548_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg___boxed(lean_object* v_a_553_, lean_object* v_x_554_){
_start:
{
uint8_t v_res_555_; lean_object* v_r_556_; 
v_res_555_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_553_, v_x_554_);
lean_dec(v_x_554_);
lean_dec_ref(v_a_553_);
v_r_556_ = lean_box(v_res_555_);
return v_r_556_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(lean_object* v_x_557_, lean_object* v_x_558_){
_start:
{
if (!lean_is_scalar(v_x_558_))
{
lean_object* v_key_559_; lean_object* v_value_560_; lean_object* v_tail_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_584_; 
v_key_559_ = lean_ctor_get(v_x_558_, 0);
v_value_560_ = lean_ctor_get(v_x_558_, 1);
v_tail_561_ = lean_ctor_get(v_x_558_, 2);
v_isSharedCheck_584_ = !lean_is_exclusive(v_x_558_);
if (v_isSharedCheck_584_ == 0)
{
v___x_563_ = v_x_558_;
v_isShared_564_ = v_isSharedCheck_584_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_tail_561_);
lean_inc(v_value_560_);
lean_inc(v_key_559_);
lean_dec(v_x_558_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_584_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_565_; uint64_t v___x_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v_fold_569_; uint64_t v___x_570_; uint64_t v___x_571_; uint64_t v___x_572_; size_t v___x_573_; size_t v___x_574_; size_t v___x_575_; size_t v___x_576_; size_t v___x_577_; lean_object* v___x_578_; lean_object* v___x_580_; 
v___x_565_ = lean_array_get_size(v_x_557_);
v___x_566_ = l_Lean_Meta_Grind_SplitInfo_hash(v_key_559_);
v___x_567_ = 32ULL;
v___x_568_ = lean_uint64_shift_right(v___x_566_, v___x_567_);
v_fold_569_ = lean_uint64_xor(v___x_566_, v___x_568_);
v___x_570_ = 16ULL;
v___x_571_ = lean_uint64_shift_right(v_fold_569_, v___x_570_);
v___x_572_ = lean_uint64_xor(v_fold_569_, v___x_571_);
v___x_573_ = lean_uint64_to_usize(v___x_572_);
v___x_574_ = lean_usize_of_nat(v___x_565_);
v___x_575_ = ((size_t)1ULL);
v___x_576_ = lean_usize_sub(v___x_574_, v___x_575_);
v___x_577_ = lean_usize_land(v___x_573_, v___x_576_);
v___x_578_ = lean_array_uget_borrowed(v_x_557_, v___x_577_);
lean_inc(v___x_578_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 2, v___x_578_);
v___x_580_ = v___x_563_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_key_559_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_value_560_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v___x_578_);
v___x_580_ = v_reuseFailAlloc_583_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
lean_object* v___x_581_; 
v___x_581_ = lean_array_uset(v_x_557_, v___x_577_, v___x_580_);
v_x_557_ = v___x_581_;
v_x_558_ = v_tail_561_;
goto _start;
}
}
}
else
{
return v_x_557_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(lean_object* v_i_585_, lean_object* v_source_586_, lean_object* v_target_587_){
_start:
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = lean_array_get_size(v_source_586_);
v___x_589_ = lean_nat_dec_lt(v_i_585_, v___x_588_);
if (v___x_589_ == 0)
{
lean_dec_ref(v_source_586_);
lean_dec(v_i_585_);
return v_target_587_;
}
else
{
lean_object* v_xs_590_; lean_object* v_es_591_; lean_object* v___x_592_; lean_object* v_source_593_; lean_object* v_target_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v_xs_590_ = lean_ensure_exclusive_array(v_source_586_);
v_es_591_ = lean_array_fget_borrowed(v_xs_590_, v_i_585_);
v___x_592_ = lean_box(0);
v_source_593_ = lean_array_fset_exclusive_no_dec(v_xs_590_, v_i_585_, v___x_592_);
v_target_594_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(v_target_587_, v_es_591_);
v___x_595_ = lean_unsigned_to_nat(1u);
v___x_596_ = lean_nat_add(v_i_585_, v___x_595_);
lean_dec(v_i_585_);
v_i_585_ = v___x_596_;
v_source_586_ = v_source_593_;
v_target_587_ = v_target_594_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(lean_object* v_data_598_){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v_nbuckets_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_599_ = lean_array_get_size(v_data_598_);
v___x_600_ = lean_unsigned_to_nat(2u);
v_nbuckets_601_ = lean_nat_mul(v___x_599_, v___x_600_);
v___x_602_ = lean_unsigned_to_nat(0u);
v___x_603_ = lean_box(0);
v___x_604_ = lean_mk_array(v_nbuckets_601_, v___x_603_);
v___x_605_ = lean_array_propagate_mark(v_data_598_, v___x_604_);
v___x_606_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(v___x_602_, v_data_598_, v___x_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(lean_object* v_m_607_, lean_object* v_a_608_, lean_object* v_b_609_){
_start:
{
lean_object* v_size_610_; lean_object* v_buckets_611_; lean_object* v___x_612_; uint64_t v___x_613_; uint64_t v___x_614_; uint64_t v___x_615_; uint64_t v_fold_616_; uint64_t v___x_617_; uint64_t v___x_618_; uint64_t v___x_619_; size_t v___x_620_; size_t v___x_621_; size_t v___x_622_; size_t v___x_623_; size_t v___x_624_; lean_object* v_bkt_625_; uint8_t v___x_626_; 
v_size_610_ = lean_ctor_get(v_m_607_, 0);
v_buckets_611_ = lean_ctor_get(v_m_607_, 1);
v___x_612_ = lean_array_get_size(v_buckets_611_);
v___x_613_ = l_Lean_Meta_Grind_SplitInfo_hash(v_a_608_);
v___x_614_ = 32ULL;
v___x_615_ = lean_uint64_shift_right(v___x_613_, v___x_614_);
v_fold_616_ = lean_uint64_xor(v___x_613_, v___x_615_);
v___x_617_ = 16ULL;
v___x_618_ = lean_uint64_shift_right(v_fold_616_, v___x_617_);
v___x_619_ = lean_uint64_xor(v_fold_616_, v___x_618_);
v___x_620_ = lean_uint64_to_usize(v___x_619_);
v___x_621_ = lean_usize_of_nat(v___x_612_);
v___x_622_ = ((size_t)1ULL);
v___x_623_ = lean_usize_sub(v___x_621_, v___x_622_);
v___x_624_ = lean_usize_land(v___x_620_, v___x_623_);
v_bkt_625_ = lean_array_uget_borrowed(v_buckets_611_, v___x_624_);
v___x_626_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_608_, v_bkt_625_);
if (v___x_626_ == 0)
{
lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_647_; 
lean_inc_ref(v_buckets_611_);
lean_inc(v_size_610_);
v_isSharedCheck_647_ = !lean_is_exclusive(v_m_607_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; lean_object* v_unused_649_; 
v_unused_648_ = lean_ctor_get(v_m_607_, 1);
lean_dec(v_unused_648_);
v_unused_649_ = lean_ctor_get(v_m_607_, 0);
lean_dec(v_unused_649_);
v___x_628_ = v_m_607_;
v_isShared_629_ = v_isSharedCheck_647_;
goto v_resetjp_627_;
}
else
{
lean_dec(v_m_607_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_647_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_630_; lean_object* v_size_x27_631_; lean_object* v___x_632_; lean_object* v_buckets_x27_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; uint8_t v___x_639_; 
v___x_630_ = lean_unsigned_to_nat(1u);
v_size_x27_631_ = lean_nat_add(v_size_610_, v___x_630_);
lean_dec(v_size_610_);
lean_inc(v_bkt_625_);
v___x_632_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_632_, 0, v_a_608_);
lean_ctor_set(v___x_632_, 1, v_b_609_);
lean_ctor_set(v___x_632_, 2, v_bkt_625_);
v_buckets_x27_633_ = lean_array_uset(v_buckets_611_, v___x_624_, v___x_632_);
v___x_634_ = lean_unsigned_to_nat(4u);
v___x_635_ = lean_nat_mul(v_size_x27_631_, v___x_634_);
v___x_636_ = lean_unsigned_to_nat(3u);
v___x_637_ = lean_nat_div(v___x_635_, v___x_636_);
lean_dec(v___x_635_);
v___x_638_ = lean_array_get_size(v_buckets_x27_633_);
v___x_639_ = lean_nat_dec_le(v___x_637_, v___x_638_);
lean_dec(v___x_637_);
if (v___x_639_ == 0)
{
lean_object* v_val_640_; lean_object* v___x_642_; 
v_val_640_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(v_buckets_x27_633_);
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 1, v_val_640_);
lean_ctor_set(v___x_628_, 0, v_size_x27_631_);
v___x_642_ = v___x_628_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_size_x27_631_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v_val_640_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
else
{
lean_object* v___x_645_; 
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 1, v_buckets_x27_633_);
lean_ctor_set(v___x_628_, 0, v_size_x27_631_);
v___x_645_ = v___x_628_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_size_x27_631_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_buckets_x27_633_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
}
}
else
{
lean_dec(v_b_609_);
lean_dec_ref(v_a_608_);
return v_m_607_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(lean_object* v_ctx_650_, lean_object* v_val_651_, lean_object* v___x_652_, lean_object* v___x_653_, lean_object* v_as_x27_654_, lean_object* v_b_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
if (!lean_is_scalar(v_as_x27_654_))
{
lean_object* v_head_668_; lean_object* v_tail_669_; lean_object* v_eqAssignment_670_; lean_object* v_arg_671_; lean_object* v___x_672_; 
v_head_668_ = lean_ctor_get(v_as_x27_654_, 0);
v_tail_669_ = lean_ctor_get(v_as_x27_654_, 1);
v_eqAssignment_670_ = lean_ctor_get(v_ctx_650_, 2);
v_arg_671_ = lean_ctor_get(v_head_668_, 0);
lean_inc_ref(v_eqAssignment_670_);
lean_inc(v___y_665_);
lean_inc_ref(v___y_664_);
lean_inc(v___y_663_);
lean_inc_ref(v___y_662_);
lean_inc(v___y_661_);
lean_inc_ref(v___y_660_);
lean_inc(v___y_659_);
lean_inc_ref(v___y_658_);
lean_inc(v___y_657_);
lean_inc(v___y_656_);
lean_inc_ref(v_arg_671_);
lean_inc_ref(v_val_651_);
v___x_672_ = lean_apply_13(v_eqAssignment_670_, v_val_651_, v_arg_671_, v___y_656_, v___y_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, lean_box(0));
if (lean_ptr_tag(v___x_672_) == 0)
{
lean_object* v_a_673_; uint8_t v___x_674_; 
v_a_673_ = lean_ctor_get(v___x_672_, 0);
lean_inc(v_a_673_);
lean_dec_ref_known(v___x_672_, 1);
v___x_674_ = lean_unbox(v_a_673_);
lean_dec(v_a_673_);
if (v___x_674_ == 0)
{
v_as_x27_654_ = v_tail_669_;
goto _start;
}
else
{
lean_object* v___x_676_; 
lean_inc_ref(v_arg_671_);
lean_inc_ref(v_val_651_);
v___x_676_ = l_Lean_Meta_Grind_hasSameType(v_val_651_, v_arg_671_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
if (lean_ptr_tag(v___x_676_) == 0)
{
lean_object* v_a_677_; uint8_t v___x_678_; 
v_a_677_ = lean_ctor_get(v___x_676_, 0);
lean_inc(v_a_677_);
lean_dec_ref_known(v___x_676_, 1);
v___x_678_ = lean_unbox(v_a_677_);
lean_dec(v_a_677_);
if (v___x_678_ == 0)
{
v_as_x27_654_ = v_tail_669_;
goto _start;
}
else
{
lean_object* v___x_680_; 
lean_inc(v___x_653_);
lean_inc(v_head_668_);
lean_inc_ref(v___x_652_);
v___x_680_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(v___x_652_, v_head_668_, v___x_653_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
if (lean_ptr_tag(v___x_680_) == 0)
{
lean_object* v_a_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_a_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_a_681_);
lean_dec_ref_known(v___x_680_, 1);
v___x_682_ = lean_box(0);
v___x_683_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(v_b_655_, v_a_681_, v___x_682_);
v_as_x27_654_ = v_tail_669_;
v_b_655_ = v___x_683_;
goto _start;
}
else
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_692_; 
lean_dec_ref(v_b_655_);
lean_dec(v___x_653_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v_val_651_);
lean_dec_ref(v_ctx_650_);
v_a_685_ = lean_ctor_get(v___x_680_, 0);
v_isSharedCheck_692_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_692_ == 0)
{
v___x_687_ = v___x_680_;
v_isShared_688_ = v_isSharedCheck_692_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_680_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_692_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_690_; 
if (v_isShared_688_ == 0)
{
v___x_690_ = v___x_687_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_a_685_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
}
else
{
lean_object* v_a_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_700_; 
lean_dec_ref(v_b_655_);
lean_dec(v___x_653_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v_val_651_);
lean_dec_ref(v_ctx_650_);
v_a_693_ = lean_ctor_get(v___x_676_, 0);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_676_);
if (v_isSharedCheck_700_ == 0)
{
v___x_695_ = v___x_676_;
v_isShared_696_ = v_isSharedCheck_700_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_a_693_);
lean_dec(v___x_676_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_700_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
lean_object* v___x_698_; 
if (v_isShared_696_ == 0)
{
v___x_698_ = v___x_695_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_a_693_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
}
else
{
lean_object* v_a_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_708_; 
lean_dec_ref(v_b_655_);
lean_dec(v___x_653_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v_val_651_);
lean_dec_ref(v_ctx_650_);
v_a_701_ = lean_ctor_get(v___x_672_, 0);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_708_ == 0)
{
v___x_703_ = v___x_672_;
v_isShared_704_ = v_isSharedCheck_708_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_a_701_);
lean_dec(v___x_672_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_708_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v___x_706_; 
if (v_isShared_704_ == 0)
{
v___x_706_ = v___x_703_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_a_701_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
}
}
else
{
lean_object* v___x_667_; 
lean_dec(v___x_653_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v_val_651_);
lean_dec_ref(v_ctx_650_);
v___x_667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_667_, 0, v_b_655_);
return v___x_667_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg___boxed(lean_object** _args){
lean_object* v_ctx_709_ = _args[0];
lean_object* v_val_710_ = _args[1];
lean_object* v___x_711_ = _args[2];
lean_object* v___x_712_ = _args[3];
lean_object* v_as_x27_713_ = _args[4];
lean_object* v_b_714_ = _args[5];
lean_object* v___y_715_ = _args[6];
lean_object* v___y_716_ = _args[7];
lean_object* v___y_717_ = _args[8];
lean_object* v___y_718_ = _args[9];
lean_object* v___y_719_ = _args[10];
lean_object* v___y_720_ = _args[11];
lean_object* v___y_721_ = _args[12];
lean_object* v___y_722_ = _args[13];
lean_object* v___y_723_ = _args[14];
lean_object* v___y_724_ = _args[15];
lean_object* v___y_725_ = _args[16];
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_709_, v_val_710_, v___x_711_, v___x_712_, v_as_x27_713_, v_b_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec(v___y_715_);
lean_dec(v_as_x27_713_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(lean_object* v_a_727_, lean_object* v_b_728_, lean_object* v_x_729_){
_start:
{
if (!lean_is_scalar(v_x_729_))
{
lean_object* v_key_730_; lean_object* v_value_731_; lean_object* v_tail_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_744_; 
v_key_730_ = lean_ctor_get(v_x_729_, 0);
v_value_731_ = lean_ctor_get(v_x_729_, 1);
v_tail_732_ = lean_ctor_get(v_x_729_, 2);
v_isSharedCheck_744_ = !lean_is_exclusive(v_x_729_);
if (v_isSharedCheck_744_ == 0)
{
v___x_734_ = v_x_729_;
v_isShared_735_ = v_isSharedCheck_744_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_tail_732_);
lean_inc(v_value_731_);
lean_inc(v_key_730_);
lean_dec(v_x_729_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_744_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
uint8_t v___x_736_; 
v___x_736_ = lean_expr_eqv(v_key_730_, v_a_727_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; lean_object* v___x_739_; 
v___x_737_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_727_, v_b_728_, v_tail_732_);
if (v_isShared_735_ == 0)
{
lean_ctor_set(v___x_734_, 2, v___x_737_);
v___x_739_ = v___x_734_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v_key_730_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_value_731_);
lean_ctor_set(v_reuseFailAlloc_740_, 2, v___x_737_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
return v___x_739_;
}
}
else
{
lean_object* v___x_742_; 
lean_dec(v_value_731_);
lean_dec(v_key_730_);
if (v_isShared_735_ == 0)
{
lean_ctor_set(v___x_734_, 1, v_b_728_);
lean_ctor_set(v___x_734_, 0, v_a_727_);
v___x_742_ = v___x_734_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_a_727_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_b_728_);
lean_ctor_set(v_reuseFailAlloc_743_, 2, v_tail_732_);
v___x_742_ = v_reuseFailAlloc_743_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
return v___x_742_;
}
}
}
}
else
{
lean_dec(v_b_728_);
lean_dec_ref(v_a_727_);
return v_x_729_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(lean_object* v_a_745_, lean_object* v_x_746_){
_start:
{
if (!lean_is_scalar(v_x_746_))
{
lean_object* v_key_748_; lean_object* v_tail_749_; uint8_t v___x_750_; 
v_key_748_ = lean_ctor_get(v_x_746_, 0);
v_tail_749_ = lean_ctor_get(v_x_746_, 2);
v___x_750_ = lean_expr_eqv(v_key_748_, v_a_745_);
if (v___x_750_ == 0)
{
v_x_746_ = v_tail_749_;
goto _start;
}
else
{
return v___x_750_;
}
}
else
{
uint8_t v___x_747_; 
v___x_747_ = 0;
return v___x_747_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg___boxed(lean_object* v_a_752_, lean_object* v_x_753_){
_start:
{
uint8_t v_res_754_; lean_object* v_r_755_; 
v_res_754_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_752_, v_x_753_);
lean_dec(v_x_753_);
lean_dec_ref(v_a_752_);
v_r_755_ = lean_box(v_res_754_);
return v_r_755_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(lean_object* v_x_756_, lean_object* v_x_757_){
_start:
{
if (!lean_is_scalar(v_x_757_))
{
lean_object* v_key_758_; lean_object* v_value_759_; lean_object* v_tail_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_783_; 
v_key_758_ = lean_ctor_get(v_x_757_, 0);
v_value_759_ = lean_ctor_get(v_x_757_, 1);
v_tail_760_ = lean_ctor_get(v_x_757_, 2);
v_isSharedCheck_783_ = !lean_is_exclusive(v_x_757_);
if (v_isSharedCheck_783_ == 0)
{
v___x_762_ = v_x_757_;
v_isShared_763_ = v_isSharedCheck_783_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_tail_760_);
lean_inc(v_value_759_);
lean_inc(v_key_758_);
lean_dec(v_x_757_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_783_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_764_; uint64_t v___x_765_; uint64_t v___x_766_; uint64_t v___x_767_; uint64_t v_fold_768_; uint64_t v___x_769_; uint64_t v___x_770_; uint64_t v___x_771_; size_t v___x_772_; size_t v___x_773_; size_t v___x_774_; size_t v___x_775_; size_t v___x_776_; lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_764_ = lean_array_get_size(v_x_756_);
v___x_765_ = l_Lean_Expr_hash(v_key_758_);
v___x_766_ = 32ULL;
v___x_767_ = lean_uint64_shift_right(v___x_765_, v___x_766_);
v_fold_768_ = lean_uint64_xor(v___x_765_, v___x_767_);
v___x_769_ = 16ULL;
v___x_770_ = lean_uint64_shift_right(v_fold_768_, v___x_769_);
v___x_771_ = lean_uint64_xor(v_fold_768_, v___x_770_);
v___x_772_ = lean_uint64_to_usize(v___x_771_);
v___x_773_ = lean_usize_of_nat(v___x_764_);
v___x_774_ = ((size_t)1ULL);
v___x_775_ = lean_usize_sub(v___x_773_, v___x_774_);
v___x_776_ = lean_usize_land(v___x_772_, v___x_775_);
v___x_777_ = lean_array_uget_borrowed(v_x_756_, v___x_776_);
lean_inc(v___x_777_);
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 2, v___x_777_);
v___x_779_ = v___x_762_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v_key_758_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v_value_759_);
lean_ctor_set(v_reuseFailAlloc_782_, 2, v___x_777_);
v___x_779_ = v_reuseFailAlloc_782_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
lean_object* v___x_780_; 
v___x_780_ = lean_array_uset(v_x_756_, v___x_776_, v___x_779_);
v_x_756_ = v___x_780_;
v_x_757_ = v_tail_760_;
goto _start;
}
}
}
else
{
return v_x_756_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(lean_object* v_i_784_, lean_object* v_source_785_, lean_object* v_target_786_){
_start:
{
lean_object* v___x_787_; uint8_t v___x_788_; 
v___x_787_ = lean_array_get_size(v_source_785_);
v___x_788_ = lean_nat_dec_lt(v_i_784_, v___x_787_);
if (v___x_788_ == 0)
{
lean_dec_ref(v_source_785_);
lean_dec(v_i_784_);
return v_target_786_;
}
else
{
lean_object* v_xs_789_; lean_object* v_es_790_; lean_object* v___x_791_; lean_object* v_source_792_; lean_object* v_target_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v_xs_789_ = lean_ensure_exclusive_array(v_source_785_);
v_es_790_ = lean_array_fget_borrowed(v_xs_789_, v_i_784_);
v___x_791_ = lean_box(0);
v_source_792_ = lean_array_fset_exclusive_no_dec(v_xs_789_, v_i_784_, v___x_791_);
v_target_793_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(v_target_786_, v_es_790_);
v___x_794_ = lean_unsigned_to_nat(1u);
v___x_795_ = lean_nat_add(v_i_784_, v___x_794_);
lean_dec(v_i_784_);
v_i_784_ = v___x_795_;
v_source_785_ = v_source_792_;
v_target_786_ = v_target_793_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(lean_object* v_data_797_){
_start:
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v_nbuckets_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_798_ = lean_array_get_size(v_data_797_);
v___x_799_ = lean_unsigned_to_nat(2u);
v_nbuckets_800_ = lean_nat_mul(v___x_798_, v___x_799_);
v___x_801_ = lean_unsigned_to_nat(0u);
v___x_802_ = lean_box(0);
v___x_803_ = lean_mk_array(v_nbuckets_800_, v___x_802_);
v___x_804_ = lean_array_propagate_mark(v_data_797_, v___x_803_);
v___x_805_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(v___x_801_, v_data_797_, v___x_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(lean_object* v_m_806_, lean_object* v_a_807_, lean_object* v_b_808_){
_start:
{
lean_object* v_size_809_; lean_object* v_buckets_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_853_; 
v_size_809_ = lean_ctor_get(v_m_806_, 0);
v_buckets_810_ = lean_ctor_get(v_m_806_, 1);
v_isSharedCheck_853_ = !lean_is_exclusive(v_m_806_);
if (v_isSharedCheck_853_ == 0)
{
v___x_812_ = v_m_806_;
v_isShared_813_ = v_isSharedCheck_853_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_buckets_810_);
lean_inc(v_size_809_);
lean_dec(v_m_806_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_853_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_814_; uint64_t v___x_815_; uint64_t v___x_816_; uint64_t v___x_817_; uint64_t v_fold_818_; uint64_t v___x_819_; uint64_t v___x_820_; uint64_t v___x_821_; size_t v___x_822_; size_t v___x_823_; size_t v___x_824_; size_t v___x_825_; size_t v___x_826_; lean_object* v_bkt_827_; uint8_t v___x_828_; 
v___x_814_ = lean_array_get_size(v_buckets_810_);
v___x_815_ = l_Lean_Expr_hash(v_a_807_);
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
v_bkt_827_ = lean_array_uget_borrowed(v_buckets_810_, v___x_826_);
v___x_828_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_807_, v_bkt_827_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; lean_object* v_size_x27_830_; lean_object* v___x_831_; lean_object* v_buckets_x27_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; uint8_t v___x_838_; 
v___x_829_ = lean_unsigned_to_nat(1u);
v_size_x27_830_ = lean_nat_add(v_size_809_, v___x_829_);
lean_dec(v_size_809_);
lean_inc(v_bkt_827_);
v___x_831_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_831_, 0, v_a_807_);
lean_ctor_set(v___x_831_, 1, v_b_808_);
lean_ctor_set(v___x_831_, 2, v_bkt_827_);
v_buckets_x27_832_ = lean_array_uset(v_buckets_810_, v___x_826_, v___x_831_);
v___x_833_ = lean_unsigned_to_nat(4u);
v___x_834_ = lean_nat_mul(v_size_x27_830_, v___x_833_);
v___x_835_ = lean_unsigned_to_nat(3u);
v___x_836_ = lean_nat_div(v___x_834_, v___x_835_);
lean_dec(v___x_834_);
v___x_837_ = lean_array_get_size(v_buckets_x27_832_);
v___x_838_ = lean_nat_dec_le(v___x_836_, v___x_837_);
lean_dec(v___x_836_);
if (v___x_838_ == 0)
{
lean_object* v_val_839_; lean_object* v___x_841_; 
v_val_839_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(v_buckets_x27_832_);
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 1, v_val_839_);
lean_ctor_set(v___x_812_, 0, v_size_x27_830_);
v___x_841_ = v___x_812_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_size_x27_830_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_val_839_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
else
{
lean_object* v___x_844_; 
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 1, v_buckets_x27_832_);
lean_ctor_set(v___x_812_, 0, v_size_x27_830_);
v___x_844_ = v___x_812_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_size_x27_830_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_buckets_x27_832_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
}
else
{
lean_object* v___x_846_; lean_object* v_buckets_x27_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_851_; 
lean_inc(v_bkt_827_);
v___x_846_ = lean_box(0);
v_buckets_x27_847_ = lean_array_uset(v_buckets_810_, v___x_826_, v___x_846_);
v___x_848_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_807_, v_b_808_, v_bkt_827_);
v___x_849_ = lean_array_uset(v_buckets_x27_847_, v___x_826_, v___x_848_);
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 1, v___x_849_);
v___x_851_ = v___x_812_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v_size_809_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v___x_849_);
v___x_851_ = v_reuseFailAlloc_852_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
return v___x_851_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(lean_object* v_val_854_, lean_object* v_x_855_){
_start:
{
if (!lean_is_scalar(v_x_855_))
{
lean_object* v_head_857_; lean_object* v_tail_858_; lean_object* v_arg_859_; size_t v___x_860_; size_t v___x_861_; uint8_t v___x_862_; 
v_head_857_ = lean_ctor_get(v_x_855_, 0);
v_tail_858_ = lean_ctor_get(v_x_855_, 1);
v_arg_859_ = lean_ctor_get(v_head_857_, 0);
v___x_860_ = lean_ptr_addr(v_val_854_);
v___x_861_ = lean_ptr_addr(v_arg_859_);
v___x_862_ = lean_usize_dec_eq(v___x_860_, v___x_861_);
if (v___x_862_ == 0)
{
v_x_855_ = v_tail_858_;
goto _start;
}
else
{
return v___x_862_;
}
}
else
{
uint8_t v___x_856_; 
v___x_856_ = 0;
return v___x_856_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3___boxed(lean_object* v_val_864_, lean_object* v_x_865_){
_start:
{
uint8_t v_res_866_; lean_object* v_r_867_; 
v_res_866_ = l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(v_val_864_, v_x_865_);
lean_dec(v_x_865_);
lean_dec_ref(v_val_864_);
v_r_867_ = lean_box(v_res_866_);
return v_r_867_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6(void){
_start:
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_878_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3));
v___x_879_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5));
v___x_880_ = l_Lean_Name_append(v___x_879_, v___x_878_);
return v___x_880_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8(void){
_start:
{
lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_882_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__7));
v___x_883_ = l_Lean_stringToMessageData(v___x_882_);
return v___x_883_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10(void){
_start:
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__9));
v___x_886_ = l_Lean_stringToMessageData(v___x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(lean_object* v_e_887_, lean_object* v_ctx_888_, lean_object* v___x_889_, lean_object* v_as_890_, size_t v_sz_891_, size_t v_i_892_, lean_object* v_b_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
lean_object* v_a_906_; uint8_t v___x_910_; 
v___x_910_ = lean_usize_dec_lt(v_i_892_, v_sz_891_);
if (v___x_910_ == 0)
{
lean_object* v___x_911_; 
lean_dec_ref(v___x_889_);
lean_dec_ref(v_ctx_888_);
lean_dec_ref(v_e_887_);
v___x_911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_911_, 0, v_b_893_);
return v___x_911_;
}
else
{
lean_object* v_snd_912_; lean_object* v_fst_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_1025_; 
v_snd_912_ = lean_ctor_get(v_b_893_, 1);
v_fst_913_ = lean_ctor_get(v_b_893_, 0);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_b_893_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_915_ = v_b_893_;
v_isShared_916_ = v_isSharedCheck_1025_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_snd_912_);
lean_inc(v_fst_913_);
lean_dec(v_b_893_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_1025_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v_fst_917_; lean_object* v_snd_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_1024_; 
v_fst_917_ = lean_ctor_get(v_snd_912_, 0);
v_snd_918_ = lean_ctor_get(v_snd_912_, 1);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_snd_912_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_920_ = v_snd_912_;
v_isShared_921_ = v_isSharedCheck_1024_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_snd_918_);
lean_inc(v_fst_917_);
lean_dec(v_snd_912_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_1024_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v_map_923_; lean_object* v_candidates_924_; lean_object* v_a_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v_a_933_ = lean_array_uget_borrowed(v_as_890_, v_i_892_);
v___x_934_ = lean_st_ref_get(v___y_894_);
v___x_935_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v___x_934_, v_a_933_);
lean_dec(v___x_934_);
if (lean_obj_tag(v___x_935_) == 1)
{
lean_object* v_val_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_1021_; 
v_val_936_ = lean_ctor_get(v___x_935_, 0);
v_isSharedCheck_1021_ = !lean_is_exclusive(v___x_935_);
if (v_isSharedCheck_1021_ == 0)
{
v___x_938_ = v___x_935_;
v_isShared_939_ = v_isSharedCheck_1021_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_val_936_);
lean_dec(v___x_935_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_1021_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v_hasTheoryVar_980_; lean_object* v___x_981_; 
v_hasTheoryVar_980_ = lean_ctor_get(v_ctx_888_, 1);
lean_inc_ref(v_hasTheoryVar_980_);
lean_inc(v___y_903_);
lean_inc_ref(v___y_902_);
lean_inc(v___y_901_);
lean_inc_ref(v___y_900_);
lean_inc(v___y_899_);
lean_inc_ref(v___y_898_);
lean_inc(v___y_897_);
lean_inc_ref(v___y_896_);
lean_inc(v___y_895_);
lean_inc(v___y_894_);
lean_inc(v_val_936_);
v___x_981_ = lean_apply_12(v_hasTheoryVar_980_, v_val_936_, v___y_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, lean_box(0));
if (lean_ptr_tag(v___x_981_) == 0)
{
lean_object* v_a_982_; uint8_t v___x_983_; 
v_a_982_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_a_982_);
lean_dec_ref_known(v___x_981_, 1);
v___x_983_ = lean_unbox(v_a_982_);
lean_dec(v_a_982_);
if (v___x_983_ == 0)
{
lean_del_object(v___x_938_);
lean_dec(v_val_936_);
v_map_923_ = v_fst_913_;
v_candidates_924_ = v_fst_917_;
goto v___jp_922_;
}
else
{
lean_object* v_toCold_984_; lean_object* v_options_985_; uint8_t v_hasTrace_986_; 
v_toCold_984_ = lean_ctor_get(v___y_902_, 0);
v_options_985_ = lean_ctor_get(v_toCold_984_, 2);
v_hasTrace_986_ = lean_ctor_get_uint8(v_options_985_, sizeof(void*)*1);
if (v_hasTrace_986_ == 0)
{
lean_del_object(v___x_938_);
v___y_941_ = v___y_894_;
v___y_942_ = v___y_895_;
v___y_943_ = v___y_896_;
v___y_944_ = v___y_897_;
v___y_945_ = v___y_898_;
v___y_946_ = v___y_899_;
v___y_947_ = v___y_900_;
v___y_948_ = v___y_901_;
v___y_949_ = v___y_902_;
v___y_950_ = v___y_903_;
goto v___jp_940_;
}
else
{
lean_object* v_inheritedTraceOptions_987_; lean_object* v___x_988_; lean_object* v___x_989_; uint8_t v___x_990_; 
v_inheritedTraceOptions_987_ = lean_ctor_get(v_toCold_984_, 11);
v___x_988_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3));
v___x_989_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6);
v___x_990_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_987_, v_options_985_, v___x_989_);
if (v___x_990_ == 0)
{
lean_del_object(v___x_938_);
v___y_941_ = v___y_894_;
v___y_942_ = v___y_895_;
v___y_943_ = v___y_896_;
v___y_944_ = v___y_897_;
v___y_945_ = v___y_898_;
v___y_946_ = v___y_899_;
v___y_947_ = v___y_900_;
v___y_948_ = v___y_901_;
v___y_949_ = v___y_902_;
v___y_950_ = v___y_903_;
goto v___jp_940_;
}
else
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_1000_; 
lean_inc(v_val_936_);
v___x_991_ = l_Lean_MessageData_ofExpr(v_val_936_);
v___x_992_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8);
v___x_993_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_991_);
lean_ctor_set(v___x_993_, 1, v___x_992_);
lean_inc_ref(v___x_889_);
v___x_994_ = l_Lean_MessageData_ofExpr(v___x_889_);
v___x_995_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_993_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
v___x_996_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10);
v___x_997_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_995_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
v___x_998_ = l_Nat_reprFast(v_snd_918_);
if (v_isShared_939_ == 0)
{
lean_ctor_set_tag(v___x_938_, 3);
lean_ctor_set(v___x_938_, 0, v___x_998_);
v___x_1000_ = v___x_938_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v___x_998_);
v___x_1000_ = v_reuseFailAlloc_1012_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1001_ = l_Lean_MessageData_ofFormat(v___x_1000_);
v___x_1002_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___x_997_);
lean_ctor_set(v___x_1002_, 1, v___x_1001_);
v___x_1003_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v___x_988_, v___x_1002_, v___y_900_, v___y_901_, v___y_902_, v___y_903_);
if (lean_ptr_tag(v___x_1003_) == 0)
{
lean_dec_ref_known(v___x_1003_, 1);
v___y_941_ = v___y_894_;
v___y_942_ = v___y_895_;
v___y_943_ = v___y_896_;
v___y_944_ = v___y_897_;
v___y_945_ = v___y_898_;
v___y_946_ = v___y_899_;
v___y_947_ = v___y_900_;
v___y_948_ = v___y_901_;
v___y_949_ = v___y_902_;
v___y_950_ = v___y_903_;
goto v___jp_940_;
}
else
{
lean_object* v_a_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1011_; 
lean_dec(v_val_936_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
lean_del_object(v___x_915_);
lean_dec(v_fst_913_);
lean_dec_ref(v___x_889_);
lean_dec_ref(v_ctx_888_);
lean_dec_ref(v_e_887_);
v_a_1004_ = lean_ctor_get(v___x_1003_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_1003_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1006_ = v___x_1003_;
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_a_1004_);
lean_dec(v___x_1003_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1009_; 
if (v_isShared_1007_ == 0)
{
v___x_1009_ = v___x_1006_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_a_1004_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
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
lean_object* v_a_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1020_; 
lean_del_object(v___x_938_);
lean_dec(v_val_936_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
lean_del_object(v___x_915_);
lean_dec(v_fst_913_);
lean_dec_ref(v___x_889_);
lean_dec_ref(v_ctx_888_);
lean_dec_ref(v_e_887_);
v_a_1013_ = lean_ctor_get(v___x_981_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1015_ = v___x_981_;
v_isShared_1016_ = v_isSharedCheck_1020_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_a_1013_);
lean_dec(v___x_981_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1020_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v___x_1018_; 
if (v_isShared_1016_ == 0)
{
v___x_1018_ = v___x_1015_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_a_1013_);
v___x_1018_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
return v___x_1018_;
}
}
}
v___jp_940_:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
lean_inc_ref(v_e_887_);
lean_inc(v_val_936_);
v___x_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_951_, 0, v_val_936_);
lean_ctor_set(v___x_951_, 1, v_e_887_);
v___x_952_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(v_e_887_, v_snd_918_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
if (lean_ptr_tag(v___x_952_) == 0)
{
lean_object* v_a_953_; lean_object* v___x_954_; 
v_a_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_a_953_);
lean_dec_ref_known(v___x_952_, 1);
v___x_954_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_fst_913_, v_a_953_);
if (lean_obj_tag(v___x_954_) == 1)
{
lean_object* v_val_955_; uint8_t v___x_956_; 
v_val_955_ = lean_ctor_get(v___x_954_, 0);
lean_inc(v_val_955_);
lean_dec_ref_known(v___x_954_, 1);
v___x_956_ = l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(v_val_936_, v_val_955_);
if (v___x_956_ == 0)
{
lean_object* v___x_957_; 
lean_inc(v_snd_918_);
lean_inc_ref(v___x_951_);
lean_inc_ref(v_ctx_888_);
v___x_957_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_888_, v_val_936_, v___x_951_, v_snd_918_, v_val_955_, v_fst_917_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
if (lean_ptr_tag(v___x_957_) == 0)
{
lean_object* v_a_958_; lean_object* v___x_959_; lean_object* v___x_960_; 
v_a_958_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_a_958_);
lean_dec_ref_known(v___x_957_, 1);
v___x_959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_959_, 0, v___x_951_);
lean_ctor_set(v___x_959_, 1, v_val_955_);
v___x_960_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_fst_913_, v_a_953_, v___x_959_);
v_map_923_ = v___x_960_;
v_candidates_924_ = v_a_958_;
goto v___jp_922_;
}
else
{
lean_object* v_a_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_968_; 
lean_dec(v_val_955_);
lean_dec(v_a_953_);
lean_dec_ref_known(v___x_951_, 2);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_del_object(v___x_915_);
lean_dec(v_fst_913_);
lean_dec_ref(v___x_889_);
lean_dec_ref(v_ctx_888_);
lean_dec_ref(v_e_887_);
v_a_961_ = lean_ctor_get(v___x_957_, 0);
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_968_ == 0)
{
v___x_963_ = v___x_957_;
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_a_961_);
lean_dec(v___x_957_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_966_; 
if (v_isShared_964_ == 0)
{
v___x_966_ = v___x_963_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_a_961_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
else
{
lean_dec(v_val_955_);
lean_dec(v_a_953_);
lean_dec_ref_known(v___x_951_, 2);
lean_dec(v_val_936_);
v_map_923_ = v_fst_913_;
v_candidates_924_ = v_fst_917_;
goto v___jp_922_;
}
}
else
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
lean_dec(v___x_954_);
lean_dec(v_val_936_);
v___x_969_ = lean_box(0);
v___x_970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_951_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
v___x_971_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_fst_913_, v_a_953_, v___x_970_);
v_map_923_ = v___x_971_;
v_candidates_924_ = v_fst_917_;
goto v___jp_922_;
}
}
else
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref_known(v___x_951_, 2);
lean_dec(v_val_936_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
lean_del_object(v___x_915_);
lean_dec(v_fst_913_);
lean_dec_ref(v___x_889_);
lean_dec_ref(v_ctx_888_);
lean_dec_ref(v_e_887_);
v_a_972_ = lean_ctor_get(v___x_952_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_952_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_952_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_952_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
}
}
else
{
lean_object* v___x_1022_; lean_object* v___x_1023_; 
lean_dec(v___x_935_);
lean_del_object(v___x_920_);
lean_del_object(v___x_915_);
v___x_1022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1022_, 0, v_fst_917_);
lean_ctor_set(v___x_1022_, 1, v_snd_918_);
v___x_1023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1023_, 0, v_fst_913_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
v_a_906_ = v___x_1023_;
goto v___jp_905_;
}
v___jp_922_:
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_925_ = lean_unsigned_to_nat(1u);
v___x_926_ = lean_nat_add(v_snd_918_, v___x_925_);
lean_dec(v_snd_918_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v___x_926_);
lean_ctor_set(v___x_920_, 0, v_candidates_924_);
v___x_928_ = v___x_920_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_candidates_924_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v___x_926_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 1, v___x_928_);
lean_ctor_set(v___x_915_, 0, v_map_923_);
v___x_930_ = v___x_915_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_map_923_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v___x_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
v_a_906_ = v___x_930_;
goto v___jp_905_;
}
}
}
}
}
}
v___jp_905_:
{
size_t v___x_907_; size_t v___x_908_; 
v___x_907_ = ((size_t)1ULL);
v___x_908_ = lean_usize_add(v_i_892_, v___x_907_);
v_i_892_ = v___x_908_;
v_b_893_ = v_a_906_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___boxed(lean_object** _args){
lean_object* v_e_1026_ = _args[0];
lean_object* v_ctx_1027_ = _args[1];
lean_object* v___x_1028_ = _args[2];
lean_object* v_as_1029_ = _args[3];
lean_object* v_sz_1030_ = _args[4];
lean_object* v_i_1031_ = _args[5];
lean_object* v_b_1032_ = _args[6];
lean_object* v___y_1033_ = _args[7];
lean_object* v___y_1034_ = _args[8];
lean_object* v___y_1035_ = _args[9];
lean_object* v___y_1036_ = _args[10];
lean_object* v___y_1037_ = _args[11];
lean_object* v___y_1038_ = _args[12];
lean_object* v___y_1039_ = _args[13];
lean_object* v___y_1040_ = _args[14];
lean_object* v___y_1041_ = _args[15];
lean_object* v___y_1042_ = _args[16];
lean_object* v___y_1043_ = _args[17];
_start:
{
size_t v_sz_boxed_1044_; size_t v_i_boxed_1045_; lean_object* v_res_1046_; 
v_sz_boxed_1044_ = lean_unbox_usize(v_sz_1030_);
lean_dec(v_sz_1030_);
v_i_boxed_1045_ = lean_unbox_usize(v_i_1031_);
lean_dec(v_i_1031_);
v_res_1046_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_e_1026_, v_ctx_1027_, v___x_1028_, v_as_1029_, v_sz_boxed_1044_, v_i_boxed_1045_, v_b_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec_ref(v_as_1029_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(lean_object* v_ctx_1047_, uint8_t v_a_1048_, lean_object* v_as_1049_, size_t v_sz_1050_, size_t v_i_1051_, lean_object* v_b_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
uint8_t v___x_1064_; 
v___x_1064_ = lean_usize_dec_lt(v_i_1051_, v_sz_1050_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; 
lean_dec_ref(v_ctx_1047_);
v___x_1065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1065_, 0, v_b_1052_);
return v___x_1065_;
}
else
{
lean_object* v_snd_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1170_; 
v_snd_1066_ = lean_ctor_get(v_b_1052_, 1);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_b_1052_);
if (v_isSharedCheck_1170_ == 0)
{
lean_object* v_unused_1171_; 
v_unused_1171_ = lean_ctor_get(v_b_1052_, 0);
lean_dec(v_unused_1171_);
v___x_1068_ = v_b_1052_;
v_isShared_1069_ = v_isSharedCheck_1170_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_snd_1066_);
lean_dec(v_b_1052_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1170_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v_fst_1070_; lean_object* v_snd_1071_; lean_object* v___x_1073_; uint8_t v_isShared_1074_; uint8_t v_isSharedCheck_1169_; 
v_fst_1070_ = lean_ctor_get(v_snd_1066_, 0);
v_snd_1071_ = lean_ctor_get(v_snd_1066_, 1);
v_isSharedCheck_1169_ = !lean_is_exclusive(v_snd_1066_);
if (v_isSharedCheck_1169_ == 0)
{
v___x_1073_ = v_snd_1066_;
v_isShared_1074_ = v_isSharedCheck_1169_;
goto v_resetjp_1072_;
}
else
{
lean_inc(v_snd_1071_);
lean_inc(v_fst_1070_);
lean_dec(v_snd_1066_);
v___x_1073_ = lean_box(0);
v_isShared_1074_ = v_isSharedCheck_1169_;
goto v_resetjp_1072_;
}
v_resetjp_1072_:
{
lean_object* v___x_1075_; lean_object* v_a_1077_; lean_object* v_a_1090_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; uint8_t v___y_1166_; uint8_t v___x_1167_; 
v___x_1075_ = lean_box(0);
v_a_1090_ = lean_array_uget_borrowed(v_as_1049_, v_i_1051_);
v___x_1167_ = l_Lean_Expr_isApp(v_a_1090_);
if (v___x_1167_ == 0)
{
v___y_1166_ = v_a_1048_;
goto v___jp_1165_;
}
else
{
uint8_t v___x_1168_; 
v___x_1168_ = l_Lean_Expr_isEq(v_a_1090_);
if (v___x_1168_ == 0)
{
goto v___jp_1120_;
}
else
{
v___y_1166_ = v_a_1048_;
goto v___jp_1165_;
}
}
v___jp_1076_:
{
lean_object* v___x_1079_; 
if (v_isShared_1074_ == 0)
{
lean_ctor_set(v___x_1073_, 1, v_a_1077_);
lean_ctor_set(v___x_1073_, 0, v___x_1075_);
v___x_1079_ = v___x_1073_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1075_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v_a_1077_);
v___x_1079_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
size_t v___x_1080_; size_t v___x_1081_; 
v___x_1080_ = ((size_t)1ULL);
v___x_1081_ = lean_usize_add(v_i_1051_, v___x_1080_);
v_i_1051_ = v___x_1081_;
v_b_1052_ = v___x_1079_;
goto _start;
}
}
v___jp_1084_:
{
lean_object* v___x_1086_; 
if (v_isShared_1069_ == 0)
{
lean_ctor_set(v___x_1068_, 1, v_snd_1071_);
lean_ctor_set(v___x_1068_, 0, v_fst_1070_);
v___x_1086_ = v___x_1068_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_fst_1070_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v_snd_1071_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
v_a_1077_ = v___x_1086_;
goto v___jp_1076_;
}
}
v___jp_1088_:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1089_, 0, v_fst_1070_);
lean_ctor_set(v___x_1089_, 1, v_snd_1071_);
v_a_1077_ = v___x_1089_;
goto v___jp_1076_;
}
v___jp_1091_:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; size_t v_sz_1097_; size_t v___x_1098_; lean_object* v___x_1099_; 
v___x_1095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1095_, 0, v_snd_1071_);
lean_ctor_set(v___x_1095_, 1, v___y_1092_);
v___x_1096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1096_, 0, v_fst_1070_);
lean_ctor_set(v___x_1096_, 1, v___x_1095_);
v_sz_1097_ = lean_array_size(v___y_1094_);
v___x_1098_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1047_);
lean_inc(v_a_1090_);
v___x_1099_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1090_, v_ctx_1047_, v___y_1093_, v___y_1094_, v_sz_1097_, v___x_1098_, v___x_1096_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
lean_dec_ref(v___y_1094_);
if (lean_ptr_tag(v___x_1099_) == 0)
{
lean_object* v_a_1100_; lean_object* v_snd_1101_; lean_object* v_fst_1102_; lean_object* v_fst_1103_; lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1110_; 
v_a_1100_ = lean_ctor_get(v___x_1099_, 0);
lean_inc(v_a_1100_);
lean_dec_ref_known(v___x_1099_, 1);
v_snd_1101_ = lean_ctor_get(v_a_1100_, 1);
lean_inc(v_snd_1101_);
v_fst_1102_ = lean_ctor_get(v_a_1100_, 0);
lean_inc(v_fst_1102_);
lean_dec(v_a_1100_);
v_fst_1103_ = lean_ctor_get(v_snd_1101_, 0);
v_isSharedCheck_1110_ = !lean_is_exclusive(v_snd_1101_);
if (v_isSharedCheck_1110_ == 0)
{
lean_object* v_unused_1111_; 
v_unused_1111_ = lean_ctor_get(v_snd_1101_, 1);
lean_dec(v_unused_1111_);
v___x_1105_ = v_snd_1101_;
v_isShared_1106_ = v_isSharedCheck_1110_;
goto v_resetjp_1104_;
}
else
{
lean_inc(v_fst_1103_);
lean_dec(v_snd_1101_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1110_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
lean_object* v___x_1108_; 
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 1, v_fst_1103_);
lean_ctor_set(v___x_1105_, 0, v_fst_1102_);
v___x_1108_ = v___x_1105_;
goto v_reusejp_1107_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v_fst_1102_);
lean_ctor_set(v_reuseFailAlloc_1109_, 1, v_fst_1103_);
v___x_1108_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1107_;
}
v_reusejp_1107_:
{
v_a_1077_ = v___x_1108_;
goto v___jp_1076_;
}
}
}
else
{
lean_object* v_a_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1119_; 
lean_del_object(v___x_1073_);
lean_dec_ref(v_ctx_1047_);
v_a_1112_ = lean_ctor_get(v___x_1099_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___x_1099_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1114_ = v___x_1099_;
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_a_1112_);
lean_dec(v___x_1099_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1117_; 
if (v_isShared_1115_ == 0)
{
v___x_1117_ = v___x_1114_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_a_1112_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
}
}
v___jp_1120_:
{
uint8_t v___x_1121_; 
v___x_1121_ = l_Lean_Expr_isHEq(v_a_1090_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; 
lean_inc(v_a_1090_);
v___x_1122_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1090_, v___y_1053_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
if (lean_ptr_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; uint8_t v___x_1124_; 
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_a_1123_);
lean_dec_ref_known(v___x_1122_, 1);
v___x_1124_ = lean_unbox(v_a_1123_);
lean_dec(v_a_1123_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; 
lean_del_object(v___x_1068_);
v___x_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1125_, 0, v_fst_1070_);
lean_ctor_set(v___x_1125_, 1, v_snd_1071_);
v_a_1077_ = v___x_1125_;
goto v___jp_1076_;
}
else
{
lean_object* v_isInterpreted_1126_; lean_object* v___x_1127_; 
v_isInterpreted_1126_ = lean_ctor_get(v_ctx_1047_, 0);
lean_inc_ref(v_isInterpreted_1126_);
lean_inc(v___y_1062_);
lean_inc_ref(v___y_1061_);
lean_inc(v___y_1060_);
lean_inc_ref(v___y_1059_);
lean_inc(v___y_1058_);
lean_inc_ref(v___y_1057_);
lean_inc(v___y_1056_);
lean_inc_ref(v___y_1055_);
lean_inc(v___y_1054_);
lean_inc(v___y_1053_);
lean_inc(v_a_1090_);
v___x_1127_ = lean_apply_12(v_isInterpreted_1126_, v_a_1090_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, lean_box(0));
if (lean_ptr_tag(v___x_1127_) == 0)
{
lean_object* v_a_1128_; uint8_t v___x_1129_; 
v_a_1128_ = lean_ctor_get(v___x_1127_, 0);
lean_inc(v_a_1128_);
lean_dec_ref_known(v___x_1127_, 1);
v___x_1129_ = lean_unbox(v_a_1128_);
lean_dec(v_a_1128_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = l_Lean_Expr_getAppFn(v_a_1090_);
lean_inc_ref(v___x_1130_);
v___x_1131_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1130_, v___y_1061_, v___y_1062_);
if (lean_ptr_tag(v___x_1131_) == 0)
{
lean_object* v_a_1132_; uint8_t v___x_1133_; 
v_a_1132_ = lean_ctor_get(v___x_1131_, 0);
lean_inc(v_a_1132_);
lean_dec_ref_known(v___x_1131_, 1);
v___x_1133_ = lean_unbox(v_a_1132_);
lean_dec(v_a_1132_);
if (v___x_1133_ == 0)
{
uint8_t v___x_1134_; 
v___x_1134_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1130_);
if (v___x_1134_ == 0)
{
lean_object* v___x_1135_; uint8_t v___x_1136_; 
lean_del_object(v___x_1068_);
v___x_1135_ = lean_unsigned_to_nat(0u);
v___x_1136_ = l_Lean_Expr_isApp(v_a_1090_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; 
v___x_1137_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1092_ = v___x_1135_;
v___y_1093_ = v___x_1130_;
v___y_1094_ = v___x_1137_;
goto v___jp_1091_;
}
else
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1138_ = l_Lean_Expr_getAppNumArgs(v_a_1090_);
v___x_1139_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1138_, v_a_1090_);
lean_dec(v___x_1138_);
v___y_1092_ = v___x_1135_;
v___y_1093_ = v___x_1130_;
v___y_1094_ = v___x_1139_;
goto v___jp_1091_;
}
}
else
{
lean_dec_ref(v___x_1130_);
goto v___jp_1084_;
}
}
else
{
lean_dec_ref(v___x_1130_);
goto v___jp_1084_;
}
}
else
{
lean_object* v_a_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1147_; 
lean_dec_ref(v___x_1130_);
lean_del_object(v___x_1073_);
lean_dec(v_snd_1071_);
lean_dec(v_fst_1070_);
lean_del_object(v___x_1068_);
lean_dec_ref(v_ctx_1047_);
v_a_1140_ = lean_ctor_get(v___x_1131_, 0);
v_isSharedCheck_1147_ = !lean_is_exclusive(v___x_1131_);
if (v_isSharedCheck_1147_ == 0)
{
v___x_1142_ = v___x_1131_;
v_isShared_1143_ = v_isSharedCheck_1147_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_a_1140_);
lean_dec(v___x_1131_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1147_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v___x_1145_; 
if (v_isShared_1143_ == 0)
{
v___x_1145_ = v___x_1142_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v_a_1140_);
v___x_1145_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
return v___x_1145_;
}
}
}
}
else
{
lean_object* v___x_1148_; 
lean_del_object(v___x_1068_);
v___x_1148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1148_, 0, v_fst_1070_);
lean_ctor_set(v___x_1148_, 1, v_snd_1071_);
v_a_1077_ = v___x_1148_;
goto v___jp_1076_;
}
}
else
{
lean_object* v_a_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1156_; 
lean_del_object(v___x_1073_);
lean_dec(v_snd_1071_);
lean_dec(v_fst_1070_);
lean_del_object(v___x_1068_);
lean_dec_ref(v_ctx_1047_);
v_a_1149_ = lean_ctor_get(v___x_1127_, 0);
v_isSharedCheck_1156_ = !lean_is_exclusive(v___x_1127_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1151_ = v___x_1127_;
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_a_1149_);
lean_dec(v___x_1127_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v___x_1154_; 
if (v_isShared_1152_ == 0)
{
v___x_1154_ = v___x_1151_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_a_1149_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
return v___x_1154_;
}
}
}
}
}
else
{
lean_object* v_a_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1164_; 
lean_del_object(v___x_1073_);
lean_dec(v_snd_1071_);
lean_dec(v_fst_1070_);
lean_del_object(v___x_1068_);
lean_dec_ref(v_ctx_1047_);
v_a_1157_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1164_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1164_ == 0)
{
v___x_1159_ = v___x_1122_;
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_a_1157_);
lean_dec(v___x_1122_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1162_; 
if (v_isShared_1160_ == 0)
{
v___x_1162_ = v___x_1159_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_a_1157_);
v___x_1162_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
return v___x_1162_;
}
}
}
}
else
{
lean_del_object(v___x_1068_);
goto v___jp_1088_;
}
}
v___jp_1165_:
{
if (v___y_1166_ == 0)
{
lean_del_object(v___x_1068_);
goto v___jp_1088_;
}
else
{
goto v___jp_1120_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20___boxed(lean_object** _args){
lean_object* v_ctx_1172_ = _args[0];
lean_object* v_a_1173_ = _args[1];
lean_object* v_as_1174_ = _args[2];
lean_object* v_sz_1175_ = _args[3];
lean_object* v_i_1176_ = _args[4];
lean_object* v_b_1177_ = _args[5];
lean_object* v___y_1178_ = _args[6];
lean_object* v___y_1179_ = _args[7];
lean_object* v___y_1180_ = _args[8];
lean_object* v___y_1181_ = _args[9];
lean_object* v___y_1182_ = _args[10];
lean_object* v___y_1183_ = _args[11];
lean_object* v___y_1184_ = _args[12];
lean_object* v___y_1185_ = _args[13];
lean_object* v___y_1186_ = _args[14];
lean_object* v___y_1187_ = _args[15];
lean_object* v___y_1188_ = _args[16];
_start:
{
uint8_t v_a_128977__boxed_1189_; size_t v_sz_boxed_1190_; size_t v_i_boxed_1191_; lean_object* v_res_1192_; 
v_a_128977__boxed_1189_ = lean_unbox(v_a_1173_);
v_sz_boxed_1190_ = lean_unbox_usize(v_sz_1175_);
lean_dec(v_sz_1175_);
v_i_boxed_1191_ = lean_unbox_usize(v_i_1176_);
lean_dec(v_i_1176_);
v_res_1192_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(v_ctx_1172_, v_a_128977__boxed_1189_, v_as_1174_, v_sz_boxed_1190_, v_i_boxed_1191_, v_b_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v_as_1174_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(lean_object* v_ctx_1193_, uint8_t v_a_1194_, lean_object* v_as_1195_, size_t v_sz_1196_, size_t v_i_1197_, lean_object* v_b_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
uint8_t v___x_1210_; 
v___x_1210_ = lean_usize_dec_lt(v_i_1197_, v_sz_1196_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; 
lean_dec_ref(v_ctx_1193_);
v___x_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1211_, 0, v_b_1198_);
return v___x_1211_;
}
else
{
lean_object* v_snd_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1316_; 
v_snd_1212_ = lean_ctor_get(v_b_1198_, 1);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_b_1198_);
if (v_isSharedCheck_1316_ == 0)
{
lean_object* v_unused_1317_; 
v_unused_1317_ = lean_ctor_get(v_b_1198_, 0);
lean_dec(v_unused_1317_);
v___x_1214_ = v_b_1198_;
v_isShared_1215_ = v_isSharedCheck_1316_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_snd_1212_);
lean_dec(v_b_1198_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1316_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v_fst_1216_; lean_object* v_snd_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1315_; 
v_fst_1216_ = lean_ctor_get(v_snd_1212_, 0);
v_snd_1217_ = lean_ctor_get(v_snd_1212_, 1);
v_isSharedCheck_1315_ = !lean_is_exclusive(v_snd_1212_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1219_ = v_snd_1212_;
v_isShared_1220_ = v_isSharedCheck_1315_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_snd_1217_);
lean_inc(v_fst_1216_);
lean_dec(v_snd_1212_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1315_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; lean_object* v_a_1223_; lean_object* v_a_1236_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___y_1240_; uint8_t v___y_1312_; uint8_t v___x_1313_; 
v___x_1221_ = lean_box(0);
v_a_1236_ = lean_array_uget_borrowed(v_as_1195_, v_i_1197_);
v___x_1313_ = l_Lean_Expr_isApp(v_a_1236_);
if (v___x_1313_ == 0)
{
v___y_1312_ = v_a_1194_;
goto v___jp_1311_;
}
else
{
uint8_t v___x_1314_; 
v___x_1314_ = l_Lean_Expr_isEq(v_a_1236_);
if (v___x_1314_ == 0)
{
goto v___jp_1266_;
}
else
{
v___y_1312_ = v_a_1194_;
goto v___jp_1311_;
}
}
v___jp_1222_:
{
lean_object* v___x_1225_; 
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 1, v_a_1223_);
lean_ctor_set(v___x_1219_, 0, v___x_1221_);
v___x_1225_ = v___x_1219_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v___x_1221_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_a_1223_);
v___x_1225_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
size_t v___x_1226_; size_t v___x_1227_; lean_object* v___x_1228_; 
v___x_1226_ = ((size_t)1ULL);
v___x_1227_ = lean_usize_add(v_i_1197_, v___x_1226_);
v___x_1228_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(v_ctx_1193_, v_a_1194_, v_as_1195_, v_sz_1196_, v___x_1227_, v___x_1225_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
return v___x_1228_;
}
}
v___jp_1230_:
{
lean_object* v___x_1232_; 
if (v_isShared_1215_ == 0)
{
lean_ctor_set(v___x_1214_, 1, v_snd_1217_);
lean_ctor_set(v___x_1214_, 0, v_fst_1216_);
v___x_1232_ = v___x_1214_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v_fst_1216_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_snd_1217_);
v___x_1232_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
v_a_1223_ = v___x_1232_;
goto v___jp_1222_;
}
}
v___jp_1234_:
{
lean_object* v___x_1235_; 
v___x_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1235_, 0, v_fst_1216_);
lean_ctor_set(v___x_1235_, 1, v_snd_1217_);
v_a_1223_ = v___x_1235_;
goto v___jp_1222_;
}
v___jp_1237_:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; size_t v_sz_1243_; size_t v___x_1244_; lean_object* v___x_1245_; 
v___x_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1241_, 0, v_snd_1217_);
lean_ctor_set(v___x_1241_, 1, v___y_1238_);
v___x_1242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1242_, 0, v_fst_1216_);
lean_ctor_set(v___x_1242_, 1, v___x_1241_);
v_sz_1243_ = lean_array_size(v___y_1240_);
v___x_1244_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1193_);
lean_inc(v_a_1236_);
v___x_1245_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1236_, v_ctx_1193_, v___y_1239_, v___y_1240_, v_sz_1243_, v___x_1244_, v___x_1242_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
lean_dec_ref(v___y_1240_);
if (lean_ptr_tag(v___x_1245_) == 0)
{
lean_object* v_a_1246_; lean_object* v_snd_1247_; lean_object* v_fst_1248_; lean_object* v_fst_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1256_; 
v_a_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1245_, 1);
v_snd_1247_ = lean_ctor_get(v_a_1246_, 1);
lean_inc(v_snd_1247_);
v_fst_1248_ = lean_ctor_get(v_a_1246_, 0);
lean_inc(v_fst_1248_);
lean_dec(v_a_1246_);
v_fst_1249_ = lean_ctor_get(v_snd_1247_, 0);
v_isSharedCheck_1256_ = !lean_is_exclusive(v_snd_1247_);
if (v_isSharedCheck_1256_ == 0)
{
lean_object* v_unused_1257_; 
v_unused_1257_ = lean_ctor_get(v_snd_1247_, 1);
lean_dec(v_unused_1257_);
v___x_1251_ = v_snd_1247_;
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_fst_1249_);
lean_dec(v_snd_1247_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v___x_1254_; 
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 1, v_fst_1249_);
lean_ctor_set(v___x_1251_, 0, v_fst_1248_);
v___x_1254_ = v___x_1251_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_fst_1248_);
lean_ctor_set(v_reuseFailAlloc_1255_, 1, v_fst_1249_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
v_a_1223_ = v___x_1254_;
goto v___jp_1222_;
}
}
}
else
{
lean_object* v_a_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1265_; 
lean_del_object(v___x_1219_);
lean_dec_ref(v_ctx_1193_);
v_a_1258_ = lean_ctor_get(v___x_1245_, 0);
v_isSharedCheck_1265_ = !lean_is_exclusive(v___x_1245_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1260_ = v___x_1245_;
v_isShared_1261_ = v_isSharedCheck_1265_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_a_1258_);
lean_dec(v___x_1245_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1265_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___x_1263_; 
if (v_isShared_1261_ == 0)
{
v___x_1263_ = v___x_1260_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_a_1258_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
}
v___jp_1266_:
{
uint8_t v___x_1267_; 
v___x_1267_ = l_Lean_Expr_isHEq(v_a_1236_);
if (v___x_1267_ == 0)
{
lean_object* v___x_1268_; 
lean_inc(v_a_1236_);
v___x_1268_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1236_, v___y_1199_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1268_) == 0)
{
lean_object* v_a_1269_; uint8_t v___x_1270_; 
v_a_1269_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_a_1269_);
lean_dec_ref_known(v___x_1268_, 1);
v___x_1270_ = lean_unbox(v_a_1269_);
lean_dec(v_a_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1271_; 
lean_del_object(v___x_1214_);
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v_fst_1216_);
lean_ctor_set(v___x_1271_, 1, v_snd_1217_);
v_a_1223_ = v___x_1271_;
goto v___jp_1222_;
}
else
{
lean_object* v_isInterpreted_1272_; lean_object* v___x_1273_; 
v_isInterpreted_1272_ = lean_ctor_get(v_ctx_1193_, 0);
lean_inc_ref(v_isInterpreted_1272_);
lean_inc(v___y_1208_);
lean_inc_ref(v___y_1207_);
lean_inc(v___y_1206_);
lean_inc_ref(v___y_1205_);
lean_inc(v___y_1204_);
lean_inc_ref(v___y_1203_);
lean_inc(v___y_1202_);
lean_inc_ref(v___y_1201_);
lean_inc(v___y_1200_);
lean_inc(v___y_1199_);
lean_inc(v_a_1236_);
v___x_1273_ = lean_apply_12(v_isInterpreted_1272_, v_a_1236_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, lean_box(0));
if (lean_ptr_tag(v___x_1273_) == 0)
{
lean_object* v_a_1274_; uint8_t v___x_1275_; 
v_a_1274_ = lean_ctor_get(v___x_1273_, 0);
lean_inc(v_a_1274_);
lean_dec_ref_known(v___x_1273_, 1);
v___x_1275_ = lean_unbox(v_a_1274_);
lean_dec(v_a_1274_);
if (v___x_1275_ == 0)
{
lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1276_ = l_Lean_Expr_getAppFn(v_a_1236_);
lean_inc_ref(v___x_1276_);
v___x_1277_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1276_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1277_) == 0)
{
lean_object* v_a_1278_; uint8_t v___x_1279_; 
v_a_1278_ = lean_ctor_get(v___x_1277_, 0);
lean_inc(v_a_1278_);
lean_dec_ref_known(v___x_1277_, 1);
v___x_1279_ = lean_unbox(v_a_1278_);
lean_dec(v_a_1278_);
if (v___x_1279_ == 0)
{
uint8_t v___x_1280_; 
v___x_1280_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1276_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; uint8_t v___x_1282_; 
lean_del_object(v___x_1214_);
v___x_1281_ = lean_unsigned_to_nat(0u);
v___x_1282_ = l_Lean_Expr_isApp(v_a_1236_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; 
v___x_1283_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1238_ = v___x_1281_;
v___y_1239_ = v___x_1276_;
v___y_1240_ = v___x_1283_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1284_; lean_object* v___x_1285_; 
v___x_1284_ = l_Lean_Expr_getAppNumArgs(v_a_1236_);
v___x_1285_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1284_, v_a_1236_);
lean_dec(v___x_1284_);
v___y_1238_ = v___x_1281_;
v___y_1239_ = v___x_1276_;
v___y_1240_ = v___x_1285_;
goto v___jp_1237_;
}
}
else
{
lean_dec_ref(v___x_1276_);
goto v___jp_1230_;
}
}
else
{
lean_dec_ref(v___x_1276_);
goto v___jp_1230_;
}
}
else
{
lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1293_; 
lean_dec_ref(v___x_1276_);
lean_del_object(v___x_1219_);
lean_dec(v_snd_1217_);
lean_dec(v_fst_1216_);
lean_del_object(v___x_1214_);
lean_dec_ref(v_ctx_1193_);
v_a_1286_ = lean_ctor_get(v___x_1277_, 0);
v_isSharedCheck_1293_ = !lean_is_exclusive(v___x_1277_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1288_ = v___x_1277_;
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___x_1277_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___x_1291_; 
if (v_isShared_1289_ == 0)
{
v___x_1291_ = v___x_1288_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_a_1286_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
}
}
else
{
lean_object* v___x_1294_; 
lean_del_object(v___x_1214_);
v___x_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1294_, 0, v_fst_1216_);
lean_ctor_set(v___x_1294_, 1, v_snd_1217_);
v_a_1223_ = v___x_1294_;
goto v___jp_1222_;
}
}
else
{
lean_object* v_a_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1302_; 
lean_del_object(v___x_1219_);
lean_dec(v_snd_1217_);
lean_dec(v_fst_1216_);
lean_del_object(v___x_1214_);
lean_dec_ref(v_ctx_1193_);
v_a_1295_ = lean_ctor_get(v___x_1273_, 0);
v_isSharedCheck_1302_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1302_ == 0)
{
v___x_1297_ = v___x_1273_;
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_a_1295_);
lean_dec(v___x_1273_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1300_; 
if (v_isShared_1298_ == 0)
{
v___x_1300_ = v___x_1297_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v_a_1295_);
v___x_1300_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
return v___x_1300_;
}
}
}
}
}
else
{
lean_object* v_a_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1310_; 
lean_del_object(v___x_1219_);
lean_dec(v_snd_1217_);
lean_dec(v_fst_1216_);
lean_del_object(v___x_1214_);
lean_dec_ref(v_ctx_1193_);
v_a_1303_ = lean_ctor_get(v___x_1268_, 0);
v_isSharedCheck_1310_ = !lean_is_exclusive(v___x_1268_);
if (v_isSharedCheck_1310_ == 0)
{
v___x_1305_ = v___x_1268_;
v_isShared_1306_ = v_isSharedCheck_1310_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_a_1303_);
lean_dec(v___x_1268_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1310_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___x_1308_; 
if (v_isShared_1306_ == 0)
{
v___x_1308_ = v___x_1305_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v_a_1303_);
v___x_1308_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
return v___x_1308_;
}
}
}
}
else
{
lean_del_object(v___x_1214_);
goto v___jp_1234_;
}
}
v___jp_1311_:
{
if (v___y_1312_ == 0)
{
lean_del_object(v___x_1214_);
goto v___jp_1234_;
}
else
{
goto v___jp_1266_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15___boxed(lean_object** _args){
lean_object* v_ctx_1318_ = _args[0];
lean_object* v_a_1319_ = _args[1];
lean_object* v_as_1320_ = _args[2];
lean_object* v_sz_1321_ = _args[3];
lean_object* v_i_1322_ = _args[4];
lean_object* v_b_1323_ = _args[5];
lean_object* v___y_1324_ = _args[6];
lean_object* v___y_1325_ = _args[7];
lean_object* v___y_1326_ = _args[8];
lean_object* v___y_1327_ = _args[9];
lean_object* v___y_1328_ = _args[10];
lean_object* v___y_1329_ = _args[11];
lean_object* v___y_1330_ = _args[12];
lean_object* v___y_1331_ = _args[13];
lean_object* v___y_1332_ = _args[14];
lean_object* v___y_1333_ = _args[15];
lean_object* v___y_1334_ = _args[16];
_start:
{
uint8_t v_a_129213__boxed_1335_; size_t v_sz_boxed_1336_; size_t v_i_boxed_1337_; lean_object* v_res_1338_; 
v_a_129213__boxed_1335_ = lean_unbox(v_a_1319_);
v_sz_boxed_1336_ = lean_unbox_usize(v_sz_1321_);
lean_dec(v_sz_1321_);
v_i_boxed_1337_ = lean_unbox_usize(v_i_1322_);
lean_dec(v_i_1322_);
v_res_1338_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(v_ctx_1318_, v_a_129213__boxed_1335_, v_as_1320_, v_sz_boxed_1336_, v_i_boxed_1337_, v_b_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
lean_dec(v___y_1333_);
lean_dec_ref(v___y_1332_);
lean_dec(v___y_1331_);
lean_dec_ref(v___y_1330_);
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec(v___y_1325_);
lean_dec(v___y_1324_);
lean_dec_ref(v_as_1320_);
return v_res_1338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(lean_object* v_ctx_1339_, uint8_t v_a_1340_, lean_object* v_as_1341_, size_t v_sz_1342_, size_t v_i_1343_, lean_object* v_b_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
uint8_t v___x_1356_; 
v___x_1356_ = lean_usize_dec_lt(v_i_1343_, v_sz_1342_);
if (v___x_1356_ == 0)
{
lean_object* v___x_1357_; 
lean_dec_ref(v_ctx_1339_);
v___x_1357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1357_, 0, v_b_1344_);
return v___x_1357_;
}
else
{
lean_object* v_snd_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1462_; 
v_snd_1358_ = lean_ctor_get(v_b_1344_, 1);
v_isSharedCheck_1462_ = !lean_is_exclusive(v_b_1344_);
if (v_isSharedCheck_1462_ == 0)
{
lean_object* v_unused_1463_; 
v_unused_1463_ = lean_ctor_get(v_b_1344_, 0);
lean_dec(v_unused_1463_);
v___x_1360_ = v_b_1344_;
v_isShared_1361_ = v_isSharedCheck_1462_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_snd_1358_);
lean_dec(v_b_1344_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1462_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v_fst_1362_; lean_object* v_snd_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1461_; 
v_fst_1362_ = lean_ctor_get(v_snd_1358_, 0);
v_snd_1363_ = lean_ctor_get(v_snd_1358_, 1);
v_isSharedCheck_1461_ = !lean_is_exclusive(v_snd_1358_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1365_ = v_snd_1358_;
v_isShared_1366_ = v_isSharedCheck_1461_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_snd_1363_);
lean_inc(v_fst_1362_);
lean_dec(v_snd_1358_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1461_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1367_; lean_object* v_a_1369_; lean_object* v_a_1382_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___y_1386_; uint8_t v___y_1458_; uint8_t v___x_1459_; 
v___x_1367_ = lean_box(0);
v_a_1382_ = lean_array_uget_borrowed(v_as_1341_, v_i_1343_);
v___x_1459_ = l_Lean_Expr_isApp(v_a_1382_);
if (v___x_1459_ == 0)
{
v___y_1458_ = v_a_1340_;
goto v___jp_1457_;
}
else
{
uint8_t v___x_1460_; 
v___x_1460_ = l_Lean_Expr_isEq(v_a_1382_);
if (v___x_1460_ == 0)
{
goto v___jp_1412_;
}
else
{
v___y_1458_ = v_a_1340_;
goto v___jp_1457_;
}
}
v___jp_1368_:
{
lean_object* v___x_1371_; 
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 1, v_a_1369_);
lean_ctor_set(v___x_1365_, 0, v___x_1367_);
v___x_1371_ = v___x_1365_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v___x_1367_);
lean_ctor_set(v_reuseFailAlloc_1375_, 1, v_a_1369_);
v___x_1371_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
size_t v___x_1372_; size_t v___x_1373_; 
v___x_1372_ = ((size_t)1ULL);
v___x_1373_ = lean_usize_add(v_i_1343_, v___x_1372_);
v_i_1343_ = v___x_1373_;
v_b_1344_ = v___x_1371_;
goto _start;
}
}
v___jp_1376_:
{
lean_object* v___x_1378_; 
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v_snd_1363_);
lean_ctor_set(v___x_1360_, 0, v_fst_1362_);
v___x_1378_ = v___x_1360_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_fst_1362_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_snd_1363_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
v_a_1369_ = v___x_1378_;
goto v___jp_1368_;
}
}
v___jp_1380_:
{
lean_object* v___x_1381_; 
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v_fst_1362_);
lean_ctor_set(v___x_1381_, 1, v_snd_1363_);
v_a_1369_ = v___x_1381_;
goto v___jp_1368_;
}
v___jp_1383_:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; size_t v_sz_1389_; size_t v___x_1390_; lean_object* v___x_1391_; 
v___x_1387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1387_, 0, v_snd_1363_);
lean_ctor_set(v___x_1387_, 1, v___y_1385_);
v___x_1388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1388_, 0, v_fst_1362_);
lean_ctor_set(v___x_1388_, 1, v___x_1387_);
v_sz_1389_ = lean_array_size(v___y_1386_);
v___x_1390_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1339_);
lean_inc(v_a_1382_);
v___x_1391_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1382_, v_ctx_1339_, v___y_1384_, v___y_1386_, v_sz_1389_, v___x_1390_, v___x_1388_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_);
lean_dec_ref(v___y_1386_);
if (lean_ptr_tag(v___x_1391_) == 0)
{
lean_object* v_a_1392_; lean_object* v_snd_1393_; lean_object* v_fst_1394_; lean_object* v_fst_1395_; lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1402_; 
v_a_1392_ = lean_ctor_get(v___x_1391_, 0);
lean_inc(v_a_1392_);
lean_dec_ref_known(v___x_1391_, 1);
v_snd_1393_ = lean_ctor_get(v_a_1392_, 1);
lean_inc(v_snd_1393_);
v_fst_1394_ = lean_ctor_get(v_a_1392_, 0);
lean_inc(v_fst_1394_);
lean_dec(v_a_1392_);
v_fst_1395_ = lean_ctor_get(v_snd_1393_, 0);
v_isSharedCheck_1402_ = !lean_is_exclusive(v_snd_1393_);
if (v_isSharedCheck_1402_ == 0)
{
lean_object* v_unused_1403_; 
v_unused_1403_ = lean_ctor_get(v_snd_1393_, 1);
lean_dec(v_unused_1403_);
v___x_1397_ = v_snd_1393_;
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
else
{
lean_inc(v_fst_1395_);
lean_dec(v_snd_1393_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v___x_1400_; 
if (v_isShared_1398_ == 0)
{
lean_ctor_set(v___x_1397_, 1, v_fst_1395_);
lean_ctor_set(v___x_1397_, 0, v_fst_1394_);
v___x_1400_ = v___x_1397_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v_fst_1394_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v_fst_1395_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
v_a_1369_ = v___x_1400_;
goto v___jp_1368_;
}
}
}
else
{
lean_object* v_a_1404_; lean_object* v___x_1406_; uint8_t v_isShared_1407_; uint8_t v_isSharedCheck_1411_; 
lean_del_object(v___x_1365_);
lean_dec_ref(v_ctx_1339_);
v_a_1404_ = lean_ctor_get(v___x_1391_, 0);
v_isSharedCheck_1411_ = !lean_is_exclusive(v___x_1391_);
if (v_isSharedCheck_1411_ == 0)
{
v___x_1406_ = v___x_1391_;
v_isShared_1407_ = v_isSharedCheck_1411_;
goto v_resetjp_1405_;
}
else
{
lean_inc(v_a_1404_);
lean_dec(v___x_1391_);
v___x_1406_ = lean_box(0);
v_isShared_1407_ = v_isSharedCheck_1411_;
goto v_resetjp_1405_;
}
v_resetjp_1405_:
{
lean_object* v___x_1409_; 
if (v_isShared_1407_ == 0)
{
v___x_1409_ = v___x_1406_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1410_; 
v_reuseFailAlloc_1410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1410_, 0, v_a_1404_);
v___x_1409_ = v_reuseFailAlloc_1410_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
return v___x_1409_;
}
}
}
}
v___jp_1412_:
{
uint8_t v___x_1413_; 
v___x_1413_ = l_Lean_Expr_isHEq(v_a_1382_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; 
lean_inc(v_a_1382_);
v___x_1414_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1382_, v___y_1345_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_);
if (lean_ptr_tag(v___x_1414_) == 0)
{
lean_object* v_a_1415_; uint8_t v___x_1416_; 
v_a_1415_ = lean_ctor_get(v___x_1414_, 0);
lean_inc(v_a_1415_);
lean_dec_ref_known(v___x_1414_, 1);
v___x_1416_ = lean_unbox(v_a_1415_);
lean_dec(v_a_1415_);
if (v___x_1416_ == 0)
{
lean_object* v___x_1417_; 
lean_del_object(v___x_1360_);
v___x_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1417_, 0, v_fst_1362_);
lean_ctor_set(v___x_1417_, 1, v_snd_1363_);
v_a_1369_ = v___x_1417_;
goto v___jp_1368_;
}
else
{
lean_object* v_isInterpreted_1418_; lean_object* v___x_1419_; 
v_isInterpreted_1418_ = lean_ctor_get(v_ctx_1339_, 0);
lean_inc_ref(v_isInterpreted_1418_);
lean_inc(v___y_1354_);
lean_inc_ref(v___y_1353_);
lean_inc(v___y_1352_);
lean_inc_ref(v___y_1351_);
lean_inc(v___y_1350_);
lean_inc_ref(v___y_1349_);
lean_inc(v___y_1348_);
lean_inc_ref(v___y_1347_);
lean_inc(v___y_1346_);
lean_inc(v___y_1345_);
lean_inc(v_a_1382_);
v___x_1419_ = lean_apply_12(v_isInterpreted_1418_, v_a_1382_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, lean_box(0));
if (lean_ptr_tag(v___x_1419_) == 0)
{
lean_object* v_a_1420_; uint8_t v___x_1421_; 
v_a_1420_ = lean_ctor_get(v___x_1419_, 0);
lean_inc(v_a_1420_);
lean_dec_ref_known(v___x_1419_, 1);
v___x_1421_ = lean_unbox(v_a_1420_);
lean_dec(v_a_1420_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1422_ = l_Lean_Expr_getAppFn(v_a_1382_);
lean_inc_ref(v___x_1422_);
v___x_1423_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1422_, v___y_1353_, v___y_1354_);
if (lean_ptr_tag(v___x_1423_) == 0)
{
lean_object* v_a_1424_; uint8_t v___x_1425_; 
v_a_1424_ = lean_ctor_get(v___x_1423_, 0);
lean_inc(v_a_1424_);
lean_dec_ref_known(v___x_1423_, 1);
v___x_1425_ = lean_unbox(v_a_1424_);
lean_dec(v_a_1424_);
if (v___x_1425_ == 0)
{
uint8_t v___x_1426_; 
v___x_1426_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1422_);
if (v___x_1426_ == 0)
{
lean_object* v___x_1427_; uint8_t v___x_1428_; 
lean_del_object(v___x_1360_);
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = l_Lean_Expr_isApp(v_a_1382_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; 
v___x_1429_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1384_ = v___x_1422_;
v___y_1385_ = v___x_1427_;
v___y_1386_ = v___x_1429_;
goto v___jp_1383_;
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = l_Lean_Expr_getAppNumArgs(v_a_1382_);
v___x_1431_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1430_, v_a_1382_);
lean_dec(v___x_1430_);
v___y_1384_ = v___x_1422_;
v___y_1385_ = v___x_1427_;
v___y_1386_ = v___x_1431_;
goto v___jp_1383_;
}
}
else
{
lean_dec_ref(v___x_1422_);
goto v___jp_1376_;
}
}
else
{
lean_dec_ref(v___x_1422_);
goto v___jp_1376_;
}
}
else
{
lean_object* v_a_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1439_; 
lean_dec_ref(v___x_1422_);
lean_del_object(v___x_1365_);
lean_dec(v_snd_1363_);
lean_dec(v_fst_1362_);
lean_del_object(v___x_1360_);
lean_dec_ref(v_ctx_1339_);
v_a_1432_ = lean_ctor_get(v___x_1423_, 0);
v_isSharedCheck_1439_ = !lean_is_exclusive(v___x_1423_);
if (v_isSharedCheck_1439_ == 0)
{
v___x_1434_ = v___x_1423_;
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_a_1432_);
lean_dec(v___x_1423_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1437_; 
if (v_isShared_1435_ == 0)
{
v___x_1437_ = v___x_1434_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v_a_1432_);
v___x_1437_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
return v___x_1437_;
}
}
}
}
else
{
lean_object* v___x_1440_; 
lean_del_object(v___x_1360_);
v___x_1440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1440_, 0, v_fst_1362_);
lean_ctor_set(v___x_1440_, 1, v_snd_1363_);
v_a_1369_ = v___x_1440_;
goto v___jp_1368_;
}
}
else
{
lean_object* v_a_1441_; lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1448_; 
lean_del_object(v___x_1365_);
lean_dec(v_snd_1363_);
lean_dec(v_fst_1362_);
lean_del_object(v___x_1360_);
lean_dec_ref(v_ctx_1339_);
v_a_1441_ = lean_ctor_get(v___x_1419_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1443_ = v___x_1419_;
v_isShared_1444_ = v_isSharedCheck_1448_;
goto v_resetjp_1442_;
}
else
{
lean_inc(v_a_1441_);
lean_dec(v___x_1419_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1448_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v___x_1446_; 
if (v_isShared_1444_ == 0)
{
v___x_1446_ = v___x_1443_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v_a_1441_);
v___x_1446_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
return v___x_1446_;
}
}
}
}
}
else
{
lean_object* v_a_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1456_; 
lean_del_object(v___x_1365_);
lean_dec(v_snd_1363_);
lean_dec(v_fst_1362_);
lean_del_object(v___x_1360_);
lean_dec_ref(v_ctx_1339_);
v_a_1449_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1451_ = v___x_1414_;
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_a_1449_);
lean_dec(v___x_1414_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1454_; 
if (v_isShared_1452_ == 0)
{
v___x_1454_ = v___x_1451_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v_a_1449_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
}
else
{
lean_del_object(v___x_1360_);
goto v___jp_1380_;
}
}
v___jp_1457_:
{
if (v___y_1458_ == 0)
{
lean_del_object(v___x_1360_);
goto v___jp_1380_;
}
else
{
goto v___jp_1412_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26___boxed(lean_object** _args){
lean_object* v_ctx_1464_ = _args[0];
lean_object* v_a_1465_ = _args[1];
lean_object* v_as_1466_ = _args[2];
lean_object* v_sz_1467_ = _args[3];
lean_object* v_i_1468_ = _args[4];
lean_object* v_b_1469_ = _args[5];
lean_object* v___y_1470_ = _args[6];
lean_object* v___y_1471_ = _args[7];
lean_object* v___y_1472_ = _args[8];
lean_object* v___y_1473_ = _args[9];
lean_object* v___y_1474_ = _args[10];
lean_object* v___y_1475_ = _args[11];
lean_object* v___y_1476_ = _args[12];
lean_object* v___y_1477_ = _args[13];
lean_object* v___y_1478_ = _args[14];
lean_object* v___y_1479_ = _args[15];
lean_object* v___y_1480_ = _args[16];
_start:
{
uint8_t v_a_129449__boxed_1481_; size_t v_sz_boxed_1482_; size_t v_i_boxed_1483_; lean_object* v_res_1484_; 
v_a_129449__boxed_1481_ = lean_unbox(v_a_1465_);
v_sz_boxed_1482_ = lean_unbox_usize(v_sz_1467_);
lean_dec(v_sz_1467_);
v_i_boxed_1483_ = lean_unbox_usize(v_i_1468_);
lean_dec(v_i_1468_);
v_res_1484_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(v_ctx_1464_, v_a_129449__boxed_1481_, v_as_1466_, v_sz_boxed_1482_, v_i_boxed_1483_, v_b_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
lean_dec(v___y_1477_);
lean_dec_ref(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec_ref(v_as_1466_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(lean_object* v_ctx_1485_, uint8_t v_a_1486_, lean_object* v_as_1487_, size_t v_sz_1488_, size_t v_i_1489_, lean_object* v_b_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_){
_start:
{
uint8_t v___x_1502_; 
v___x_1502_ = lean_usize_dec_lt(v_i_1489_, v_sz_1488_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; 
lean_dec_ref(v_ctx_1485_);
v___x_1503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1503_, 0, v_b_1490_);
return v___x_1503_;
}
else
{
lean_object* v_snd_1504_; lean_object* v___x_1506_; uint8_t v_isShared_1507_; uint8_t v_isSharedCheck_1608_; 
v_snd_1504_ = lean_ctor_get(v_b_1490_, 1);
v_isSharedCheck_1608_ = !lean_is_exclusive(v_b_1490_);
if (v_isSharedCheck_1608_ == 0)
{
lean_object* v_unused_1609_; 
v_unused_1609_ = lean_ctor_get(v_b_1490_, 0);
lean_dec(v_unused_1609_);
v___x_1506_ = v_b_1490_;
v_isShared_1507_ = v_isSharedCheck_1608_;
goto v_resetjp_1505_;
}
else
{
lean_inc(v_snd_1504_);
lean_dec(v_b_1490_);
v___x_1506_ = lean_box(0);
v_isShared_1507_ = v_isSharedCheck_1608_;
goto v_resetjp_1505_;
}
v_resetjp_1505_:
{
lean_object* v_fst_1508_; lean_object* v_snd_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1607_; 
v_fst_1508_ = lean_ctor_get(v_snd_1504_, 0);
v_snd_1509_ = lean_ctor_get(v_snd_1504_, 1);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_snd_1504_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1511_ = v_snd_1504_;
v_isShared_1512_ = v_isSharedCheck_1607_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_snd_1509_);
lean_inc(v_fst_1508_);
lean_dec(v_snd_1504_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1607_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1513_; lean_object* v_a_1515_; lean_object* v_a_1528_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; uint8_t v___y_1604_; uint8_t v___x_1605_; 
v___x_1513_ = lean_box(0);
v_a_1528_ = lean_array_uget_borrowed(v_as_1487_, v_i_1489_);
v___x_1605_ = l_Lean_Expr_isApp(v_a_1528_);
if (v___x_1605_ == 0)
{
v___y_1604_ = v_a_1486_;
goto v___jp_1603_;
}
else
{
uint8_t v___x_1606_; 
v___x_1606_ = l_Lean_Expr_isEq(v_a_1528_);
if (v___x_1606_ == 0)
{
goto v___jp_1558_;
}
else
{
v___y_1604_ = v_a_1486_;
goto v___jp_1603_;
}
}
v___jp_1514_:
{
lean_object* v___x_1517_; 
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 1, v_a_1515_);
lean_ctor_set(v___x_1511_, 0, v___x_1513_);
v___x_1517_ = v___x_1511_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___x_1513_);
lean_ctor_set(v_reuseFailAlloc_1521_, 1, v_a_1515_);
v___x_1517_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
size_t v___x_1518_; size_t v___x_1519_; lean_object* v___x_1520_; 
v___x_1518_ = ((size_t)1ULL);
v___x_1519_ = lean_usize_add(v_i_1489_, v___x_1518_);
v___x_1520_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(v_ctx_1485_, v_a_1486_, v_as_1487_, v_sz_1488_, v___x_1519_, v___x_1517_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
return v___x_1520_;
}
}
v___jp_1522_:
{
lean_object* v___x_1524_; 
if (v_isShared_1507_ == 0)
{
lean_ctor_set(v___x_1506_, 1, v_snd_1509_);
lean_ctor_set(v___x_1506_, 0, v_fst_1508_);
v___x_1524_ = v___x_1506_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_fst_1508_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v_snd_1509_);
v___x_1524_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
v_a_1515_ = v___x_1524_;
goto v___jp_1514_;
}
}
v___jp_1526_:
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1527_, 0, v_fst_1508_);
lean_ctor_set(v___x_1527_, 1, v_snd_1509_);
v_a_1515_ = v___x_1527_;
goto v___jp_1514_;
}
v___jp_1529_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; size_t v_sz_1535_; size_t v___x_1536_; lean_object* v___x_1537_; 
v___x_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1533_, 0, v_snd_1509_);
lean_ctor_set(v___x_1533_, 1, v___y_1530_);
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v_fst_1508_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
v_sz_1535_ = lean_array_size(v___y_1532_);
v___x_1536_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1485_);
lean_inc(v_a_1528_);
v___x_1537_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1528_, v_ctx_1485_, v___y_1531_, v___y_1532_, v_sz_1535_, v___x_1536_, v___x_1534_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
lean_dec_ref(v___y_1532_);
if (lean_ptr_tag(v___x_1537_) == 0)
{
lean_object* v_a_1538_; lean_object* v_snd_1539_; lean_object* v_fst_1540_; lean_object* v_fst_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1548_; 
v_a_1538_ = lean_ctor_get(v___x_1537_, 0);
lean_inc(v_a_1538_);
lean_dec_ref_known(v___x_1537_, 1);
v_snd_1539_ = lean_ctor_get(v_a_1538_, 1);
lean_inc(v_snd_1539_);
v_fst_1540_ = lean_ctor_get(v_a_1538_, 0);
lean_inc(v_fst_1540_);
lean_dec(v_a_1538_);
v_fst_1541_ = lean_ctor_get(v_snd_1539_, 0);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_snd_1539_);
if (v_isSharedCheck_1548_ == 0)
{
lean_object* v_unused_1549_; 
v_unused_1549_ = lean_ctor_get(v_snd_1539_, 1);
lean_dec(v_unused_1549_);
v___x_1543_ = v_snd_1539_;
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_fst_1541_);
lean_dec(v_snd_1539_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v___x_1546_; 
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 1, v_fst_1541_);
lean_ctor_set(v___x_1543_, 0, v_fst_1540_);
v___x_1546_ = v___x_1543_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_fst_1540_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v_fst_1541_);
v___x_1546_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
v_a_1515_ = v___x_1546_;
goto v___jp_1514_;
}
}
}
else
{
lean_object* v_a_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1557_; 
lean_del_object(v___x_1511_);
lean_dec_ref(v_ctx_1485_);
v_a_1550_ = lean_ctor_get(v___x_1537_, 0);
v_isSharedCheck_1557_ = !lean_is_exclusive(v___x_1537_);
if (v_isSharedCheck_1557_ == 0)
{
v___x_1552_ = v___x_1537_;
v_isShared_1553_ = v_isSharedCheck_1557_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_a_1550_);
lean_dec(v___x_1537_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1557_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v___x_1555_; 
if (v_isShared_1553_ == 0)
{
v___x_1555_ = v___x_1552_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_a_1550_);
v___x_1555_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
return v___x_1555_;
}
}
}
}
v___jp_1558_:
{
uint8_t v___x_1559_; 
v___x_1559_ = l_Lean_Expr_isHEq(v_a_1528_);
if (v___x_1559_ == 0)
{
lean_object* v___x_1560_; 
lean_inc(v_a_1528_);
v___x_1560_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1528_, v___y_1491_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
if (lean_ptr_tag(v___x_1560_) == 0)
{
lean_object* v_a_1561_; uint8_t v___x_1562_; 
v_a_1561_ = lean_ctor_get(v___x_1560_, 0);
lean_inc(v_a_1561_);
lean_dec_ref_known(v___x_1560_, 1);
v___x_1562_ = lean_unbox(v_a_1561_);
lean_dec(v_a_1561_);
if (v___x_1562_ == 0)
{
lean_object* v___x_1563_; 
lean_del_object(v___x_1506_);
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v_fst_1508_);
lean_ctor_set(v___x_1563_, 1, v_snd_1509_);
v_a_1515_ = v___x_1563_;
goto v___jp_1514_;
}
else
{
lean_object* v_isInterpreted_1564_; lean_object* v___x_1565_; 
v_isInterpreted_1564_ = lean_ctor_get(v_ctx_1485_, 0);
lean_inc_ref(v_isInterpreted_1564_);
lean_inc(v___y_1500_);
lean_inc_ref(v___y_1499_);
lean_inc(v___y_1498_);
lean_inc_ref(v___y_1497_);
lean_inc(v___y_1496_);
lean_inc_ref(v___y_1495_);
lean_inc(v___y_1494_);
lean_inc_ref(v___y_1493_);
lean_inc(v___y_1492_);
lean_inc(v___y_1491_);
lean_inc(v_a_1528_);
v___x_1565_ = lean_apply_12(v_isInterpreted_1564_, v_a_1528_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, lean_box(0));
if (lean_ptr_tag(v___x_1565_) == 0)
{
lean_object* v_a_1566_; uint8_t v___x_1567_; 
v_a_1566_ = lean_ctor_get(v___x_1565_, 0);
lean_inc(v_a_1566_);
lean_dec_ref_known(v___x_1565_, 1);
v___x_1567_ = lean_unbox(v_a_1566_);
lean_dec(v_a_1566_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = l_Lean_Expr_getAppFn(v_a_1528_);
lean_inc_ref(v___x_1568_);
v___x_1569_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1568_, v___y_1499_, v___y_1500_);
if (lean_ptr_tag(v___x_1569_) == 0)
{
lean_object* v_a_1570_; uint8_t v___x_1571_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_a_1570_);
lean_dec_ref_known(v___x_1569_, 1);
v___x_1571_ = lean_unbox(v_a_1570_);
lean_dec(v_a_1570_);
if (v___x_1571_ == 0)
{
uint8_t v___x_1572_; 
v___x_1572_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1568_);
if (v___x_1572_ == 0)
{
lean_object* v___x_1573_; uint8_t v___x_1574_; 
lean_del_object(v___x_1506_);
v___x_1573_ = lean_unsigned_to_nat(0u);
v___x_1574_ = l_Lean_Expr_isApp(v_a_1528_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; 
v___x_1575_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1530_ = v___x_1573_;
v___y_1531_ = v___x_1568_;
v___y_1532_ = v___x_1575_;
goto v___jp_1529_;
}
else
{
lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1576_ = l_Lean_Expr_getAppNumArgs(v_a_1528_);
v___x_1577_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1576_, v_a_1528_);
lean_dec(v___x_1576_);
v___y_1530_ = v___x_1573_;
v___y_1531_ = v___x_1568_;
v___y_1532_ = v___x_1577_;
goto v___jp_1529_;
}
}
else
{
lean_dec_ref(v___x_1568_);
goto v___jp_1522_;
}
}
else
{
lean_dec_ref(v___x_1568_);
goto v___jp_1522_;
}
}
else
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1585_; 
lean_dec_ref(v___x_1568_);
lean_del_object(v___x_1511_);
lean_dec(v_snd_1509_);
lean_dec(v_fst_1508_);
lean_del_object(v___x_1506_);
lean_dec_ref(v_ctx_1485_);
v_a_1578_ = lean_ctor_get(v___x_1569_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1580_ = v___x_1569_;
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1569_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1583_; 
if (v_isShared_1581_ == 0)
{
v___x_1583_ = v___x_1580_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_a_1578_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
}
}
else
{
lean_object* v___x_1586_; 
lean_del_object(v___x_1506_);
v___x_1586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1586_, 0, v_fst_1508_);
lean_ctor_set(v___x_1586_, 1, v_snd_1509_);
v_a_1515_ = v___x_1586_;
goto v___jp_1514_;
}
}
else
{
lean_object* v_a_1587_; lean_object* v___x_1589_; uint8_t v_isShared_1590_; uint8_t v_isSharedCheck_1594_; 
lean_del_object(v___x_1511_);
lean_dec(v_snd_1509_);
lean_dec(v_fst_1508_);
lean_del_object(v___x_1506_);
lean_dec_ref(v_ctx_1485_);
v_a_1587_ = lean_ctor_get(v___x_1565_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v___x_1565_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1589_ = v___x_1565_;
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
else
{
lean_inc(v_a_1587_);
lean_dec(v___x_1565_);
v___x_1589_ = lean_box(0);
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
v_resetjp_1588_:
{
lean_object* v___x_1592_; 
if (v_isShared_1590_ == 0)
{
v___x_1592_ = v___x_1589_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_a_1587_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
return v___x_1592_;
}
}
}
}
}
else
{
lean_object* v_a_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1602_; 
lean_del_object(v___x_1511_);
lean_dec(v_snd_1509_);
lean_dec(v_fst_1508_);
lean_del_object(v___x_1506_);
lean_dec_ref(v_ctx_1485_);
v_a_1595_ = lean_ctor_get(v___x_1560_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1560_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1597_ = v___x_1560_;
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_a_1595_);
lean_dec(v___x_1560_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1600_; 
if (v_isShared_1598_ == 0)
{
v___x_1600_ = v___x_1597_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_a_1595_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
return v___x_1600_;
}
}
}
}
else
{
lean_del_object(v___x_1506_);
goto v___jp_1526_;
}
}
v___jp_1603_:
{
if (v___y_1604_ == 0)
{
lean_del_object(v___x_1506_);
goto v___jp_1526_;
}
else
{
goto v___jp_1558_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18___boxed(lean_object** _args){
lean_object* v_ctx_1610_ = _args[0];
lean_object* v_a_1611_ = _args[1];
lean_object* v_as_1612_ = _args[2];
lean_object* v_sz_1613_ = _args[3];
lean_object* v_i_1614_ = _args[4];
lean_object* v_b_1615_ = _args[5];
lean_object* v___y_1616_ = _args[6];
lean_object* v___y_1617_ = _args[7];
lean_object* v___y_1618_ = _args[8];
lean_object* v___y_1619_ = _args[9];
lean_object* v___y_1620_ = _args[10];
lean_object* v___y_1621_ = _args[11];
lean_object* v___y_1622_ = _args[12];
lean_object* v___y_1623_ = _args[13];
lean_object* v___y_1624_ = _args[14];
lean_object* v___y_1625_ = _args[15];
lean_object* v___y_1626_ = _args[16];
_start:
{
uint8_t v_a_129685__boxed_1627_; size_t v_sz_boxed_1628_; size_t v_i_boxed_1629_; lean_object* v_res_1630_; 
v_a_129685__boxed_1627_ = lean_unbox(v_a_1611_);
v_sz_boxed_1628_ = lean_unbox_usize(v_sz_1613_);
lean_dec(v_sz_1613_);
v_i_boxed_1629_ = lean_unbox_usize(v_i_1614_);
lean_dec(v_i_1614_);
v_res_1630_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(v_ctx_1610_, v_a_129685__boxed_1627_, v_as_1612_, v_sz_boxed_1628_, v_i_boxed_1629_, v_b_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec(v___y_1623_);
lean_dec_ref(v___y_1622_);
lean_dec(v___y_1621_);
lean_dec_ref(v___y_1620_);
lean_dec(v___y_1619_);
lean_dec_ref(v___y_1618_);
lean_dec(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec_ref(v_as_1612_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(lean_object* v_init_1631_, lean_object* v_ctx_1632_, uint8_t v_a_1633_, lean_object* v_n_1634_, lean_object* v_b_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_){
_start:
{
if (lean_ptr_tag(v_n_1634_) == 0)
{
lean_object* v_cs_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; size_t v_sz_1650_; size_t v___x_1651_; lean_object* v___x_1652_; 
v_cs_1647_ = lean_ctor_get(v_n_1634_, 0);
v___x_1648_ = lean_box(0);
v___x_1649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
lean_ctor_set(v___x_1649_, 1, v_b_1635_);
v_sz_1650_ = lean_array_size(v_cs_1647_);
v___x_1651_ = ((size_t)0ULL);
v___x_1652_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(v_init_1631_, v_ctx_1632_, v_a_1633_, v_cs_1647_, v_sz_1650_, v___x_1651_, v___x_1649_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
if (lean_ptr_tag(v___x_1652_) == 0)
{
lean_object* v_a_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1667_; 
v_a_1653_ = lean_ctor_get(v___x_1652_, 0);
v_isSharedCheck_1667_ = !lean_is_exclusive(v___x_1652_);
if (v_isSharedCheck_1667_ == 0)
{
v___x_1655_ = v___x_1652_;
v_isShared_1656_ = v_isSharedCheck_1667_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_a_1653_);
lean_dec(v___x_1652_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1667_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v_fst_1657_; 
v_fst_1657_ = lean_ctor_get(v_a_1653_, 0);
if (!lean_is_scalar(v_fst_1657_))
{
lean_object* v_val_1663_; lean_object* v___x_1665_; 
lean_inc_ref(v_fst_1657_);
lean_dec(v_a_1653_);
v_val_1663_ = lean_ctor_get(v_fst_1657_, 0);
lean_inc(v_val_1663_);
lean_dec_ref_known(v_fst_1657_, 1);
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 0, v_val_1663_);
v___x_1665_ = v___x_1655_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_val_1663_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
else
{
lean_object* v_snd_1658_; lean_object* v___x_1659_; lean_object* v___x_1661_; 
v_snd_1658_ = lean_ctor_get(v_a_1653_, 1);
lean_inc(v_snd_1658_);
lean_dec(v_a_1653_);
v___x_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1659_, 0, v_snd_1658_);
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 0, v___x_1659_);
v___x_1661_ = v___x_1655_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1659_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
}
else
{
lean_object* v_a_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1675_; 
v_a_1668_ = lean_ctor_get(v___x_1652_, 0);
v_isSharedCheck_1675_ = !lean_is_exclusive(v___x_1652_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1670_ = v___x_1652_;
v_isShared_1671_ = v_isSharedCheck_1675_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_a_1668_);
lean_dec(v___x_1652_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1675_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
lean_object* v___x_1673_; 
if (v_isShared_1671_ == 0)
{
v___x_1673_ = v___x_1670_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v_a_1668_);
v___x_1673_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
return v___x_1673_;
}
}
}
}
else
{
lean_object* v_vs_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; size_t v_sz_1679_; size_t v___x_1680_; lean_object* v___x_1681_; 
v_vs_1676_ = lean_ctor_get(v_n_1634_, 0);
v___x_1677_ = lean_box(0);
v___x_1678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
lean_ctor_set(v___x_1678_, 1, v_b_1635_);
v_sz_1679_ = lean_array_size(v_vs_1676_);
v___x_1680_ = ((size_t)0ULL);
v___x_1681_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(v_ctx_1632_, v_a_1633_, v_vs_1676_, v_sz_1679_, v___x_1680_, v___x_1678_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
if (lean_ptr_tag(v___x_1681_) == 0)
{
lean_object* v_a_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1696_; 
v_a_1682_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1684_ = v___x_1681_;
v_isShared_1685_ = v_isSharedCheck_1696_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_a_1682_);
lean_dec(v___x_1681_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1696_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v_fst_1686_; 
v_fst_1686_ = lean_ctor_get(v_a_1682_, 0);
if (!lean_is_scalar(v_fst_1686_))
{
lean_object* v_val_1692_; lean_object* v___x_1694_; 
lean_inc_ref(v_fst_1686_);
lean_dec(v_a_1682_);
v_val_1692_ = lean_ctor_get(v_fst_1686_, 0);
lean_inc(v_val_1692_);
lean_dec_ref_known(v_fst_1686_, 1);
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 0, v_val_1692_);
v___x_1694_ = v___x_1684_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_val_1692_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
else
{
lean_object* v_snd_1687_; lean_object* v___x_1688_; lean_object* v___x_1690_; 
v_snd_1687_ = lean_ctor_get(v_a_1682_, 1);
lean_inc(v_snd_1687_);
lean_dec(v_a_1682_);
v___x_1688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1688_, 0, v_snd_1687_);
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 0, v___x_1688_);
v___x_1690_ = v___x_1684_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v___x_1688_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
}
}
else
{
lean_object* v_a_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1704_; 
v_a_1697_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1699_ = v___x_1681_;
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_a_1697_);
lean_dec(v___x_1681_);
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
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_a_1697_);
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
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(lean_object* v_init_1705_, lean_object* v_ctx_1706_, uint8_t v_a_1707_, lean_object* v_as_1708_, size_t v_sz_1709_, size_t v_i_1710_, lean_object* v_b_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
uint8_t v___x_1723_; 
v___x_1723_ = lean_usize_dec_lt(v_i_1710_, v_sz_1709_);
if (v___x_1723_ == 0)
{
lean_object* v___x_1724_; 
lean_dec_ref(v_ctx_1706_);
v___x_1724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1724_, 0, v_b_1711_);
return v___x_1724_;
}
else
{
lean_object* v_snd_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1759_; 
v_snd_1725_ = lean_ctor_get(v_b_1711_, 1);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_b_1711_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; 
v_unused_1760_ = lean_ctor_get(v_b_1711_, 0);
lean_dec(v_unused_1760_);
v___x_1727_ = v_b_1711_;
v_isShared_1728_ = v_isSharedCheck_1759_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_snd_1725_);
lean_dec(v_b_1711_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1759_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1729_; lean_object* v_a_1730_; lean_object* v___x_1731_; 
v___x_1729_ = lean_box(0);
v_a_1730_ = lean_array_uget_borrowed(v_as_1708_, v_i_1710_);
lean_inc(v_snd_1725_);
lean_inc_ref(v_ctx_1706_);
v___x_1731_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1705_, v_ctx_1706_, v_a_1707_, v_a_1730_, v_snd_1725_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_);
if (lean_ptr_tag(v___x_1731_) == 0)
{
lean_object* v_a_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1750_; 
v_a_1732_ = lean_ctor_get(v___x_1731_, 0);
v_isSharedCheck_1750_ = !lean_is_exclusive(v___x_1731_);
if (v_isSharedCheck_1750_ == 0)
{
v___x_1734_ = v___x_1731_;
v_isShared_1735_ = v_isSharedCheck_1750_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_a_1732_);
lean_dec(v___x_1731_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1750_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
if (lean_obj_tag(v_a_1732_) == 0)
{
lean_object* v___x_1736_; lean_object* v___x_1738_; 
lean_dec_ref(v_ctx_1706_);
v___x_1736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1736_, 0, v_a_1732_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 0, v___x_1736_);
v___x_1738_ = v___x_1727_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v___x_1736_);
lean_ctor_set(v_reuseFailAlloc_1742_, 1, v_snd_1725_);
v___x_1738_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
lean_object* v___x_1740_; 
if (v_isShared_1735_ == 0)
{
lean_ctor_set(v___x_1734_, 0, v___x_1738_);
v___x_1740_ = v___x_1734_;
goto v_reusejp_1739_;
}
else
{
lean_object* v_reuseFailAlloc_1741_; 
v_reuseFailAlloc_1741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1741_, 0, v___x_1738_);
v___x_1740_ = v_reuseFailAlloc_1741_;
goto v_reusejp_1739_;
}
v_reusejp_1739_:
{
return v___x_1740_;
}
}
}
else
{
lean_object* v_a_1743_; lean_object* v___x_1745_; 
lean_del_object(v___x_1734_);
lean_dec(v_snd_1725_);
v_a_1743_ = lean_ctor_get(v_a_1732_, 0);
lean_inc(v_a_1743_);
lean_dec_ref_known(v_a_1732_, 1);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 1, v_a_1743_);
lean_ctor_set(v___x_1727_, 0, v___x_1729_);
v___x_1745_ = v___x_1727_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v___x_1729_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v_a_1743_);
v___x_1745_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
size_t v___x_1746_; size_t v___x_1747_; 
v___x_1746_ = ((size_t)1ULL);
v___x_1747_ = lean_usize_add(v_i_1710_, v___x_1746_);
v_i_1710_ = v___x_1747_;
v_b_1711_ = v___x_1745_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1758_; 
lean_del_object(v___x_1727_);
lean_dec(v_snd_1725_);
lean_dec_ref(v_ctx_1706_);
v_a_1751_ = lean_ctor_get(v___x_1731_, 0);
v_isSharedCheck_1758_ = !lean_is_exclusive(v___x_1731_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1753_ = v___x_1731_;
v_isShared_1754_ = v_isSharedCheck_1758_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_a_1751_);
lean_dec(v___x_1731_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1758_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1756_; 
if (v_isShared_1754_ == 0)
{
v___x_1756_ = v___x_1753_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v_a_1751_);
v___x_1756_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
return v___x_1756_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17___boxed(lean_object** _args){
lean_object* v_init_1761_ = _args[0];
lean_object* v_ctx_1762_ = _args[1];
lean_object* v_a_1763_ = _args[2];
lean_object* v_as_1764_ = _args[3];
lean_object* v_sz_1765_ = _args[4];
lean_object* v_i_1766_ = _args[5];
lean_object* v_b_1767_ = _args[6];
lean_object* v___y_1768_ = _args[7];
lean_object* v___y_1769_ = _args[8];
lean_object* v___y_1770_ = _args[9];
lean_object* v___y_1771_ = _args[10];
lean_object* v___y_1772_ = _args[11];
lean_object* v___y_1773_ = _args[12];
lean_object* v___y_1774_ = _args[13];
lean_object* v___y_1775_ = _args[14];
lean_object* v___y_1776_ = _args[15];
lean_object* v___y_1777_ = _args[16];
lean_object* v___y_1778_ = _args[17];
_start:
{
uint8_t v_a_129919__boxed_1779_; size_t v_sz_boxed_1780_; size_t v_i_boxed_1781_; lean_object* v_res_1782_; 
v_a_129919__boxed_1779_ = lean_unbox(v_a_1763_);
v_sz_boxed_1780_ = lean_unbox_usize(v_sz_1765_);
lean_dec(v_sz_1765_);
v_i_boxed_1781_ = lean_unbox_usize(v_i_1766_);
lean_dec(v_i_1766_);
v_res_1782_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(v_init_1761_, v_ctx_1762_, v_a_129919__boxed_1779_, v_as_1764_, v_sz_boxed_1780_, v_i_boxed_1781_, v_b_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v_as_1764_);
lean_dec_ref(v_init_1761_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14___boxed(lean_object* v_init_1783_, lean_object* v_ctx_1784_, lean_object* v_a_1785_, lean_object* v_n_1786_, lean_object* v_b_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
uint8_t v_a_129947__boxed_1799_; lean_object* v_res_1800_; 
v_a_129947__boxed_1799_ = lean_unbox(v_a_1785_);
v_res_1800_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1783_, v_ctx_1784_, v_a_129947__boxed_1799_, v_n_1786_, v_b_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec_ref(v___y_1794_);
lean_dec(v___y_1793_);
lean_dec_ref(v___y_1792_);
lean_dec(v___y_1791_);
lean_dec_ref(v___y_1790_);
lean_dec(v___y_1789_);
lean_dec(v___y_1788_);
lean_dec_ref(v_n_1786_);
lean_dec_ref(v_init_1783_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(lean_object* v_ctx_1801_, uint8_t v_a_1802_, lean_object* v_t_1803_, lean_object* v_init_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_){
_start:
{
lean_object* v_root_1816_; lean_object* v_tail_1817_; lean_object* v___x_1818_; 
v_root_1816_ = lean_ctor_get(v_t_1803_, 0);
v_tail_1817_ = lean_ctor_get(v_t_1803_, 1);
lean_inc_ref(v_ctx_1801_);
lean_inc_ref(v_init_1804_);
v___x_1818_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1804_, v_ctx_1801_, v_a_1802_, v_root_1816_, v_init_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_);
lean_dec_ref(v_init_1804_);
if (lean_ptr_tag(v___x_1818_) == 0)
{
lean_object* v_a_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1855_; 
v_a_1819_ = lean_ctor_get(v___x_1818_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1821_ = v___x_1818_;
v_isShared_1822_ = v_isSharedCheck_1855_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_a_1819_);
lean_dec(v___x_1818_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1855_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
if (lean_obj_tag(v_a_1819_) == 0)
{
lean_object* v_a_1823_; lean_object* v___x_1825_; 
lean_dec_ref(v_ctx_1801_);
v_a_1823_ = lean_ctor_get(v_a_1819_, 0);
lean_inc(v_a_1823_);
lean_dec_ref_known(v_a_1819_, 1);
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 0, v_a_1823_);
v___x_1825_ = v___x_1821_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_a_1823_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
else
{
lean_object* v_a_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; size_t v_sz_1830_; size_t v___x_1831_; lean_object* v___x_1832_; 
lean_del_object(v___x_1821_);
v_a_1827_ = lean_ctor_get(v_a_1819_, 0);
lean_inc(v_a_1827_);
lean_dec_ref_known(v_a_1819_, 1);
v___x_1828_ = lean_box(0);
v___x_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1828_);
lean_ctor_set(v___x_1829_, 1, v_a_1827_);
v_sz_1830_ = lean_array_size(v_tail_1817_);
v___x_1831_ = ((size_t)0ULL);
v___x_1832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(v_ctx_1801_, v_a_1802_, v_tail_1817_, v_sz_1830_, v___x_1831_, v___x_1829_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_);
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v_a_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1846_; 
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1846_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1835_ = v___x_1832_;
v_isShared_1836_ = v_isSharedCheck_1846_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_a_1833_);
lean_dec(v___x_1832_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1846_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v_fst_1837_; 
v_fst_1837_ = lean_ctor_get(v_a_1833_, 0);
if (!lean_is_scalar(v_fst_1837_))
{
lean_object* v_val_1842_; lean_object* v___x_1844_; 
lean_inc_ref(v_fst_1837_);
lean_dec(v_a_1833_);
v_val_1842_ = lean_ctor_get(v_fst_1837_, 0);
lean_inc(v_val_1842_);
lean_dec_ref_known(v_fst_1837_, 1);
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 0, v_val_1842_);
v___x_1844_ = v___x_1835_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_val_1842_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
return v___x_1844_;
}
}
else
{
lean_object* v_snd_1838_; lean_object* v___x_1840_; 
v_snd_1838_ = lean_ctor_get(v_a_1833_, 1);
lean_inc(v_snd_1838_);
lean_dec(v_a_1833_);
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 0, v_snd_1838_);
v___x_1840_ = v___x_1835_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v_snd_1838_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
}
}
}
}
else
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
v_a_1847_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1832_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1832_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_a_1847_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
return v___x_1852_;
}
}
}
}
}
}
else
{
lean_object* v_a_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1863_; 
lean_dec_ref(v_ctx_1801_);
v_a_1856_ = lean_ctor_get(v___x_1818_, 0);
v_isSharedCheck_1863_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_1863_ == 0)
{
v___x_1858_ = v___x_1818_;
v_isShared_1859_ = v_isSharedCheck_1863_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_a_1856_);
lean_dec(v___x_1818_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1863_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
lean_object* v___x_1861_; 
if (v_isShared_1859_ == 0)
{
v___x_1861_ = v___x_1858_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v_a_1856_);
v___x_1861_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
return v___x_1861_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7___boxed(lean_object* v_ctx_1864_, lean_object* v_a_1865_, lean_object* v_t_1866_, lean_object* v_init_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_){
_start:
{
uint8_t v_a_130168__boxed_1879_; lean_object* v_res_1880_; 
v_a_130168__boxed_1879_ = lean_unbox(v_a_1865_);
v_res_1880_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(v_ctx_1864_, v_a_130168__boxed_1879_, v_t_1866_, v_init_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_);
lean_dec(v___y_1877_);
lean_dec_ref(v___y_1876_);
lean_dec(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec_ref(v_t_1866_);
return v_res_1880_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1(void){
_start:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1884_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0));
v___x_1885_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5));
v___x_1886_ = l_Lean_Name_append(v___x_1885_, v___x_1884_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(lean_object* v_as_1887_, size_t v_i_1888_, size_t v_stop_1889_, lean_object* v_b_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_){
_start:
{
lean_object* v_a_1903_; uint8_t v___x_1907_; 
v___x_1907_ = lean_usize_dec_eq(v_i_1888_, v_stop_1889_);
if (v___x_1907_ == 0)
{
lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___x_1908_ = lean_array_uget_borrowed(v_as_1887_, v_i_1888_);
v___x_1909_ = l_Lean_Meta_Grind_isKnownCaseSplit___redArg(v___x_1908_, v___y_1891_);
if (lean_ptr_tag(v___x_1909_) == 0)
{
lean_object* v_a_1910_; uint8_t v___x_1911_; 
v_a_1910_ = lean_ctor_get(v___x_1909_, 0);
lean_inc(v_a_1910_);
lean_dec_ref_known(v___x_1909_, 1);
v___x_1911_ = lean_unbox(v_a_1910_);
lean_dec(v_a_1910_);
if (v___x_1911_ == 0)
{
if (lean_obj_tag(v___x_1908_) == 2)
{
lean_object* v_a_1912_; lean_object* v_b_1913_; lean_object* v_eq_1914_; lean_object* v___y_1916_; lean_object* v___y_1917_; lean_object* v___y_1918_; lean_object* v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1939_; lean_object* v___y_1940_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v_toCold_1970_; lean_object* v_options_1971_; uint8_t v_hasTrace_1972_; 
v_a_1912_ = lean_ctor_get(v___x_1908_, 0);
v_b_1913_ = lean_ctor_get(v___x_1908_, 1);
v_eq_1914_ = lean_ctor_get(v___x_1908_, 3);
v_toCold_1970_ = lean_ctor_get(v___y_1899_, 0);
v_options_1971_ = lean_ctor_get(v_toCold_1970_, 2);
v_hasTrace_1972_ = lean_ctor_get_uint8(v_options_1971_, sizeof(void*)*1);
if (v_hasTrace_1972_ == 0)
{
v___y_1939_ = v___y_1891_;
v___y_1940_ = v___y_1892_;
v___y_1941_ = v___y_1893_;
v___y_1942_ = v___y_1894_;
v___y_1943_ = v___y_1895_;
v___y_1944_ = v___y_1896_;
v___y_1945_ = v___y_1897_;
v___y_1946_ = v___y_1898_;
v___y_1947_ = v___y_1899_;
v___y_1948_ = v___y_1900_;
goto v___jp_1938_;
}
else
{
lean_object* v_inheritedTraceOptions_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; uint8_t v___x_1976_; 
v_inheritedTraceOptions_1973_ = lean_ctor_get(v_toCold_1970_, 11);
v___x_1974_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0));
v___x_1975_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1);
v___x_1976_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1973_, v_options_1971_, v___x_1975_);
if (v___x_1976_ == 0)
{
v___y_1939_ = v___y_1891_;
v___y_1940_ = v___y_1892_;
v___y_1941_ = v___y_1893_;
v___y_1942_ = v___y_1894_;
v___y_1943_ = v___y_1895_;
v___y_1944_ = v___y_1896_;
v___y_1945_ = v___y_1897_;
v___y_1946_ = v___y_1898_;
v___y_1947_ = v___y_1899_;
v___y_1948_ = v___y_1900_;
goto v___jp_1938_;
}
else
{
lean_object* v___x_1977_; lean_object* v___x_1978_; 
lean_inc_ref(v_eq_1914_);
v___x_1977_ = l_Lean_MessageData_ofExpr(v_eq_1914_);
v___x_1978_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v___x_1974_, v___x_1977_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_);
if (lean_ptr_tag(v___x_1978_) == 0)
{
lean_dec_ref_known(v___x_1978_, 1);
v___y_1939_ = v___y_1891_;
v___y_1940_ = v___y_1892_;
v___y_1941_ = v___y_1893_;
v___y_1942_ = v___y_1894_;
v___y_1943_ = v___y_1895_;
v___y_1944_ = v___y_1896_;
v___y_1945_ = v___y_1897_;
v___y_1946_ = v___y_1898_;
v___y_1947_ = v___y_1899_;
v___y_1948_ = v___y_1900_;
goto v___jp_1938_;
}
else
{
lean_object* v_a_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1986_; 
lean_dec_ref(v_b_1890_);
v_a_1979_ = lean_ctor_get(v___x_1978_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1978_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1981_ = v___x_1978_;
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_a_1979_);
lean_dec(v___x_1978_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1984_; 
if (v_isShared_1982_ == 0)
{
v___x_1984_ = v___x_1981_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v_a_1979_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
}
}
v___jp_1915_:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1927_ = lean_box(0);
lean_inc_ref(v_eq_1914_);
v___x_1928_ = lean_grind_internalize(v_eq_1914_, v___y_1926_, v___x_1927_, v___y_1923_, v___y_1920_, v___y_1922_, v___y_1924_, v___y_1925_, v___y_1917_, v___y_1921_, v___y_1916_, v___y_1919_, v___y_1918_);
if (lean_ptr_tag(v___x_1928_) == 0)
{
lean_object* v___x_1929_; 
lean_dec_ref_known(v___x_1928_, 1);
lean_inc_ref(v___x_1908_);
v___x_1929_ = lean_array_push(v_b_1890_, v___x_1908_);
v_a_1903_ = v___x_1929_;
goto v___jp_1902_;
}
else
{
lean_object* v_a_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1937_; 
lean_dec_ref(v_b_1890_);
v_a_1930_ = lean_ctor_get(v___x_1928_, 0);
v_isSharedCheck_1937_ = !lean_is_exclusive(v___x_1928_);
if (v_isSharedCheck_1937_ == 0)
{
v___x_1932_ = v___x_1928_;
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_a_1930_);
lean_dec(v___x_1928_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v___x_1935_; 
if (v_isShared_1933_ == 0)
{
v___x_1935_ = v___x_1932_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_a_1930_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
return v___x_1935_;
}
}
}
}
v___jp_1938_:
{
lean_object* v___x_1949_; 
v___x_1949_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_1912_, v___y_1939_);
if (lean_ptr_tag(v___x_1949_) == 0)
{
lean_object* v_a_1950_; lean_object* v___x_1951_; 
v_a_1950_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_a_1950_);
lean_dec_ref_known(v___x_1949_, 1);
v___x_1951_ = l_Lean_Meta_Grind_getGeneration___redArg(v_b_1913_, v___y_1939_);
if (lean_ptr_tag(v___x_1951_) == 0)
{
lean_object* v_a_1952_; uint8_t v___x_1953_; 
v_a_1952_ = lean_ctor_get(v___x_1951_, 0);
lean_inc(v_a_1952_);
lean_dec_ref_known(v___x_1951_, 1);
v___x_1953_ = lean_nat_dec_le(v_a_1950_, v_a_1952_);
if (v___x_1953_ == 0)
{
lean_dec(v_a_1952_);
v___y_1916_ = v___y_1946_;
v___y_1917_ = v___y_1944_;
v___y_1918_ = v___y_1948_;
v___y_1919_ = v___y_1947_;
v___y_1920_ = v___y_1940_;
v___y_1921_ = v___y_1945_;
v___y_1922_ = v___y_1941_;
v___y_1923_ = v___y_1939_;
v___y_1924_ = v___y_1942_;
v___y_1925_ = v___y_1943_;
v___y_1926_ = v_a_1950_;
goto v___jp_1915_;
}
else
{
lean_dec(v_a_1950_);
v___y_1916_ = v___y_1946_;
v___y_1917_ = v___y_1944_;
v___y_1918_ = v___y_1948_;
v___y_1919_ = v___y_1947_;
v___y_1920_ = v___y_1940_;
v___y_1921_ = v___y_1945_;
v___y_1922_ = v___y_1941_;
v___y_1923_ = v___y_1939_;
v___y_1924_ = v___y_1942_;
v___y_1925_ = v___y_1943_;
v___y_1926_ = v_a_1952_;
goto v___jp_1915_;
}
}
else
{
lean_object* v_a_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1961_; 
lean_dec(v_a_1950_);
lean_dec_ref(v_b_1890_);
v_a_1954_ = lean_ctor_get(v___x_1951_, 0);
v_isSharedCheck_1961_ = !lean_is_exclusive(v___x_1951_);
if (v_isSharedCheck_1961_ == 0)
{
v___x_1956_ = v___x_1951_;
v_isShared_1957_ = v_isSharedCheck_1961_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_a_1954_);
lean_dec(v___x_1951_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1961_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1959_; 
if (v_isShared_1957_ == 0)
{
v___x_1959_ = v___x_1956_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v_a_1954_);
v___x_1959_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
return v___x_1959_;
}
}
}
}
else
{
lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1969_; 
lean_dec_ref(v_b_1890_);
v_a_1962_ = lean_ctor_get(v___x_1949_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1949_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1964_ = v___x_1949_;
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v___x_1949_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_a_1962_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
return v___x_1967_;
}
}
}
}
}
else
{
v_a_1903_ = v_b_1890_;
goto v___jp_1902_;
}
}
else
{
v_a_1903_ = v_b_1890_;
goto v___jp_1902_;
}
}
else
{
lean_object* v_a_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_1994_; 
lean_dec_ref(v_b_1890_);
v_a_1987_ = lean_ctor_get(v___x_1909_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1909_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1989_ = v___x_1909_;
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_a_1987_);
lean_dec(v___x_1909_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v___x_1992_; 
if (v_isShared_1990_ == 0)
{
v___x_1992_ = v___x_1989_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_a_1987_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
}
else
{
lean_object* v___x_1995_; 
v___x_1995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1995_, 0, v_b_1890_);
return v___x_1995_;
}
v___jp_1902_:
{
size_t v___x_1904_; size_t v___x_1905_; 
v___x_1904_ = ((size_t)1ULL);
v___x_1905_ = lean_usize_add(v_i_1888_, v___x_1904_);
v_i_1888_ = v___x_1905_;
v_b_1890_ = v_a_1903_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___boxed(lean_object* v_as_1996_, lean_object* v_i_1997_, lean_object* v_stop_1998_, lean_object* v_b_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_){
_start:
{
size_t v_i_boxed_2011_; size_t v_stop_boxed_2012_; lean_object* v_res_2013_; 
v_i_boxed_2011_ = lean_unbox_usize(v_i_1997_);
lean_dec(v_i_1997_);
v_stop_boxed_2012_ = lean_unbox_usize(v_stop_1998_);
lean_dec(v_stop_1998_);
v_res_2013_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_1996_, v_i_boxed_2011_, v_stop_boxed_2012_, v_b_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_);
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
lean_dec(v___y_2001_);
lean_dec(v___y_2000_);
lean_dec_ref(v_as_1996_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(lean_object* v_as_2016_, lean_object* v_start_2017_, lean_object* v_stop_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_){
_start:
{
lean_object* v___x_2030_; uint8_t v___x_2031_; 
v___x_2030_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0));
v___x_2031_ = lean_nat_dec_lt(v_start_2017_, v_stop_2018_);
if (v___x_2031_ == 0)
{
lean_object* v___x_2032_; 
v___x_2032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2030_);
return v___x_2032_;
}
else
{
lean_object* v___x_2033_; uint8_t v___x_2034_; 
v___x_2033_ = lean_array_get_size(v_as_2016_);
v___x_2034_ = lean_nat_dec_le(v_stop_2018_, v___x_2033_);
if (v___x_2034_ == 0)
{
uint8_t v___x_2035_; 
v___x_2035_ = lean_nat_dec_lt(v_start_2017_, v___x_2033_);
if (v___x_2035_ == 0)
{
lean_object* v___x_2036_; 
v___x_2036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2030_);
return v___x_2036_;
}
else
{
size_t v___x_2037_; size_t v___x_2038_; lean_object* v___x_2039_; 
v___x_2037_ = lean_usize_of_nat(v_start_2017_);
v___x_2038_ = lean_usize_of_nat(v___x_2033_);
v___x_2039_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_2016_, v___x_2037_, v___x_2038_, v___x_2030_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_);
return v___x_2039_;
}
}
else
{
size_t v___x_2040_; size_t v___x_2041_; lean_object* v___x_2042_; 
v___x_2040_ = lean_usize_of_nat(v_start_2017_);
v___x_2041_ = lean_usize_of_nat(v_stop_2018_);
v___x_2042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_2016_, v___x_2040_, v___x_2041_, v___x_2030_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_);
return v___x_2042_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___boxed(lean_object* v_as_2043_, lean_object* v_start_2044_, lean_object* v_stop_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(v_as_2043_, v_start_2044_, v_stop_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_);
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec(v___y_2046_);
lean_dec(v_stop_2045_);
lean_dec(v_start_2044_);
lean_dec_ref(v_as_2043_);
return v_res_2057_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__1(void){
_start:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2059_ = lean_box(0);
v___x_2060_ = lean_unsigned_to_nat(16u);
v___x_2061_ = lean_mk_array(v___x_2060_, v___x_2059_);
return v___x_2061_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__2(void){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2062_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__1, &l_Lean_Meta_Grind_mbtc___closed__1_once, _init_l_Lean_Meta_Grind_mbtc___closed__1);
v___x_2063_ = lean_unsigned_to_nat(0u);
v___x_2064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2063_);
lean_ctor_set(v___x_2064_, 1, v___x_2062_);
return v___x_2064_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__3(void){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2065_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__2, &l_Lean_Meta_Grind_mbtc___closed__2_once, _init_l_Lean_Meta_Grind_mbtc___closed__2);
v___x_2066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2065_);
lean_ctor_set(v___x_2066_, 1, v___x_2065_);
return v___x_2066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc(lean_object* v_ctx_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_, lean_object* v_a_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_){
_start:
{
lean_object* v___f_2079_; lean_object* v___x_2080_; 
v___f_2079_ = ((lean_object*)(l_Lean_Meta_Grind_mbtc___closed__0));
v___x_2080_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_2070_);
if (lean_ptr_tag(v___x_2080_) == 0)
{
lean_object* v_a_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2204_; 
v_a_2081_ = lean_ctor_get(v___x_2080_, 0);
v_isSharedCheck_2204_ = !lean_is_exclusive(v___x_2080_);
if (v_isSharedCheck_2204_ == 0)
{
v___x_2083_ = v___x_2080_;
v_isShared_2084_ = v_isSharedCheck_2204_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_a_2081_);
lean_dec(v___x_2080_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2204_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
uint8_t v_mbtc_2085_; 
v_mbtc_2085_ = lean_ctor_get_uint8(v_a_2081_, sizeof(void*)*19 + 19);
lean_dec(v_a_2081_);
if (v_mbtc_2085_ == 0)
{
lean_object* v___x_2086_; lean_object* v___x_2088_; 
lean_dec_ref(v_ctx_2067_);
v___x_2086_ = lean_box(v_mbtc_2085_);
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 0, v___x_2086_);
v___x_2088_ = v___x_2083_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v___x_2086_);
v___x_2088_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
return v___x_2088_;
}
}
else
{
lean_object* v___x_2090_; 
lean_del_object(v___x_2083_);
v___x_2090_ = l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(v_a_2070_, v_a_2071_);
if (lean_ptr_tag(v___x_2090_) == 0)
{
lean_object* v_a_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2203_; 
v_a_2091_ = lean_ctor_get(v___x_2090_, 0);
v_isSharedCheck_2203_ = !lean_is_exclusive(v___x_2090_);
if (v_isSharedCheck_2203_ == 0)
{
v___x_2093_ = v___x_2090_;
v_isShared_2094_ = v_isSharedCheck_2203_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_a_2091_);
lean_dec(v___x_2090_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2203_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
uint8_t v___x_2095_; 
v___x_2095_ = lean_unbox(v_a_2091_);
if (v___x_2095_ == 0)
{
lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v_toGoalState_2098_; lean_object* v_exprs_2099_; lean_object* v___x_2100_; uint8_t v___x_2101_; lean_object* v___x_2102_; 
lean_del_object(v___x_2093_);
v___x_2096_ = lean_unsigned_to_nat(0u);
v___x_2097_ = lean_st_ref_get(v_a_2068_);
v_toGoalState_2098_ = lean_ctor_get(v___x_2097_, 0);
lean_inc_ref(v_toGoalState_2098_);
lean_dec(v___x_2097_);
v_exprs_2099_ = lean_ctor_get(v_toGoalState_2098_, 2);
lean_inc_ref(v_exprs_2099_);
lean_dec_ref(v_toGoalState_2098_);
v___x_2100_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__3, &l_Lean_Meta_Grind_mbtc___closed__3_once, _init_l_Lean_Meta_Grind_mbtc___closed__3);
v___x_2101_ = lean_unbox(v_a_2091_);
v___x_2102_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(v_ctx_2067_, v___x_2101_, v_exprs_2099_, v___x_2100_, v_a_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_, v_a_2073_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_);
lean_dec_ref(v_exprs_2099_);
if (lean_ptr_tag(v___x_2102_) == 0)
{
lean_object* v_a_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2189_; 
v_a_2103_ = lean_ctor_get(v___x_2102_, 0);
v_isSharedCheck_2189_ = !lean_is_exclusive(v___x_2102_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2105_ = v___x_2102_;
v_isShared_2106_ = v_isSharedCheck_2189_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_a_2103_);
lean_dec(v___x_2102_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2189_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v_snd_2107_; lean_object* v_size_2108_; lean_object* v_buckets_2109_; uint8_t v___x_2110_; lean_object* v___y_2112_; lean_object* v___y_2156_; lean_object* v___y_2157_; lean_object* v___y_2158_; lean_object* v___y_2159_; lean_object* v___y_2168_; lean_object* v___y_2169_; lean_object* v___y_2170_; lean_object* v___y_2171_; lean_object* v___y_2174_; 
v_snd_2107_ = lean_ctor_get(v_a_2103_, 1);
lean_inc(v_snd_2107_);
lean_dec(v_a_2103_);
v_size_2108_ = lean_ctor_get(v_snd_2107_, 0);
lean_inc(v_size_2108_);
v_buckets_2109_ = lean_ctor_get(v_snd_2107_, 1);
lean_inc_ref(v_buckets_2109_);
lean_dec(v_snd_2107_);
v___x_2110_ = lean_nat_dec_eq(v_size_2108_, v___x_2096_);
if (v___x_2110_ == 0)
{
lean_object* v___x_2180_; lean_object* v___x_2181_; uint8_t v___x_2182_; 
lean_del_object(v___x_2105_);
lean_dec(v_a_2091_);
v___x_2180_ = lean_mk_empty_array_with_capacity(v_size_2108_);
lean_dec(v_size_2108_);
v___x_2181_ = lean_array_get_size(v_buckets_2109_);
v___x_2182_ = lean_nat_dec_lt(v___x_2096_, v___x_2181_);
if (v___x_2182_ == 0)
{
lean_dec_ref(v_buckets_2109_);
v___y_2174_ = v___x_2180_;
goto v___jp_2173_;
}
else
{
size_t v___x_2183_; size_t v___x_2184_; lean_object* v___x_2185_; 
v___x_2183_ = ((size_t)0ULL);
v___x_2184_ = lean_usize_of_nat(v___x_2181_);
v___x_2185_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(v_buckets_2109_, v___x_2183_, v___x_2184_, v___x_2180_);
lean_dec_ref(v_buckets_2109_);
v___y_2174_ = v___x_2185_;
goto v___jp_2173_;
}
}
else
{
lean_object* v___x_2187_; 
lean_dec_ref(v_buckets_2109_);
lean_dec(v_size_2108_);
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 0, v_a_2091_);
v___x_2187_ = v___x_2105_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_a_2091_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
v___jp_2111_:
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
v___x_2113_ = lean_array_get_size(v___y_2112_);
v___x_2114_ = l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(v___y_2112_, v___x_2096_, v___x_2113_, v_a_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_, v_a_2073_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_);
lean_dec_ref(v___y_2112_);
if (lean_ptr_tag(v___x_2114_) == 0)
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2146_; 
v_a_2115_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2146_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2146_ == 0)
{
v___x_2117_ = v___x_2114_;
v_isShared_2118_ = v_isSharedCheck_2146_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2114_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2146_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2119_; uint8_t v___x_2120_; 
v___x_2119_ = lean_array_get_size(v_a_2115_);
v___x_2120_ = lean_nat_dec_eq(v___x_2119_, v___x_2096_);
if (v___x_2120_ == 0)
{
lean_object* v___x_2121_; size_t v_sz_2122_; size_t v___x_2123_; lean_object* v___x_2124_; 
lean_del_object(v___x_2117_);
v___x_2121_ = lean_box(0);
v_sz_2122_ = lean_array_size(v_a_2115_);
v___x_2123_ = ((size_t)0ULL);
v___x_2124_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(v_a_2115_, v_sz_2122_, v___x_2123_, v___x_2121_, v_a_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_, v_a_2073_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_);
lean_dec(v_a_2115_);
if (lean_ptr_tag(v___x_2124_) == 0)
{
lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2132_; 
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2124_);
if (v_isSharedCheck_2132_ == 0)
{
lean_object* v_unused_2133_; 
v_unused_2133_ = lean_ctor_get(v___x_2124_, 0);
lean_dec(v_unused_2133_);
v___x_2126_ = v___x_2124_;
v_isShared_2127_ = v_isSharedCheck_2132_;
goto v_resetjp_2125_;
}
else
{
lean_dec(v___x_2124_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2132_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v___x_2128_; lean_object* v___x_2130_; 
v___x_2128_ = lean_box(v_mbtc_2085_);
if (v_isShared_2127_ == 0)
{
lean_ctor_set(v___x_2126_, 0, v___x_2128_);
v___x_2130_ = v___x_2126_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v___x_2128_);
v___x_2130_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
return v___x_2130_;
}
}
}
else
{
lean_object* v_a_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2141_; 
v_a_2134_ = lean_ctor_get(v___x_2124_, 0);
v_isSharedCheck_2141_ = !lean_is_exclusive(v___x_2124_);
if (v_isSharedCheck_2141_ == 0)
{
v___x_2136_ = v___x_2124_;
v_isShared_2137_ = v_isSharedCheck_2141_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_a_2134_);
lean_dec(v___x_2124_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2141_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2139_; 
if (v_isShared_2137_ == 0)
{
v___x_2139_ = v___x_2136_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v_a_2134_);
v___x_2139_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
return v___x_2139_;
}
}
}
}
else
{
lean_object* v___x_2142_; lean_object* v___x_2144_; 
lean_dec(v_a_2115_);
v___x_2142_ = lean_box(v___x_2110_);
if (v_isShared_2118_ == 0)
{
lean_ctor_set(v___x_2117_, 0, v___x_2142_);
v___x_2144_ = v___x_2117_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v___x_2142_);
v___x_2144_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
return v___x_2144_;
}
}
}
}
else
{
lean_object* v_a_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2154_; 
v_a_2147_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2154_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2154_ == 0)
{
v___x_2149_ = v___x_2114_;
v_isShared_2150_ = v_isSharedCheck_2154_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_a_2147_);
lean_dec(v___x_2114_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2154_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v___x_2152_; 
if (v_isShared_2150_ == 0)
{
v___x_2152_ = v___x_2149_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v_a_2147_);
v___x_2152_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
return v___x_2152_;
}
}
}
}
v___jp_2155_:
{
size_t v___x_2160_; lean_object* v___x_2161_; uint8_t v___x_2162_; 
v___x_2160_ = lean_usize_of_nat(v___y_2156_);
v___x_2161_ = lean_usize_to_nat(v___x_2160_);
v___x_2162_ = lean_nat_dec_eq(v___x_2161_, v___y_2156_);
lean_dec(v___x_2161_);
if (v___x_2162_ == 0)
{
lean_object* v___x_2163_; 
v___x_2163_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2079_, v___y_2156_, v___y_2158_, v___y_2157_, v___y_2159_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2159_);
lean_dec(v___y_2156_);
v___y_2112_ = v___x_2163_;
goto v___jp_2111_;
}
else
{
size_t v_lo_2164_; size_t v_hi_2165_; lean_object* v___x_2166_; 
lean_dec(v___y_2156_);
v_lo_2164_ = lean_usize_of_nat(v___y_2157_);
lean_dec(v___y_2157_);
v_hi_2165_ = lean_usize_of_nat(v___y_2159_);
lean_dec(v___y_2159_);
v___x_2166_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v___y_2158_, v_lo_2164_, v_hi_2165_, v_lo_2164_, v_lo_2164_);
v___y_2112_ = v___x_2166_;
goto v___jp_2111_;
}
}
v___jp_2167_:
{
uint8_t v___x_2172_; 
v___x_2172_ = lean_nat_dec_le(v___y_2171_, v___y_2169_);
if (v___x_2172_ == 0)
{
lean_dec(v___y_2169_);
lean_inc(v___y_2171_);
v___y_2156_ = v___y_2168_;
v___y_2157_ = v___y_2171_;
v___y_2158_ = v___y_2170_;
v___y_2159_ = v___y_2171_;
goto v___jp_2155_;
}
else
{
v___y_2156_ = v___y_2168_;
v___y_2157_ = v___y_2171_;
v___y_2158_ = v___y_2170_;
v___y_2159_ = v___y_2169_;
goto v___jp_2155_;
}
}
v___jp_2173_:
{
lean_object* v___x_2175_; uint8_t v___x_2176_; 
v___x_2175_ = lean_array_get_size(v___y_2174_);
v___x_2176_ = lean_nat_dec_eq(v___x_2175_, v___x_2096_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; lean_object* v___x_2178_; uint8_t v___x_2179_; 
v___x_2177_ = lean_unsigned_to_nat(1u);
v___x_2178_ = lean_nat_sub(v___x_2175_, v___x_2177_);
v___x_2179_ = lean_nat_dec_le(v___x_2096_, v___x_2178_);
if (v___x_2179_ == 0)
{
lean_inc(v___x_2178_);
v___y_2168_ = v___x_2175_;
v___y_2169_ = v___x_2178_;
v___y_2170_ = v___y_2174_;
v___y_2171_ = v___x_2178_;
goto v___jp_2167_;
}
else
{
v___y_2168_ = v___x_2175_;
v___y_2169_ = v___x_2178_;
v___y_2170_ = v___y_2174_;
v___y_2171_ = v___x_2096_;
goto v___jp_2167_;
}
}
else
{
v___y_2112_ = v___y_2174_;
goto v___jp_2111_;
}
}
}
}
else
{
lean_object* v_a_2190_; lean_object* v___x_2192_; uint8_t v_isShared_2193_; uint8_t v_isSharedCheck_2197_; 
lean_dec(v_a_2091_);
v_a_2190_ = lean_ctor_get(v___x_2102_, 0);
v_isSharedCheck_2197_ = !lean_is_exclusive(v___x_2102_);
if (v_isSharedCheck_2197_ == 0)
{
v___x_2192_ = v___x_2102_;
v_isShared_2193_ = v_isSharedCheck_2197_;
goto v_resetjp_2191_;
}
else
{
lean_inc(v_a_2190_);
lean_dec(v___x_2102_);
v___x_2192_ = lean_box(0);
v_isShared_2193_ = v_isSharedCheck_2197_;
goto v_resetjp_2191_;
}
v_resetjp_2191_:
{
lean_object* v___x_2195_; 
if (v_isShared_2193_ == 0)
{
v___x_2195_ = v___x_2192_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v_a_2190_);
v___x_2195_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
return v___x_2195_;
}
}
}
}
else
{
uint8_t v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2201_; 
lean_dec(v_a_2091_);
lean_dec_ref(v_ctx_2067_);
v___x_2198_ = 0;
v___x_2199_ = lean_box(v___x_2198_);
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 0, v___x_2199_);
v___x_2201_ = v___x_2093_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v___x_2199_);
v___x_2201_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
return v___x_2201_;
}
}
}
}
else
{
lean_dec_ref(v_ctx_2067_);
return v___x_2090_;
}
}
}
}
else
{
lean_object* v_a_2205_; lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2212_; 
lean_dec_ref(v_ctx_2067_);
v_a_2205_ = lean_ctor_get(v___x_2080_, 0);
v_isSharedCheck_2212_ = !lean_is_exclusive(v___x_2080_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2207_ = v___x_2080_;
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
else
{
lean_inc(v_a_2205_);
lean_dec(v___x_2080_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2210_; 
if (v_isShared_2208_ == 0)
{
v___x_2210_ = v___x_2207_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_a_2205_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc___boxed(lean_object* v_ctx_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_){
_start:
{
lean_object* v_res_2225_; 
v_res_2225_ = l_Lean_Meta_Grind_mbtc(v_ctx_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_);
lean_dec(v_a_2223_);
lean_dec_ref(v_a_2222_);
lean_dec(v_a_2221_);
lean_dec_ref(v_a_2220_);
lean_dec(v_a_2219_);
lean_dec_ref(v_a_2218_);
lean_dec(v_a_2217_);
lean_dec_ref(v_a_2216_);
lean_dec(v_a_2215_);
lean_dec(v_a_2214_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(lean_object* v_cls_2226_, lean_object* v_msg_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_){
_start:
{
lean_object* v___x_2239_; 
v___x_2239_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v_cls_2226_, v_msg_2227_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_);
return v___x_2239_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___boxed(lean_object* v_cls_2240_, lean_object* v_msg_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v_res_2253_; 
v_res_2253_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(v_cls_2240_, v_msg_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_);
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec_ref(v___y_2248_);
lean_dec(v___y_2247_);
lean_dec_ref(v___y_2246_);
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec(v___y_2242_);
return v_res_2253_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1(lean_object* v_00_u03b2_2254_, lean_object* v_m_2255_, lean_object* v_a_2256_, lean_object* v_b_2257_){
_start:
{
lean_object* v___x_2258_; 
v___x_2258_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(v_m_2255_, v_a_2256_, v_b_2257_);
return v___x_2258_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(lean_object* v_00_u03b2_2259_, lean_object* v_m_2260_, lean_object* v_a_2261_){
_start:
{
lean_object* v___x_2262_; 
v___x_2262_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_m_2260_, v_a_2261_);
return v___x_2262_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___boxed(lean_object* v_00_u03b2_2263_, lean_object* v_m_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v_res_2266_; 
v_res_2266_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(v_00_u03b2_2263_, v_m_2264_, v_a_2265_);
lean_dec_ref(v_a_2265_);
lean_dec_ref(v_m_2264_);
return v_res_2266_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(lean_object* v_ctx_2267_, lean_object* v_val_2268_, lean_object* v___x_2269_, lean_object* v___x_2270_, lean_object* v_as_2271_, lean_object* v_as_x27_2272_, lean_object* v_b_2273_, lean_object* v_a_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v___x_2286_; 
v___x_2286_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_2267_, v_val_2268_, v___x_2269_, v___x_2270_, v_as_x27_2272_, v_b_2273_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_);
return v___x_2286_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___boxed(lean_object** _args){
lean_object* v_ctx_2287_ = _args[0];
lean_object* v_val_2288_ = _args[1];
lean_object* v___x_2289_ = _args[2];
lean_object* v___x_2290_ = _args[3];
lean_object* v_as_2291_ = _args[4];
lean_object* v_as_x27_2292_ = _args[5];
lean_object* v_b_2293_ = _args[6];
lean_object* v_a_2294_ = _args[7];
lean_object* v___y_2295_ = _args[8];
lean_object* v___y_2296_ = _args[9];
lean_object* v___y_2297_ = _args[10];
lean_object* v___y_2298_ = _args[11];
lean_object* v___y_2299_ = _args[12];
lean_object* v___y_2300_ = _args[13];
lean_object* v___y_2301_ = _args[14];
lean_object* v___y_2302_ = _args[15];
lean_object* v___y_2303_ = _args[16];
lean_object* v___y_2304_ = _args[17];
lean_object* v___y_2305_ = _args[18];
_start:
{
lean_object* v_res_2306_; 
v_res_2306_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(v_ctx_2287_, v_val_2288_, v___x_2289_, v___x_2290_, v_as_2291_, v_as_x27_2292_, v_b_2293_, v_a_2294_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
lean_dec(v___y_2300_);
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2297_);
lean_dec(v___y_2296_);
lean_dec(v___y_2295_);
lean_dec(v_as_x27_2292_);
lean_dec(v_as_2291_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5(lean_object* v_00_u03b2_2307_, lean_object* v_m_2308_, lean_object* v_a_2309_, lean_object* v_b_2310_){
_start:
{
lean_object* v___x_2311_; 
v___x_2311_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_m_2308_, v_a_2309_, v_b_2310_);
return v___x_2311_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10(lean_object* v_n_2312_, lean_object* v_as_2313_, size_t v_lo_2314_, size_t v_hi_2315_, size_t v_i_2316_, size_t v_k_2317_, lean_object* v_hli_2318_, lean_object* v_hik_2319_, lean_object* v_hkh_2320_, lean_object* v_hhn_2321_){
_start:
{
lean_object* v___x_2322_; 
v___x_2322_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_as_2313_, v_lo_2314_, v_hi_2315_, v_i_2316_, v_k_2317_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10___boxed(lean_object* v_n_2323_, lean_object* v_as_2324_, lean_object* v_lo_2325_, lean_object* v_hi_2326_, lean_object* v_i_2327_, lean_object* v_k_2328_, lean_object* v_hli_2329_, lean_object* v_hik_2330_, lean_object* v_hkh_2331_, lean_object* v_hhn_2332_){
_start:
{
size_t v_lo_boxed_2333_; size_t v_hi_boxed_2334_; size_t v_i_boxed_2335_; size_t v_k_boxed_2336_; lean_object* v_res_2337_; 
v_lo_boxed_2333_ = lean_unbox_usize(v_lo_2325_);
lean_dec(v_lo_2325_);
v_hi_boxed_2334_ = lean_unbox_usize(v_hi_2326_);
lean_dec(v_hi_2326_);
v_i_boxed_2335_ = lean_unbox_usize(v_i_2327_);
lean_dec(v_i_2327_);
v_k_boxed_2336_ = lean_unbox_usize(v_k_2328_);
lean_dec(v_k_2328_);
v_res_2337_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Grind_mbtc_spec__10(v_n_2323_, v_as_2324_, v_lo_boxed_2333_, v_hi_boxed_2334_, v_i_boxed_2335_, v_k_boxed_2336_, v_hli_2329_, v_hik_2330_, v_hkh_2331_, v_hhn_2332_);
lean_dec(v_n_2323_);
return v_res_2337_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(lean_object* v_00_u03b2_2338_, lean_object* v_a_2339_, lean_object* v_x_2340_){
_start:
{
uint8_t v___x_2341_; 
v___x_2341_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_2339_, v_x_2340_);
return v___x_2341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2342_, lean_object* v_a_2343_, lean_object* v_x_2344_){
_start:
{
uint8_t v_res_2345_; lean_object* v_r_2346_; 
v_res_2345_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(v_00_u03b2_2342_, v_a_2343_, v_x_2344_);
lean_dec(v_x_2344_);
lean_dec_ref(v_a_2343_);
v_r_2346_ = lean_box(v_res_2345_);
return v_r_2346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3(lean_object* v_00_u03b2_2347_, lean_object* v_data_2348_){
_start:
{
lean_object* v___x_2349_; 
v___x_2349_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(v_data_2348_);
return v___x_2349_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(lean_object* v_00_u03b2_2350_, lean_object* v_a_2351_, lean_object* v_x_2352_){
_start:
{
lean_object* v___x_2353_; 
v___x_2353_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_2351_, v_x_2352_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2354_, lean_object* v_a_2355_, lean_object* v_x_2356_){
_start:
{
lean_object* v_res_2357_; 
v_res_2357_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(v_00_u03b2_2354_, v_a_2355_, v_x_2356_);
lean_dec(v_x_2356_);
lean_dec_ref(v_a_2355_);
return v_res_2357_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(lean_object* v_00_u03b2_2358_, lean_object* v_a_2359_, lean_object* v_x_2360_){
_start:
{
uint8_t v___x_2361_; 
v___x_2361_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_2359_, v_x_2360_);
return v___x_2361_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2362_, lean_object* v_a_2363_, lean_object* v_x_2364_){
_start:
{
uint8_t v_res_2365_; lean_object* v_r_2366_; 
v_res_2365_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(v_00_u03b2_2362_, v_a_2363_, v_x_2364_);
lean_dec(v_x_2364_);
lean_dec_ref(v_a_2363_);
v_r_2366_ = lean_box(v_res_2365_);
return v_r_2366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10(lean_object* v_00_u03b2_2367_, lean_object* v_data_2368_){
_start:
{
lean_object* v___x_2369_; 
v___x_2369_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(v_data_2368_);
return v___x_2369_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11(lean_object* v_00_u03b2_2370_, lean_object* v_a_2371_, lean_object* v_b_2372_, lean_object* v_x_2373_){
_start:
{
lean_object* v___x_2374_; 
v___x_2374_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_2371_, v_b_2372_, v_x_2373_);
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2375_, lean_object* v_i_2376_, lean_object* v_source_2377_, lean_object* v_target_2378_){
_start:
{
lean_object* v___x_2379_; 
v___x_2379_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(v_i_2376_, v_source_2377_, v_target_2378_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12(lean_object* v_00_u03b2_2380_, lean_object* v_i_2381_, lean_object* v_source_2382_, lean_object* v_target_2383_){
_start:
{
lean_object* v___x_2384_; 
v___x_2384_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(v_i_2381_, v_source_2382_, v_target_2383_);
return v___x_2384_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16(lean_object* v_00_u03b2_2385_, lean_object* v_x_2386_, lean_object* v_x_2387_){
_start:
{
lean_object* v___x_2388_; 
v___x_2388_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(v_x_2386_, v_x_2387_);
return v___x_2388_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21(lean_object* v_00_u03b2_2389_, lean_object* v_x_2390_, lean_object* v_x_2391_){
_start:
{
lean_object* v___x_2392_; 
v___x_2392_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(v_x_2390_, v_x_2391_);
return v___x_2392_;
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
