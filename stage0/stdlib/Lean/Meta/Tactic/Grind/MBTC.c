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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
double lean_float_of_nat(lean_object*);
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
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_SplitInfo_lt(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_addSplitCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__2_value;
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
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_mbtc___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mbtc___closed__2;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_51_) == 0)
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
if (lean_obj_tag(v___x_94_) == 0)
{
lean_object* v_a_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v_a_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_a_95_);
lean_dec_ref_known(v___x_94_, 1);
v___x_96_ = lean_array_get_size(v_args_88_);
v___x_97_ = lean_unsigned_to_nat(0u);
v___x_98_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey_spec__0___redArg(v___x_96_, v_i_80_, v_a_95_, v___x_97_, v_args_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
lean_dec(v_a_95_);
if (lean_obj_tag(v___x_98_) == 0)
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
if (lean_obj_tag(v___x_184_) == 0)
{
lean_object* v_a_185_; lean_object* v___x_186_; 
v_a_185_ = lean_ctor_get(v___x_184_, 0);
lean_inc(v_a_185_);
lean_dec_ref_known(v___x_184_, 1);
v___x_186_ = l_Lean_Meta_Sym_canon(v_a_185_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_);
if (lean_obj_tag(v___x_186_) == 0)
{
lean_object* v_a_187_; lean_object* v___x_188_; 
v_a_187_ = lean_ctor_get(v___x_186_, 0);
lean_inc(v_a_187_);
lean_dec_ref_known(v___x_186_, 1);
v___x_188_ = l_Lean_Meta_Sym_shareCommon(v_a_187_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_);
if (lean_obj_tag(v___x_188_) == 0)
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
if (lean_obj_tag(v_f_287_) == 4)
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(lean_object* v_as_301_, size_t v_sz_302_, size_t v_i_303_, lean_object* v_b_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
uint8_t v___x_316_; 
v___x_316_ = lean_usize_dec_lt(v_i_303_, v_sz_302_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; 
v___x_317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_317_, 0, v_b_304_);
return v___x_317_;
}
else
{
lean_object* v___x_318_; lean_object* v_a_319_; lean_object* v___x_320_; 
v___x_318_ = lean_box(0);
v_a_319_ = lean_array_uget_borrowed(v_as_301_, v_i_303_);
lean_inc(v_a_319_);
v___x_320_ = l_Lean_Meta_Grind_addSplitCandidate(v_a_319_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_);
if (lean_obj_tag(v___x_320_) == 0)
{
size_t v___x_321_; size_t v___x_322_; 
lean_dec_ref_known(v___x_320_, 1);
v___x_321_ = ((size_t)1ULL);
v___x_322_ = lean_usize_add(v_i_303_, v___x_321_);
v_i_303_ = v___x_322_;
v_b_304_ = v___x_318_;
goto _start;
}
else
{
return v___x_320_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9___boxed(lean_object* v_as_324_, lean_object* v_sz_325_, lean_object* v_i_326_, lean_object* v_b_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
size_t v_sz_boxed_339_; size_t v_i_boxed_340_; lean_object* v_res_341_; 
v_sz_boxed_339_ = lean_unbox_usize(v_sz_325_);
lean_dec(v_sz_325_);
v_i_boxed_340_ = lean_unbox_usize(v_i_326_);
lean_dec(v_i_326_);
v_res_341_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(v_as_324_, v_sz_boxed_339_, v_i_boxed_340_, v_b_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v_as_324_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(lean_object* v_x_342_, lean_object* v_x_343_){
_start:
{
if (lean_obj_tag(v_x_343_) == 0)
{
return v_x_342_;
}
else
{
lean_object* v_key_344_; lean_object* v_tail_345_; lean_object* v___x_346_; 
v_key_344_ = lean_ctor_get(v_x_343_, 0);
lean_inc(v_key_344_);
v_tail_345_ = lean_ctor_get(v_x_343_, 2);
lean_inc(v_tail_345_);
lean_dec_ref_known(v_x_343_, 3);
v___x_346_ = lean_array_push(v_x_342_, v_key_344_);
v_x_342_ = v___x_346_;
v_x_343_ = v_tail_345_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(lean_object* v_as_348_, size_t v_i_349_, size_t v_stop_350_, lean_object* v_b_351_){
_start:
{
uint8_t v___x_352_; 
v___x_352_ = lean_usize_dec_eq(v_i_349_, v_stop_350_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; lean_object* v___x_354_; size_t v___x_355_; size_t v___x_356_; 
v___x_353_ = lean_array_uget_borrowed(v_as_348_, v_i_349_);
lean_inc(v___x_353_);
v___x_354_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Grind_mbtc_spec__11(v_b_351_, v___x_353_);
v___x_355_ = ((size_t)1ULL);
v___x_356_ = lean_usize_add(v_i_349_, v___x_355_);
v_i_349_ = v___x_356_;
v_b_351_ = v___x_354_;
goto _start;
}
else
{
return v_b_351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12___boxed(lean_object* v_as_358_, lean_object* v_i_359_, lean_object* v_stop_360_, lean_object* v_b_361_){
_start:
{
size_t v_i_boxed_362_; size_t v_stop_boxed_363_; lean_object* v_res_364_; 
v_i_boxed_362_ = lean_unbox_usize(v_i_359_);
lean_dec(v_i_359_);
v_stop_boxed_363_ = lean_unbox_usize(v_stop_360_);
lean_dec(v_stop_360_);
v_res_364_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(v_as_358_, v_i_boxed_362_, v_stop_boxed_363_, v_b_361_);
lean_dec_ref(v_as_358_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___redArg(lean_object* v_hi_365_, lean_object* v_pivot_366_, lean_object* v_as_367_, lean_object* v_i_368_, lean_object* v_k_369_){
_start:
{
uint8_t v___x_370_; 
v___x_370_ = lean_nat_dec_lt(v_k_369_, v_hi_365_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; lean_object* v___x_372_; 
lean_dec(v_k_369_);
v___x_371_ = lean_array_fswap(v_as_367_, v_i_368_, v_hi_365_);
v___x_372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_372_, 0, v_i_368_);
lean_ctor_set(v___x_372_, 1, v___x_371_);
return v___x_372_;
}
else
{
lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_373_ = lean_array_fget_borrowed(v_as_367_, v_k_369_);
v___x_374_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_373_, v_pivot_366_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_add(v_k_369_, v___x_375_);
lean_dec(v_k_369_);
v_k_369_ = v___x_376_;
goto _start;
}
else
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_378_ = lean_array_fswap(v_as_367_, v_i_368_, v_k_369_);
v___x_379_ = lean_unsigned_to_nat(1u);
v___x_380_ = lean_nat_add(v_i_368_, v___x_379_);
lean_dec(v_i_368_);
v___x_381_ = lean_nat_add(v_k_369_, v___x_379_);
lean_dec(v_k_369_);
v_as_367_ = v___x_378_;
v_i_368_ = v___x_380_;
v_k_369_ = v___x_381_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___redArg___boxed(lean_object* v_hi_383_, lean_object* v_pivot_384_, lean_object* v_as_385_, lean_object* v_i_386_, lean_object* v_k_387_){
_start:
{
lean_object* v_res_388_; 
v_res_388_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___redArg(v_hi_383_, v_pivot_384_, v_as_385_, v_i_386_, v_k_387_);
lean_dec_ref(v_pivot_384_);
lean_dec(v_hi_383_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(lean_object* v_n_389_, lean_object* v_as_390_, lean_object* v_lo_391_, lean_object* v_hi_392_){
_start:
{
lean_object* v___y_394_; uint8_t v___x_404_; 
v___x_404_ = lean_nat_dec_lt(v_lo_391_, v_hi_392_);
if (v___x_404_ == 0)
{
lean_dec(v_lo_391_);
return v_as_390_;
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v_mid_407_; lean_object* v___y_409_; lean_object* v___y_415_; lean_object* v___x_420_; lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_405_ = lean_nat_add(v_lo_391_, v_hi_392_);
v___x_406_ = lean_unsigned_to_nat(1u);
v_mid_407_ = lean_nat_shiftr(v___x_405_, v___x_406_);
lean_dec(v___x_405_);
v___x_420_ = lean_array_fget_borrowed(v_as_390_, v_mid_407_);
v___x_421_ = lean_array_fget_borrowed(v_as_390_, v_lo_391_);
v___x_422_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_420_, v___x_421_);
if (v___x_422_ == 0)
{
v___y_415_ = v_as_390_;
goto v___jp_414_;
}
else
{
lean_object* v___x_423_; 
v___x_423_ = lean_array_fswap(v_as_390_, v_lo_391_, v_mid_407_);
v___y_415_ = v___x_423_;
goto v___jp_414_;
}
v___jp_408_:
{
lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_410_ = lean_array_fget_borrowed(v___y_409_, v_mid_407_);
v___x_411_ = lean_array_fget_borrowed(v___y_409_, v_hi_392_);
v___x_412_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_410_, v___x_411_);
if (v___x_412_ == 0)
{
lean_dec(v_mid_407_);
v___y_394_ = v___y_409_;
goto v___jp_393_;
}
else
{
lean_object* v___x_413_; 
v___x_413_ = lean_array_fswap(v___y_409_, v_mid_407_, v_hi_392_);
lean_dec(v_mid_407_);
v___y_394_ = v___x_413_;
goto v___jp_393_;
}
}
v___jp_414_:
{
lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_416_ = lean_array_fget_borrowed(v___y_415_, v_hi_392_);
v___x_417_ = lean_array_fget_borrowed(v___y_415_, v_lo_391_);
v___x_418_ = l_Lean_Meta_Grind_SplitInfo_lt(v___x_416_, v___x_417_);
if (v___x_418_ == 0)
{
v___y_409_ = v___y_415_;
goto v___jp_408_;
}
else
{
lean_object* v___x_419_; 
v___x_419_ = lean_array_fswap(v___y_415_, v_lo_391_, v_hi_392_);
v___y_409_ = v___x_419_;
goto v___jp_408_;
}
}
}
v___jp_393_:
{
lean_object* v_pivot_395_; lean_object* v___x_396_; lean_object* v_fst_397_; lean_object* v_snd_398_; uint8_t v___x_399_; 
v_pivot_395_ = lean_array_fget(v___y_394_, v_hi_392_);
lean_inc_n(v_lo_391_, 2);
v___x_396_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___redArg(v_hi_392_, v_pivot_395_, v___y_394_, v_lo_391_, v_lo_391_);
lean_dec(v_pivot_395_);
v_fst_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_fst_397_);
v_snd_398_ = lean_ctor_get(v___x_396_, 1);
lean_inc(v_snd_398_);
lean_dec_ref(v___x_396_);
v___x_399_ = lean_nat_dec_le(v_hi_392_, v_fst_397_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_n_389_, v_snd_398_, v_lo_391_, v_fst_397_);
v___x_401_ = lean_unsigned_to_nat(1u);
v___x_402_ = lean_nat_add(v_fst_397_, v___x_401_);
lean_dec(v_fst_397_);
v_as_390_ = v___x_400_;
v_lo_391_ = v___x_402_;
goto _start;
}
else
{
lean_dec(v_fst_397_);
lean_dec(v_lo_391_);
return v_snd_398_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg___boxed(lean_object* v_n_424_, lean_object* v_as_425_, lean_object* v_lo_426_, lean_object* v_hi_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_n_424_, v_as_425_, v_lo_426_, v_hi_427_);
lean_dec(v_hi_427_);
lean_dec(v_n_424_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(lean_object* v_a_429_, lean_object* v_x_430_){
_start:
{
if (lean_obj_tag(v_x_430_) == 0)
{
lean_object* v___x_431_; 
v___x_431_ = lean_box(0);
return v___x_431_;
}
else
{
lean_object* v_key_432_; lean_object* v_value_433_; lean_object* v_tail_434_; uint8_t v___x_435_; 
v_key_432_ = lean_ctor_get(v_x_430_, 0);
v_value_433_ = lean_ctor_get(v_x_430_, 1);
v_tail_434_ = lean_ctor_get(v_x_430_, 2);
v___x_435_ = lean_expr_eqv(v_key_432_, v_a_429_);
if (v___x_435_ == 0)
{
v_x_430_ = v_tail_434_;
goto _start;
}
else
{
lean_object* v___x_437_; 
lean_inc(v_value_433_);
v___x_437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_437_, 0, v_value_433_);
return v___x_437_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg___boxed(lean_object* v_a_438_, lean_object* v_x_439_){
_start:
{
lean_object* v_res_440_; 
v_res_440_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_438_, v_x_439_);
lean_dec(v_x_439_);
lean_dec_ref(v_a_438_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(lean_object* v_m_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_buckets_443_; lean_object* v___x_444_; uint64_t v___x_445_; uint64_t v___x_446_; uint64_t v___x_447_; uint64_t v_fold_448_; uint64_t v___x_449_; uint64_t v___x_450_; uint64_t v___x_451_; size_t v___x_452_; size_t v___x_453_; size_t v___x_454_; size_t v___x_455_; size_t v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v_buckets_443_ = lean_ctor_get(v_m_441_, 1);
v___x_444_ = lean_array_get_size(v_buckets_443_);
v___x_445_ = l_Lean_Expr_hash(v_a_442_);
v___x_446_ = 32ULL;
v___x_447_ = lean_uint64_shift_right(v___x_445_, v___x_446_);
v_fold_448_ = lean_uint64_xor(v___x_445_, v___x_447_);
v___x_449_ = 16ULL;
v___x_450_ = lean_uint64_shift_right(v_fold_448_, v___x_449_);
v___x_451_ = lean_uint64_xor(v_fold_448_, v___x_450_);
v___x_452_ = lean_uint64_to_usize(v___x_451_);
v___x_453_ = lean_usize_of_nat(v___x_444_);
v___x_454_ = ((size_t)1ULL);
v___x_455_ = lean_usize_sub(v___x_453_, v___x_454_);
v___x_456_ = lean_usize_land(v___x_452_, v___x_455_);
v___x_457_ = lean_array_uget_borrowed(v_buckets_443_, v___x_456_);
v___x_458_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_442_, v___x_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg___boxed(lean_object* v_m_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_m_459_, v_a_460_);
lean_dec_ref(v_a_460_);
lean_dec_ref(v_m_459_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(lean_object* v_msgData_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v___x_468_; lean_object* v_env_469_; uint8_t v___x_470_; lean_object* v_env_471_; lean_object* v___x_472_; lean_object* v_toCold_473_; lean_object* v_mctx_474_; lean_object* v_lctx_475_; lean_object* v_options_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_468_ = lean_st_ref_get(v___y_466_);
v_env_469_ = lean_ctor_get(v___x_468_, 0);
lean_inc_ref(v_env_469_);
lean_dec(v___x_468_);
v___x_470_ = 0;
v_env_471_ = l_Lean_Environment_setRecordingDeps(v_env_469_, v___x_470_);
v___x_472_ = lean_st_ref_get(v___y_464_);
v_toCold_473_ = lean_ctor_get(v___y_465_, 0);
v_mctx_474_ = lean_ctor_get(v___x_472_, 0);
lean_inc_ref(v_mctx_474_);
lean_dec(v___x_472_);
v_lctx_475_ = lean_ctor_get(v___y_463_, 2);
v_options_476_ = lean_ctor_get(v_toCold_473_, 2);
lean_inc_ref(v_options_476_);
lean_inc_ref(v_lctx_475_);
v___x_477_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_477_, 0, v_env_471_);
lean_ctor_set(v___x_477_, 1, v_mctx_474_);
lean_ctor_set(v___x_477_, 2, v_lctx_475_);
lean_ctor_set(v___x_477_, 3, v_options_476_);
v___x_478_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_478_, 0, v___x_477_);
lean_ctor_set(v___x_478_, 1, v_msgData_462_);
v___x_479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0___boxed(lean_object* v_msgData_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(v_msgData_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
return v_res_486_;
}
}
static double _init_l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_487_; double v___x_488_; 
v___x_487_ = lean_unsigned_to_nat(0u);
v___x_488_ = lean_float_of_nat(v___x_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(lean_object* v_cls_492_, lean_object* v_msg_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v_ref_499_; lean_object* v___x_500_; lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_546_; 
v_ref_499_ = lean_ctor_get(v___y_496_, 2);
v___x_500_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0_spec__0(v_msg_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_);
v_a_501_ = lean_ctor_get(v___x_500_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_546_ == 0)
{
v___x_503_ = v___x_500_;
v_isShared_504_ = v_isSharedCheck_546_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_dec(v___x_500_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_546_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v_traceState_506_; lean_object* v_env_507_; lean_object* v_nextMacroScope_508_; lean_object* v_ngen_509_; lean_object* v_auxDeclNGen_510_; lean_object* v_cache_511_; lean_object* v_recordedDeps_512_; lean_object* v_messages_513_; lean_object* v_infoState_514_; lean_object* v_snapshotTasks_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_545_; 
v___x_505_ = lean_st_ref_take(v___y_497_);
v_traceState_506_ = lean_ctor_get(v___x_505_, 4);
v_env_507_ = lean_ctor_get(v___x_505_, 0);
v_nextMacroScope_508_ = lean_ctor_get(v___x_505_, 1);
v_ngen_509_ = lean_ctor_get(v___x_505_, 2);
v_auxDeclNGen_510_ = lean_ctor_get(v___x_505_, 3);
v_cache_511_ = lean_ctor_get(v___x_505_, 5);
v_recordedDeps_512_ = lean_ctor_get(v___x_505_, 6);
v_messages_513_ = lean_ctor_get(v___x_505_, 7);
v_infoState_514_ = lean_ctor_get(v___x_505_, 8);
v_snapshotTasks_515_ = lean_ctor_get(v___x_505_, 9);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_505_);
if (v_isSharedCheck_545_ == 0)
{
v___x_517_ = v___x_505_;
v_isShared_518_ = v_isSharedCheck_545_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_snapshotTasks_515_);
lean_inc(v_infoState_514_);
lean_inc(v_messages_513_);
lean_inc(v_recordedDeps_512_);
lean_inc(v_cache_511_);
lean_inc(v_traceState_506_);
lean_inc(v_auxDeclNGen_510_);
lean_inc(v_ngen_509_);
lean_inc(v_nextMacroScope_508_);
lean_inc(v_env_507_);
lean_dec(v___x_505_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_545_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
uint64_t v_tid_519_; lean_object* v_traces_520_; lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_544_; 
v_tid_519_ = lean_ctor_get_uint64(v_traceState_506_, sizeof(void*)*1);
v_traces_520_ = lean_ctor_get(v_traceState_506_, 0);
v_isSharedCheck_544_ = !lean_is_exclusive(v_traceState_506_);
if (v_isSharedCheck_544_ == 0)
{
v___x_522_ = v_traceState_506_;
v_isShared_523_ = v_isSharedCheck_544_;
goto v_resetjp_521_;
}
else
{
lean_inc(v_traces_520_);
lean_dec(v_traceState_506_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_544_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
lean_object* v___x_524_; lean_object* v___x_525_; double v___x_526_; uint8_t v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_524_ = lean_box(0);
v___x_525_ = lean_box(0);
v___x_526_ = lean_float_once(&l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__0);
v___x_527_ = 0;
v___x_528_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__1));
v___x_529_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_529_, 0, v_cls_492_);
lean_ctor_set(v___x_529_, 1, v___x_525_);
lean_ctor_set(v___x_529_, 2, v___x_528_);
lean_ctor_set_float(v___x_529_, sizeof(void*)*3, v___x_526_);
lean_ctor_set_float(v___x_529_, sizeof(void*)*3 + 8, v___x_526_);
lean_ctor_set_uint8(v___x_529_, sizeof(void*)*3 + 16, v___x_527_);
v___x_530_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___closed__2));
v___x_531_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_531_, 0, v___x_529_);
lean_ctor_set(v___x_531_, 1, v_a_501_);
lean_ctor_set(v___x_531_, 2, v___x_530_);
lean_inc(v_ref_499_);
v___x_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_532_, 0, v_ref_499_);
lean_ctor_set(v___x_532_, 1, v___x_531_);
v___x_533_ = l_Lean_PersistentArray_push___redArg(v_traces_520_, v___x_532_);
if (v_isShared_523_ == 0)
{
lean_ctor_set(v___x_522_, 0, v___x_533_);
v___x_535_ = v___x_522_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_533_);
lean_ctor_set_uint64(v_reuseFailAlloc_543_, sizeof(void*)*1, v_tid_519_);
v___x_535_ = v_reuseFailAlloc_543_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_537_; 
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 4, v___x_535_);
v___x_537_ = v___x_517_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_env_507_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_nextMacroScope_508_);
lean_ctor_set(v_reuseFailAlloc_542_, 2, v_ngen_509_);
lean_ctor_set(v_reuseFailAlloc_542_, 3, v_auxDeclNGen_510_);
lean_ctor_set(v_reuseFailAlloc_542_, 4, v___x_535_);
lean_ctor_set(v_reuseFailAlloc_542_, 5, v_cache_511_);
lean_ctor_set(v_reuseFailAlloc_542_, 6, v_recordedDeps_512_);
lean_ctor_set(v_reuseFailAlloc_542_, 7, v_messages_513_);
lean_ctor_set(v_reuseFailAlloc_542_, 8, v_infoState_514_);
lean_ctor_set(v_reuseFailAlloc_542_, 9, v_snapshotTasks_515_);
v___x_537_ = v_reuseFailAlloc_542_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
lean_object* v___x_538_; lean_object* v___x_540_; 
v___x_538_ = lean_st_ref_put(v___y_497_, v___x_537_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v___x_524_);
v___x_540_ = v___x_503_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v___x_524_);
v___x_540_ = v_reuseFailAlloc_541_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
return v___x_540_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg___boxed(lean_object* v_cls_547_, lean_object* v_msg_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v_cls_547_, v_msg_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
lean_dec(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec(v___y_550_);
lean_dec_ref(v___y_549_);
return v_res_554_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(lean_object* v_a_555_, lean_object* v_x_556_){
_start:
{
if (lean_obj_tag(v_x_556_) == 0)
{
uint8_t v___x_557_; 
v___x_557_ = 0;
return v___x_557_;
}
else
{
lean_object* v_key_558_; lean_object* v_tail_559_; uint8_t v___x_560_; 
v_key_558_ = lean_ctor_get(v_x_556_, 0);
v_tail_559_ = lean_ctor_get(v_x_556_, 2);
v___x_560_ = l_Lean_Meta_Grind_SplitInfo_beq(v_key_558_, v_a_555_);
if (v___x_560_ == 0)
{
v_x_556_ = v_tail_559_;
goto _start;
}
else
{
return v___x_560_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg___boxed(lean_object* v_a_562_, lean_object* v_x_563_){
_start:
{
uint8_t v_res_564_; lean_object* v_r_565_; 
v_res_564_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_562_, v_x_563_);
lean_dec(v_x_563_);
lean_dec_ref(v_a_562_);
v_r_565_ = lean_box(v_res_564_);
return v_r_565_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(lean_object* v_x_566_, lean_object* v_x_567_){
_start:
{
if (lean_obj_tag(v_x_567_) == 0)
{
return v_x_566_;
}
else
{
lean_object* v_key_568_; lean_object* v_value_569_; lean_object* v_tail_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_593_; 
v_key_568_ = lean_ctor_get(v_x_567_, 0);
v_value_569_ = lean_ctor_get(v_x_567_, 1);
v_tail_570_ = lean_ctor_get(v_x_567_, 2);
v_isSharedCheck_593_ = !lean_is_exclusive(v_x_567_);
if (v_isSharedCheck_593_ == 0)
{
v___x_572_ = v_x_567_;
v_isShared_573_ = v_isSharedCheck_593_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_tail_570_);
lean_inc(v_value_569_);
lean_inc(v_key_568_);
lean_dec(v_x_567_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_593_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; uint64_t v___x_575_; uint64_t v___x_576_; uint64_t v___x_577_; uint64_t v_fold_578_; uint64_t v___x_579_; uint64_t v___x_580_; uint64_t v___x_581_; size_t v___x_582_; size_t v___x_583_; size_t v___x_584_; size_t v___x_585_; size_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_574_ = lean_array_get_size(v_x_566_);
v___x_575_ = l_Lean_Meta_Grind_SplitInfo_hash(v_key_568_);
v___x_576_ = 32ULL;
v___x_577_ = lean_uint64_shift_right(v___x_575_, v___x_576_);
v_fold_578_ = lean_uint64_xor(v___x_575_, v___x_577_);
v___x_579_ = 16ULL;
v___x_580_ = lean_uint64_shift_right(v_fold_578_, v___x_579_);
v___x_581_ = lean_uint64_xor(v_fold_578_, v___x_580_);
v___x_582_ = lean_uint64_to_usize(v___x_581_);
v___x_583_ = lean_usize_of_nat(v___x_574_);
v___x_584_ = ((size_t)1ULL);
v___x_585_ = lean_usize_sub(v___x_583_, v___x_584_);
v___x_586_ = lean_usize_land(v___x_582_, v___x_585_);
v___x_587_ = lean_array_uget_borrowed(v_x_566_, v___x_586_);
lean_inc(v___x_587_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 2, v___x_587_);
v___x_589_ = v___x_572_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_key_568_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_value_569_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v___x_587_);
v___x_589_ = v_reuseFailAlloc_592_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_590_; 
v___x_590_ = lean_array_uset(v_x_566_, v___x_586_, v___x_589_);
v_x_566_ = v___x_590_;
v_x_567_ = v_tail_570_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(lean_object* v_i_594_, lean_object* v_source_595_, lean_object* v_target_596_){
_start:
{
lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_597_ = lean_array_get_size(v_source_595_);
v___x_598_ = lean_nat_dec_lt(v_i_594_, v___x_597_);
if (v___x_598_ == 0)
{
lean_dec_ref(v_source_595_);
lean_dec(v_i_594_);
return v_target_596_;
}
else
{
lean_object* v_es_599_; lean_object* v___x_600_; lean_object* v_source_601_; lean_object* v_target_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v_es_599_ = lean_array_fget(v_source_595_, v_i_594_);
v___x_600_ = lean_box(0);
v_source_601_ = lean_array_fset(v_source_595_, v_i_594_, v___x_600_);
v_target_602_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(v_target_596_, v_es_599_);
v___x_603_ = lean_unsigned_to_nat(1u);
v___x_604_ = lean_nat_add(v_i_594_, v___x_603_);
lean_dec(v_i_594_);
v_i_594_ = v___x_604_;
v_source_595_ = v_source_601_;
v_target_596_ = v_target_602_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(lean_object* v_data_606_){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v_nbuckets_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_607_ = lean_array_get_size(v_data_606_);
v___x_608_ = lean_unsigned_to_nat(2u);
v_nbuckets_609_ = lean_nat_mul(v___x_607_, v___x_608_);
v___x_610_ = lean_unsigned_to_nat(0u);
v___x_611_ = lean_box(0);
v___x_612_ = lean_mk_array(v_nbuckets_609_, v___x_611_);
v___x_613_ = lean_array_propagate_mark(v_data_606_, v___x_612_);
v___x_614_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(v___x_610_, v_data_606_, v___x_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(lean_object* v_m_615_, lean_object* v_a_616_, lean_object* v_b_617_){
_start:
{
lean_object* v_size_618_; lean_object* v_buckets_619_; lean_object* v___x_620_; uint64_t v___x_621_; uint64_t v___x_622_; uint64_t v___x_623_; uint64_t v_fold_624_; uint64_t v___x_625_; uint64_t v___x_626_; uint64_t v___x_627_; size_t v___x_628_; size_t v___x_629_; size_t v___x_630_; size_t v___x_631_; size_t v___x_632_; lean_object* v_bkt_633_; uint8_t v___x_634_; 
v_size_618_ = lean_ctor_get(v_m_615_, 0);
v_buckets_619_ = lean_ctor_get(v_m_615_, 1);
v___x_620_ = lean_array_get_size(v_buckets_619_);
v___x_621_ = l_Lean_Meta_Grind_SplitInfo_hash(v_a_616_);
v___x_622_ = 32ULL;
v___x_623_ = lean_uint64_shift_right(v___x_621_, v___x_622_);
v_fold_624_ = lean_uint64_xor(v___x_621_, v___x_623_);
v___x_625_ = 16ULL;
v___x_626_ = lean_uint64_shift_right(v_fold_624_, v___x_625_);
v___x_627_ = lean_uint64_xor(v_fold_624_, v___x_626_);
v___x_628_ = lean_uint64_to_usize(v___x_627_);
v___x_629_ = lean_usize_of_nat(v___x_620_);
v___x_630_ = ((size_t)1ULL);
v___x_631_ = lean_usize_sub(v___x_629_, v___x_630_);
v___x_632_ = lean_usize_land(v___x_628_, v___x_631_);
v_bkt_633_ = lean_array_uget_borrowed(v_buckets_619_, v___x_632_);
v___x_634_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_616_, v_bkt_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_655_; 
lean_inc_ref(v_buckets_619_);
lean_inc(v_size_618_);
v_isSharedCheck_655_ = !lean_is_exclusive(v_m_615_);
if (v_isSharedCheck_655_ == 0)
{
lean_object* v_unused_656_; lean_object* v_unused_657_; 
v_unused_656_ = lean_ctor_get(v_m_615_, 1);
lean_dec(v_unused_656_);
v_unused_657_ = lean_ctor_get(v_m_615_, 0);
lean_dec(v_unused_657_);
v___x_636_ = v_m_615_;
v_isShared_637_ = v_isSharedCheck_655_;
goto v_resetjp_635_;
}
else
{
lean_dec(v_m_615_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_655_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_638_; lean_object* v_size_x27_639_; lean_object* v___x_640_; lean_object* v_buckets_x27_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_638_ = lean_unsigned_to_nat(1u);
v_size_x27_639_ = lean_nat_add(v_size_618_, v___x_638_);
lean_dec(v_size_618_);
lean_inc(v_bkt_633_);
v___x_640_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_640_, 0, v_a_616_);
lean_ctor_set(v___x_640_, 1, v_b_617_);
lean_ctor_set(v___x_640_, 2, v_bkt_633_);
v_buckets_x27_641_ = lean_array_uset(v_buckets_619_, v___x_632_, v___x_640_);
v___x_642_ = lean_unsigned_to_nat(4u);
v___x_643_ = lean_nat_mul(v_size_x27_639_, v___x_642_);
v___x_644_ = lean_unsigned_to_nat(3u);
v___x_645_ = lean_nat_div(v___x_643_, v___x_644_);
lean_dec(v___x_643_);
v___x_646_ = lean_array_get_size(v_buckets_x27_641_);
v___x_647_ = lean_nat_dec_le(v___x_645_, v___x_646_);
lean_dec(v___x_645_);
if (v___x_647_ == 0)
{
lean_object* v_val_648_; lean_object* v___x_650_; 
v_val_648_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(v_buckets_x27_641_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 1, v_val_648_);
lean_ctor_set(v___x_636_, 0, v_size_x27_639_);
v___x_650_ = v___x_636_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_size_x27_639_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_val_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
else
{
lean_object* v___x_653_; 
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 1, v_buckets_x27_641_);
lean_ctor_set(v___x_636_, 0, v_size_x27_639_);
v___x_653_ = v___x_636_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_size_x27_639_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_buckets_x27_641_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
}
else
{
lean_dec(v_b_617_);
lean_dec_ref(v_a_616_);
return v_m_615_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(lean_object* v_ctx_658_, lean_object* v_val_659_, lean_object* v___x_660_, lean_object* v___x_661_, lean_object* v_as_x27_662_, lean_object* v_b_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
if (lean_obj_tag(v_as_x27_662_) == 0)
{
lean_object* v___x_675_; 
lean_dec(v___x_661_);
lean_dec_ref(v___x_660_);
lean_dec_ref(v_val_659_);
lean_dec_ref(v_ctx_658_);
v___x_675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_675_, 0, v_b_663_);
return v___x_675_;
}
else
{
lean_object* v_head_676_; lean_object* v_tail_677_; lean_object* v_eqAssignment_678_; lean_object* v_arg_679_; lean_object* v___x_680_; 
v_head_676_ = lean_ctor_get(v_as_x27_662_, 0);
v_tail_677_ = lean_ctor_get(v_as_x27_662_, 1);
v_eqAssignment_678_ = lean_ctor_get(v_ctx_658_, 2);
v_arg_679_ = lean_ctor_get(v_head_676_, 0);
lean_inc_ref(v_eqAssignment_678_);
lean_inc(v___y_673_);
lean_inc_ref(v___y_672_);
lean_inc(v___y_671_);
lean_inc_ref(v___y_670_);
lean_inc(v___y_669_);
lean_inc_ref(v___y_668_);
lean_inc(v___y_667_);
lean_inc_ref(v___y_666_);
lean_inc(v___y_665_);
lean_inc(v___y_664_);
lean_inc_ref(v_arg_679_);
lean_inc_ref(v_val_659_);
v___x_680_ = lean_apply_13(v_eqAssignment_678_, v_val_659_, v_arg_679_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, lean_box(0));
if (lean_obj_tag(v___x_680_) == 0)
{
lean_object* v_a_681_; uint8_t v___x_682_; 
v_a_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_a_681_);
lean_dec_ref_known(v___x_680_, 1);
v___x_682_ = lean_unbox(v_a_681_);
lean_dec(v_a_681_);
if (v___x_682_ == 0)
{
v_as_x27_662_ = v_tail_677_;
goto _start;
}
else
{
lean_object* v___x_684_; 
lean_inc_ref(v_arg_679_);
lean_inc_ref(v_val_659_);
v___x_684_ = l_Lean_Meta_Grind_hasSameType(v_val_659_, v_arg_679_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
if (lean_obj_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; uint8_t v___x_686_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
lean_inc(v_a_685_);
lean_dec_ref_known(v___x_684_, 1);
v___x_686_ = lean_unbox(v_a_685_);
lean_dec(v_a_685_);
if (v___x_686_ == 0)
{
v_as_x27_662_ = v_tail_677_;
goto _start;
}
else
{
lean_object* v___x_688_; 
lean_inc(v___x_661_);
lean_inc(v_head_676_);
lean_inc_ref(v___x_660_);
v___x_688_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkCandidate___redArg(v___x_660_, v_head_676_, v___x_661_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
if (lean_obj_tag(v___x_688_) == 0)
{
lean_object* v_a_689_; lean_object* v___x_690_; lean_object* v___x_691_; 
v_a_689_ = lean_ctor_get(v___x_688_, 0);
lean_inc(v_a_689_);
lean_dec_ref_known(v___x_688_, 1);
v___x_690_ = lean_box(0);
v___x_691_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(v_b_663_, v_a_689_, v___x_690_);
v_as_x27_662_ = v_tail_677_;
v_b_663_ = v___x_691_;
goto _start;
}
else
{
lean_object* v_a_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_700_; 
lean_dec_ref(v_b_663_);
lean_dec(v___x_661_);
lean_dec_ref(v___x_660_);
lean_dec_ref(v_val_659_);
lean_dec_ref(v_ctx_658_);
v_a_693_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_700_ == 0)
{
v___x_695_ = v___x_688_;
v_isShared_696_ = v_isSharedCheck_700_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_a_693_);
lean_dec(v___x_688_);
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
lean_dec_ref(v_b_663_);
lean_dec(v___x_661_);
lean_dec_ref(v___x_660_);
lean_dec_ref(v_val_659_);
lean_dec_ref(v_ctx_658_);
v_a_701_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_708_ == 0)
{
v___x_703_ = v___x_684_;
v_isShared_704_ = v_isSharedCheck_708_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_a_701_);
lean_dec(v___x_684_);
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
}
else
{
lean_object* v_a_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_716_; 
lean_dec_ref(v_b_663_);
lean_dec(v___x_661_);
lean_dec_ref(v___x_660_);
lean_dec_ref(v_val_659_);
lean_dec_ref(v_ctx_658_);
v_a_709_ = lean_ctor_get(v___x_680_, 0);
v_isSharedCheck_716_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_716_ == 0)
{
v___x_711_ = v___x_680_;
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_a_709_);
lean_dec(v___x_680_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v___x_714_; 
if (v_isShared_712_ == 0)
{
v___x_714_ = v___x_711_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_a_709_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg___boxed(lean_object** _args){
lean_object* v_ctx_717_ = _args[0];
lean_object* v_val_718_ = _args[1];
lean_object* v___x_719_ = _args[2];
lean_object* v___x_720_ = _args[3];
lean_object* v_as_x27_721_ = _args[4];
lean_object* v_b_722_ = _args[5];
lean_object* v___y_723_ = _args[6];
lean_object* v___y_724_ = _args[7];
lean_object* v___y_725_ = _args[8];
lean_object* v___y_726_ = _args[9];
lean_object* v___y_727_ = _args[10];
lean_object* v___y_728_ = _args[11];
lean_object* v___y_729_ = _args[12];
lean_object* v___y_730_ = _args[13];
lean_object* v___y_731_ = _args[14];
lean_object* v___y_732_ = _args[15];
lean_object* v___y_733_ = _args[16];
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_717_, v_val_718_, v___x_719_, v___x_720_, v_as_x27_721_, v_b_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_);
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec(v___y_723_);
lean_dec(v_as_x27_721_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(lean_object* v_a_735_, lean_object* v_b_736_, lean_object* v_x_737_){
_start:
{
if (lean_obj_tag(v_x_737_) == 0)
{
lean_dec(v_b_736_);
lean_dec_ref(v_a_735_);
return v_x_737_;
}
else
{
lean_object* v_key_738_; lean_object* v_value_739_; lean_object* v_tail_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_752_; 
v_key_738_ = lean_ctor_get(v_x_737_, 0);
v_value_739_ = lean_ctor_get(v_x_737_, 1);
v_tail_740_ = lean_ctor_get(v_x_737_, 2);
v_isSharedCheck_752_ = !lean_is_exclusive(v_x_737_);
if (v_isSharedCheck_752_ == 0)
{
v___x_742_ = v_x_737_;
v_isShared_743_ = v_isSharedCheck_752_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_tail_740_);
lean_inc(v_value_739_);
lean_inc(v_key_738_);
lean_dec(v_x_737_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_752_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
uint8_t v___x_744_; 
v___x_744_ = lean_expr_eqv(v_key_738_, v_a_735_);
if (v___x_744_ == 0)
{
lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_745_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_735_, v_b_736_, v_tail_740_);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 2, v___x_745_);
v___x_747_ = v___x_742_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_key_738_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v_value_739_);
lean_ctor_set(v_reuseFailAlloc_748_, 2, v___x_745_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
return v___x_747_;
}
}
else
{
lean_object* v___x_750_; 
lean_dec(v_value_739_);
lean_dec(v_key_738_);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 1, v_b_736_);
lean_ctor_set(v___x_742_, 0, v_a_735_);
v___x_750_ = v___x_742_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v_a_735_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v_b_736_);
lean_ctor_set(v_reuseFailAlloc_751_, 2, v_tail_740_);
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
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(lean_object* v_a_753_, lean_object* v_x_754_){
_start:
{
if (lean_obj_tag(v_x_754_) == 0)
{
uint8_t v___x_755_; 
v___x_755_ = 0;
return v___x_755_;
}
else
{
lean_object* v_key_756_; lean_object* v_tail_757_; uint8_t v___x_758_; 
v_key_756_ = lean_ctor_get(v_x_754_, 0);
v_tail_757_ = lean_ctor_get(v_x_754_, 2);
v___x_758_ = lean_expr_eqv(v_key_756_, v_a_753_);
if (v___x_758_ == 0)
{
v_x_754_ = v_tail_757_;
goto _start;
}
else
{
return v___x_758_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg___boxed(lean_object* v_a_760_, lean_object* v_x_761_){
_start:
{
uint8_t v_res_762_; lean_object* v_r_763_; 
v_res_762_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_760_, v_x_761_);
lean_dec(v_x_761_);
lean_dec_ref(v_a_760_);
v_r_763_ = lean_box(v_res_762_);
return v_r_763_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(lean_object* v_x_764_, lean_object* v_x_765_){
_start:
{
if (lean_obj_tag(v_x_765_) == 0)
{
return v_x_764_;
}
else
{
lean_object* v_key_766_; lean_object* v_value_767_; lean_object* v_tail_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_791_; 
v_key_766_ = lean_ctor_get(v_x_765_, 0);
v_value_767_ = lean_ctor_get(v_x_765_, 1);
v_tail_768_ = lean_ctor_get(v_x_765_, 2);
v_isSharedCheck_791_ = !lean_is_exclusive(v_x_765_);
if (v_isSharedCheck_791_ == 0)
{
v___x_770_ = v_x_765_;
v_isShared_771_ = v_isSharedCheck_791_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_tail_768_);
lean_inc(v_value_767_);
lean_inc(v_key_766_);
lean_dec(v_x_765_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_791_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_772_; uint64_t v___x_773_; uint64_t v___x_774_; uint64_t v___x_775_; uint64_t v_fold_776_; uint64_t v___x_777_; uint64_t v___x_778_; uint64_t v___x_779_; size_t v___x_780_; size_t v___x_781_; size_t v___x_782_; size_t v___x_783_; size_t v___x_784_; lean_object* v___x_785_; lean_object* v___x_787_; 
v___x_772_ = lean_array_get_size(v_x_764_);
v___x_773_ = l_Lean_Expr_hash(v_key_766_);
v___x_774_ = 32ULL;
v___x_775_ = lean_uint64_shift_right(v___x_773_, v___x_774_);
v_fold_776_ = lean_uint64_xor(v___x_773_, v___x_775_);
v___x_777_ = 16ULL;
v___x_778_ = lean_uint64_shift_right(v_fold_776_, v___x_777_);
v___x_779_ = lean_uint64_xor(v_fold_776_, v___x_778_);
v___x_780_ = lean_uint64_to_usize(v___x_779_);
v___x_781_ = lean_usize_of_nat(v___x_772_);
v___x_782_ = ((size_t)1ULL);
v___x_783_ = lean_usize_sub(v___x_781_, v___x_782_);
v___x_784_ = lean_usize_land(v___x_780_, v___x_783_);
v___x_785_ = lean_array_uget_borrowed(v_x_764_, v___x_784_);
lean_inc(v___x_785_);
if (v_isShared_771_ == 0)
{
lean_ctor_set(v___x_770_, 2, v___x_785_);
v___x_787_ = v___x_770_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_key_766_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_value_767_);
lean_ctor_set(v_reuseFailAlloc_790_, 2, v___x_785_);
v___x_787_ = v_reuseFailAlloc_790_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
lean_object* v___x_788_; 
v___x_788_ = lean_array_uset(v_x_764_, v___x_784_, v___x_787_);
v_x_764_ = v___x_788_;
v_x_765_ = v_tail_768_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(lean_object* v_i_792_, lean_object* v_source_793_, lean_object* v_target_794_){
_start:
{
lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_795_ = lean_array_get_size(v_source_793_);
v___x_796_ = lean_nat_dec_lt(v_i_792_, v___x_795_);
if (v___x_796_ == 0)
{
lean_dec_ref(v_source_793_);
lean_dec(v_i_792_);
return v_target_794_;
}
else
{
lean_object* v_es_797_; lean_object* v___x_798_; lean_object* v_source_799_; lean_object* v_target_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v_es_797_ = lean_array_fget(v_source_793_, v_i_792_);
v___x_798_ = lean_box(0);
v_source_799_ = lean_array_fset(v_source_793_, v_i_792_, v___x_798_);
v_target_800_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(v_target_794_, v_es_797_);
v___x_801_ = lean_unsigned_to_nat(1u);
v___x_802_ = lean_nat_add(v_i_792_, v___x_801_);
lean_dec(v_i_792_);
v_i_792_ = v___x_802_;
v_source_793_ = v_source_799_;
v_target_794_ = v_target_800_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(lean_object* v_data_804_){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v_nbuckets_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_805_ = lean_array_get_size(v_data_804_);
v___x_806_ = lean_unsigned_to_nat(2u);
v_nbuckets_807_ = lean_nat_mul(v___x_805_, v___x_806_);
v___x_808_ = lean_unsigned_to_nat(0u);
v___x_809_ = lean_box(0);
v___x_810_ = lean_mk_array(v_nbuckets_807_, v___x_809_);
v___x_811_ = lean_array_propagate_mark(v_data_804_, v___x_810_);
v___x_812_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(v___x_808_, v_data_804_, v___x_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(lean_object* v_m_813_, lean_object* v_a_814_, lean_object* v_b_815_){
_start:
{
lean_object* v_size_816_; lean_object* v_buckets_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_860_; 
v_size_816_ = lean_ctor_get(v_m_813_, 0);
v_buckets_817_ = lean_ctor_get(v_m_813_, 1);
v_isSharedCheck_860_ = !lean_is_exclusive(v_m_813_);
if (v_isSharedCheck_860_ == 0)
{
v___x_819_ = v_m_813_;
v_isShared_820_ = v_isSharedCheck_860_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_buckets_817_);
lean_inc(v_size_816_);
lean_dec(v_m_813_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_860_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_821_; uint64_t v___x_822_; uint64_t v___x_823_; uint64_t v___x_824_; uint64_t v_fold_825_; uint64_t v___x_826_; uint64_t v___x_827_; uint64_t v___x_828_; size_t v___x_829_; size_t v___x_830_; size_t v___x_831_; size_t v___x_832_; size_t v___x_833_; lean_object* v_bkt_834_; uint8_t v___x_835_; 
v___x_821_ = lean_array_get_size(v_buckets_817_);
v___x_822_ = l_Lean_Expr_hash(v_a_814_);
v___x_823_ = 32ULL;
v___x_824_ = lean_uint64_shift_right(v___x_822_, v___x_823_);
v_fold_825_ = lean_uint64_xor(v___x_822_, v___x_824_);
v___x_826_ = 16ULL;
v___x_827_ = lean_uint64_shift_right(v_fold_825_, v___x_826_);
v___x_828_ = lean_uint64_xor(v_fold_825_, v___x_827_);
v___x_829_ = lean_uint64_to_usize(v___x_828_);
v___x_830_ = lean_usize_of_nat(v___x_821_);
v___x_831_ = ((size_t)1ULL);
v___x_832_ = lean_usize_sub(v___x_830_, v___x_831_);
v___x_833_ = lean_usize_land(v___x_829_, v___x_832_);
v_bkt_834_ = lean_array_uget_borrowed(v_buckets_817_, v___x_833_);
v___x_835_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_814_, v_bkt_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; lean_object* v_size_x27_837_; lean_object* v___x_838_; lean_object* v_buckets_x27_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; uint8_t v___x_845_; 
v___x_836_ = lean_unsigned_to_nat(1u);
v_size_x27_837_ = lean_nat_add(v_size_816_, v___x_836_);
lean_dec(v_size_816_);
lean_inc(v_bkt_834_);
v___x_838_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_838_, 0, v_a_814_);
lean_ctor_set(v___x_838_, 1, v_b_815_);
lean_ctor_set(v___x_838_, 2, v_bkt_834_);
v_buckets_x27_839_ = lean_array_uset(v_buckets_817_, v___x_833_, v___x_838_);
v___x_840_ = lean_unsigned_to_nat(4u);
v___x_841_ = lean_nat_mul(v_size_x27_837_, v___x_840_);
v___x_842_ = lean_unsigned_to_nat(3u);
v___x_843_ = lean_nat_div(v___x_841_, v___x_842_);
lean_dec(v___x_841_);
v___x_844_ = lean_array_get_size(v_buckets_x27_839_);
v___x_845_ = lean_nat_dec_le(v___x_843_, v___x_844_);
lean_dec(v___x_843_);
if (v___x_845_ == 0)
{
lean_object* v_val_846_; lean_object* v___x_848_; 
v_val_846_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(v_buckets_x27_839_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v_val_846_);
lean_ctor_set(v___x_819_, 0, v_size_x27_837_);
v___x_848_ = v___x_819_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_size_x27_837_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_val_846_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
else
{
lean_object* v___x_851_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v_buckets_x27_839_);
lean_ctor_set(v___x_819_, 0, v_size_x27_837_);
v___x_851_ = v___x_819_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v_size_x27_837_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v_buckets_x27_839_);
v___x_851_ = v_reuseFailAlloc_852_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
return v___x_851_;
}
}
}
else
{
lean_object* v___x_853_; lean_object* v_buckets_x27_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_858_; 
lean_inc(v_bkt_834_);
v___x_853_ = lean_box(0);
v_buckets_x27_854_ = lean_array_uset(v_buckets_817_, v___x_833_, v___x_853_);
v___x_855_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_814_, v_b_815_, v_bkt_834_);
v___x_856_ = lean_array_uset(v_buckets_x27_854_, v___x_833_, v___x_855_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v___x_856_);
v___x_858_ = v___x_819_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v_size_816_);
lean_ctor_set(v_reuseFailAlloc_859_, 1, v___x_856_);
v___x_858_ = v_reuseFailAlloc_859_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
return v___x_858_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(lean_object* v_val_861_, lean_object* v_x_862_){
_start:
{
if (lean_obj_tag(v_x_862_) == 0)
{
uint8_t v___x_863_; 
v___x_863_ = 0;
return v___x_863_;
}
else
{
lean_object* v_head_864_; lean_object* v_tail_865_; lean_object* v_arg_866_; size_t v___x_867_; size_t v___x_868_; uint8_t v___x_869_; 
v_head_864_ = lean_ctor_get(v_x_862_, 0);
v_tail_865_ = lean_ctor_get(v_x_862_, 1);
v_arg_866_ = lean_ctor_get(v_head_864_, 0);
v___x_867_ = lean_ptr_addr(v_val_861_);
v___x_868_ = lean_ptr_addr(v_arg_866_);
v___x_869_ = lean_usize_dec_eq(v___x_867_, v___x_868_);
if (v___x_869_ == 0)
{
v_x_862_ = v_tail_865_;
goto _start;
}
else
{
return v___x_869_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3___boxed(lean_object* v_val_871_, lean_object* v_x_872_){
_start:
{
uint8_t v_res_873_; lean_object* v_r_874_; 
v_res_873_ = l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(v_val_871_, v_x_872_);
lean_dec(v_x_872_);
lean_dec_ref(v_val_871_);
v_r_874_ = lean_box(v_res_873_);
return v_r_874_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6(void){
_start:
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_885_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3));
v___x_886_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5));
v___x_887_ = l_Lean_Name_append(v___x_886_, v___x_885_);
return v___x_887_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_889_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__7));
v___x_890_ = l_Lean_stringToMessageData(v___x_889_);
return v___x_890_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10(void){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_892_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__9));
v___x_893_ = l_Lean_stringToMessageData(v___x_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(lean_object* v_e_894_, lean_object* v_ctx_895_, lean_object* v___x_896_, lean_object* v_as_897_, size_t v_sz_898_, size_t v_i_899_, lean_object* v_b_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
lean_object* v_a_913_; uint8_t v___x_917_; 
v___x_917_ = lean_usize_dec_lt(v_i_899_, v_sz_898_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; 
lean_dec_ref(v___x_896_);
lean_dec_ref(v_ctx_895_);
lean_dec_ref(v_e_894_);
v___x_918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_918_, 0, v_b_900_);
return v___x_918_;
}
else
{
lean_object* v_snd_919_; lean_object* v_fst_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_1032_; 
v_snd_919_ = lean_ctor_get(v_b_900_, 1);
v_fst_920_ = lean_ctor_get(v_b_900_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_b_900_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_922_ = v_b_900_;
v_isShared_923_ = v_isSharedCheck_1032_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_snd_919_);
lean_inc(v_fst_920_);
lean_dec(v_b_900_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_1032_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v_fst_924_; lean_object* v_snd_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_1031_; 
v_fst_924_ = lean_ctor_get(v_snd_919_, 0);
v_snd_925_ = lean_ctor_get(v_snd_919_, 1);
v_isSharedCheck_1031_ = !lean_is_exclusive(v_snd_919_);
if (v_isSharedCheck_1031_ == 0)
{
v___x_927_ = v_snd_919_;
v_isShared_928_ = v_isSharedCheck_1031_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_snd_925_);
lean_inc(v_fst_924_);
lean_dec(v_snd_919_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_1031_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v_map_930_; lean_object* v_candidates_931_; lean_object* v_a_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
v_a_940_ = lean_array_uget_borrowed(v_as_897_, v_i_899_);
v___x_941_ = lean_st_ref_get(v___y_901_);
v___x_942_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v___x_941_, v_a_940_);
lean_dec(v___x_941_);
if (lean_obj_tag(v___x_942_) == 1)
{
lean_object* v_val_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_1028_; 
v_val_943_ = lean_ctor_get(v___x_942_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_942_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_945_ = v___x_942_;
v_isShared_946_ = v_isSharedCheck_1028_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_val_943_);
lean_dec(v___x_942_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_1028_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___y_952_; lean_object* v___y_953_; lean_object* v___y_954_; lean_object* v___y_955_; lean_object* v___y_956_; lean_object* v___y_957_; lean_object* v_hasTheoryVar_987_; lean_object* v___x_988_; 
v_hasTheoryVar_987_ = lean_ctor_get(v_ctx_895_, 1);
lean_inc_ref(v_hasTheoryVar_987_);
lean_inc(v___y_910_);
lean_inc_ref(v___y_909_);
lean_inc(v___y_908_);
lean_inc_ref(v___y_907_);
lean_inc(v___y_906_);
lean_inc_ref(v___y_905_);
lean_inc(v___y_904_);
lean_inc_ref(v___y_903_);
lean_inc(v___y_902_);
lean_inc(v___y_901_);
lean_inc(v_val_943_);
v___x_988_ = lean_apply_12(v_hasTheoryVar_987_, v_val_943_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, lean_box(0));
if (lean_obj_tag(v___x_988_) == 0)
{
lean_object* v_a_989_; uint8_t v___x_990_; 
v_a_989_ = lean_ctor_get(v___x_988_, 0);
lean_inc(v_a_989_);
lean_dec_ref_known(v___x_988_, 1);
v___x_990_ = lean_unbox(v_a_989_);
lean_dec(v_a_989_);
if (v___x_990_ == 0)
{
lean_del_object(v___x_945_);
lean_dec(v_val_943_);
v_map_930_ = v_fst_920_;
v_candidates_931_ = v_fst_924_;
goto v___jp_929_;
}
else
{
lean_object* v_toCold_991_; lean_object* v_options_992_; uint8_t v_hasTrace_993_; 
v_toCold_991_ = lean_ctor_get(v___y_909_, 0);
v_options_992_ = lean_ctor_get(v_toCold_991_, 2);
v_hasTrace_993_ = lean_ctor_get_uint8(v_options_992_, sizeof(void*)*1);
if (v_hasTrace_993_ == 0)
{
lean_del_object(v___x_945_);
v___y_948_ = v___y_901_;
v___y_949_ = v___y_902_;
v___y_950_ = v___y_903_;
v___y_951_ = v___y_904_;
v___y_952_ = v___y_905_;
v___y_953_ = v___y_906_;
v___y_954_ = v___y_907_;
v___y_955_ = v___y_908_;
v___y_956_ = v___y_909_;
v___y_957_ = v___y_910_;
goto v___jp_947_;
}
else
{
lean_object* v_inheritedTraceOptions_994_; lean_object* v___x_995_; lean_object* v___x_996_; uint8_t v___x_997_; 
v_inheritedTraceOptions_994_ = lean_ctor_get(v_toCold_991_, 11);
v___x_995_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__3));
v___x_996_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__6);
v___x_997_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_994_, v_options_992_, v___x_996_);
if (v___x_997_ == 0)
{
lean_del_object(v___x_945_);
v___y_948_ = v___y_901_;
v___y_949_ = v___y_902_;
v___y_950_ = v___y_903_;
v___y_951_ = v___y_904_;
v___y_952_ = v___y_905_;
v___y_953_ = v___y_906_;
v___y_954_ = v___y_907_;
v___y_955_ = v___y_908_;
v___y_956_ = v___y_909_;
v___y_957_ = v___y_910_;
goto v___jp_947_;
}
else
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1007_; 
lean_inc(v_val_943_);
v___x_998_ = l_Lean_MessageData_ofExpr(v_val_943_);
v___x_999_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__8);
v___x_1000_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_998_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
lean_inc_ref(v___x_896_);
v___x_1001_ = l_Lean_MessageData_ofExpr(v___x_896_);
v___x_1002_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1000_);
lean_ctor_set(v___x_1002_, 1, v___x_1001_);
v___x_1003_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__10);
v___x_1004_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1002_);
lean_ctor_set(v___x_1004_, 1, v___x_1003_);
v___x_1005_ = l_Nat_reprFast(v_snd_925_);
if (v_isShared_946_ == 0)
{
lean_ctor_set_tag(v___x_945_, 3);
lean_ctor_set(v___x_945_, 0, v___x_1005_);
v___x_1007_ = v___x_945_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v___x_1005_);
v___x_1007_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1008_ = l_Lean_MessageData_ofFormat(v___x_1007_);
v___x_1009_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1004_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v___x_995_, v___x_1009_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
if (lean_obj_tag(v___x_1010_) == 0)
{
lean_dec_ref_known(v___x_1010_, 1);
v___y_948_ = v___y_901_;
v___y_949_ = v___y_902_;
v___y_950_ = v___y_903_;
v___y_951_ = v___y_904_;
v___y_952_ = v___y_905_;
v___y_953_ = v___y_906_;
v___y_954_ = v___y_907_;
v___y_955_ = v___y_908_;
v___y_956_ = v___y_909_;
v___y_957_ = v___y_910_;
goto v___jp_947_;
}
else
{
lean_object* v_a_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1018_; 
lean_dec(v_val_943_);
lean_del_object(v___x_927_);
lean_dec(v_snd_925_);
lean_dec(v_fst_924_);
lean_del_object(v___x_922_);
lean_dec(v_fst_920_);
lean_dec_ref(v___x_896_);
lean_dec_ref(v_ctx_895_);
lean_dec_ref(v_e_894_);
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1018_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_1013_ = v___x_1010_;
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_a_1011_);
lean_dec(v___x_1010_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1016_; 
if (v_isShared_1014_ == 0)
{
v___x_1016_ = v___x_1013_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_a_1011_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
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
lean_object* v_a_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1027_; 
lean_del_object(v___x_945_);
lean_dec(v_val_943_);
lean_del_object(v___x_927_);
lean_dec(v_snd_925_);
lean_dec(v_fst_924_);
lean_del_object(v___x_922_);
lean_dec(v_fst_920_);
lean_dec_ref(v___x_896_);
lean_dec_ref(v_ctx_895_);
lean_dec_ref(v_e_894_);
v_a_1020_ = lean_ctor_get(v___x_988_, 0);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___x_988_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1022_ = v___x_988_;
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_a_1020_);
lean_dec(v___x_988_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1025_; 
if (v_isShared_1023_ == 0)
{
v___x_1025_ = v___x_1022_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_a_1020_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
}
v___jp_947_:
{
lean_object* v___x_958_; lean_object* v___x_959_; 
lean_inc_ref(v_e_894_);
lean_inc(v_val_943_);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v_val_943_);
lean_ctor_set(v___x_958_, 1, v_e_894_);
v___x_959_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey(v_e_894_, v_snd_925_, v___y_954_, v___y_955_, v___y_956_, v___y_957_);
if (lean_obj_tag(v___x_959_) == 0)
{
lean_object* v_a_960_; lean_object* v___x_961_; 
v_a_960_ = lean_ctor_get(v___x_959_, 0);
lean_inc(v_a_960_);
lean_dec_ref_known(v___x_959_, 1);
v___x_961_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_fst_920_, v_a_960_);
if (lean_obj_tag(v___x_961_) == 1)
{
lean_object* v_val_962_; uint8_t v___x_963_; 
v_val_962_ = lean_ctor_get(v___x_961_, 0);
lean_inc(v_val_962_);
lean_dec_ref_known(v___x_961_, 1);
v___x_963_ = l_List_any___at___00Lean_Meta_Grind_mbtc_spec__3(v_val_943_, v_val_962_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; 
lean_inc(v_snd_925_);
lean_inc_ref(v___x_958_);
lean_inc_ref(v_ctx_895_);
v___x_964_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_895_, v_val_943_, v___x_958_, v_snd_925_, v_val_962_, v_fst_924_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_);
if (lean_obj_tag(v___x_964_) == 0)
{
lean_object* v_a_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v_a_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_a_965_);
lean_dec_ref_known(v___x_964_, 1);
v___x_966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_966_, 0, v___x_958_);
lean_ctor_set(v___x_966_, 1, v_val_962_);
v___x_967_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_fst_920_, v_a_960_, v___x_966_);
v_map_930_ = v___x_967_;
v_candidates_931_ = v_a_965_;
goto v___jp_929_;
}
else
{
lean_object* v_a_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_975_; 
lean_dec(v_val_962_);
lean_dec(v_a_960_);
lean_dec_ref_known(v___x_958_, 2);
lean_del_object(v___x_927_);
lean_dec(v_snd_925_);
lean_del_object(v___x_922_);
lean_dec(v_fst_920_);
lean_dec_ref(v___x_896_);
lean_dec_ref(v_ctx_895_);
lean_dec_ref(v_e_894_);
v_a_968_ = lean_ctor_get(v___x_964_, 0);
v_isSharedCheck_975_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_975_ == 0)
{
v___x_970_ = v___x_964_;
v_isShared_971_ = v_isSharedCheck_975_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_a_968_);
lean_dec(v___x_964_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_975_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_973_; 
if (v_isShared_971_ == 0)
{
v___x_973_ = v___x_970_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_a_968_);
v___x_973_ = v_reuseFailAlloc_974_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
return v___x_973_;
}
}
}
}
else
{
lean_dec(v_val_962_);
lean_dec(v_a_960_);
lean_dec_ref_known(v___x_958_, 2);
lean_dec(v_val_943_);
v_map_930_ = v_fst_920_;
v_candidates_931_ = v_fst_924_;
goto v___jp_929_;
}
}
else
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
lean_dec(v___x_961_);
lean_dec(v_val_943_);
v___x_976_ = lean_box(0);
v___x_977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_958_);
lean_ctor_set(v___x_977_, 1, v___x_976_);
v___x_978_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_fst_920_, v_a_960_, v___x_977_);
v_map_930_ = v___x_978_;
v_candidates_931_ = v_fst_924_;
goto v___jp_929_;
}
}
else
{
lean_object* v_a_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_986_; 
lean_dec_ref_known(v___x_958_, 2);
lean_dec(v_val_943_);
lean_del_object(v___x_927_);
lean_dec(v_snd_925_);
lean_dec(v_fst_924_);
lean_del_object(v___x_922_);
lean_dec(v_fst_920_);
lean_dec_ref(v___x_896_);
lean_dec_ref(v_ctx_895_);
lean_dec_ref(v_e_894_);
v_a_979_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_986_ == 0)
{
v___x_981_ = v___x_959_;
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_a_979_);
lean_dec(v___x_959_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_984_; 
if (v_isShared_982_ == 0)
{
v___x_984_ = v___x_981_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_a_979_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
}
}
else
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
lean_dec(v___x_942_);
lean_del_object(v___x_927_);
lean_del_object(v___x_922_);
v___x_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1029_, 0, v_fst_924_);
lean_ctor_set(v___x_1029_, 1, v_snd_925_);
v___x_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1030_, 0, v_fst_920_);
lean_ctor_set(v___x_1030_, 1, v___x_1029_);
v_a_913_ = v___x_1030_;
goto v___jp_912_;
}
v___jp_929_:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_nat_add(v_snd_925_, v___x_932_);
lean_dec(v_snd_925_);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 1, v___x_933_);
lean_ctor_set(v___x_927_, 0, v_candidates_931_);
v___x_935_ = v___x_927_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_candidates_931_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v___x_933_);
v___x_935_ = v_reuseFailAlloc_939_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
lean_object* v___x_937_; 
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 1, v___x_935_);
lean_ctor_set(v___x_922_, 0, v_map_930_);
v___x_937_ = v___x_922_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v_map_930_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v___x_935_);
v___x_937_ = v_reuseFailAlloc_938_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
v_a_913_ = v___x_937_;
goto v___jp_912_;
}
}
}
}
}
}
v___jp_912_:
{
size_t v___x_914_; size_t v___x_915_; 
v___x_914_ = ((size_t)1ULL);
v___x_915_ = lean_usize_add(v_i_899_, v___x_914_);
v_i_899_ = v___x_915_;
v_b_900_ = v_a_913_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___boxed(lean_object** _args){
lean_object* v_e_1033_ = _args[0];
lean_object* v_ctx_1034_ = _args[1];
lean_object* v___x_1035_ = _args[2];
lean_object* v_as_1036_ = _args[3];
lean_object* v_sz_1037_ = _args[4];
lean_object* v_i_1038_ = _args[5];
lean_object* v_b_1039_ = _args[6];
lean_object* v___y_1040_ = _args[7];
lean_object* v___y_1041_ = _args[8];
lean_object* v___y_1042_ = _args[9];
lean_object* v___y_1043_ = _args[10];
lean_object* v___y_1044_ = _args[11];
lean_object* v___y_1045_ = _args[12];
lean_object* v___y_1046_ = _args[13];
lean_object* v___y_1047_ = _args[14];
lean_object* v___y_1048_ = _args[15];
lean_object* v___y_1049_ = _args[16];
lean_object* v___y_1050_ = _args[17];
_start:
{
size_t v_sz_boxed_1051_; size_t v_i_boxed_1052_; lean_object* v_res_1053_; 
v_sz_boxed_1051_ = lean_unbox_usize(v_sz_1037_);
lean_dec(v_sz_1037_);
v_i_boxed_1052_ = lean_unbox_usize(v_i_1038_);
lean_dec(v_i_1038_);
v_res_1053_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_e_1033_, v_ctx_1034_, v___x_1035_, v_as_1036_, v_sz_boxed_1051_, v_i_boxed_1052_, v_b_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_);
lean_dec(v___y_1049_);
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec(v___y_1040_);
lean_dec_ref(v_as_1036_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(lean_object* v_ctx_1054_, uint8_t v_a_1055_, lean_object* v_as_1056_, size_t v_sz_1057_, size_t v_i_1058_, lean_object* v_b_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
uint8_t v___x_1071_; 
v___x_1071_ = lean_usize_dec_lt(v_i_1058_, v_sz_1057_);
if (v___x_1071_ == 0)
{
lean_object* v___x_1072_; 
lean_dec_ref(v_ctx_1054_);
v___x_1072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1072_, 0, v_b_1059_);
return v___x_1072_;
}
else
{
lean_object* v_snd_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1177_; 
v_snd_1073_ = lean_ctor_get(v_b_1059_, 1);
v_isSharedCheck_1177_ = !lean_is_exclusive(v_b_1059_);
if (v_isSharedCheck_1177_ == 0)
{
lean_object* v_unused_1178_; 
v_unused_1178_ = lean_ctor_get(v_b_1059_, 0);
lean_dec(v_unused_1178_);
v___x_1075_ = v_b_1059_;
v_isShared_1076_ = v_isSharedCheck_1177_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_snd_1073_);
lean_dec(v_b_1059_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1177_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v_fst_1077_; lean_object* v_snd_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1176_; 
v_fst_1077_ = lean_ctor_get(v_snd_1073_, 0);
v_snd_1078_ = lean_ctor_get(v_snd_1073_, 1);
v_isSharedCheck_1176_ = !lean_is_exclusive(v_snd_1073_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1080_ = v_snd_1073_;
v_isShared_1081_ = v_isSharedCheck_1176_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_snd_1078_);
lean_inc(v_fst_1077_);
lean_dec(v_snd_1073_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1176_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
lean_object* v___x_1082_; lean_object* v_a_1084_; lean_object* v_a_1097_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; uint8_t v___y_1173_; uint8_t v___x_1174_; 
v___x_1082_ = lean_box(0);
v_a_1097_ = lean_array_uget_borrowed(v_as_1056_, v_i_1058_);
v___x_1174_ = l_Lean_Expr_isApp(v_a_1097_);
if (v___x_1174_ == 0)
{
v___y_1173_ = v_a_1055_;
goto v___jp_1172_;
}
else
{
uint8_t v___x_1175_; 
v___x_1175_ = l_Lean_Expr_isEq(v_a_1097_);
if (v___x_1175_ == 0)
{
goto v___jp_1127_;
}
else
{
v___y_1173_ = v_a_1055_;
goto v___jp_1172_;
}
}
v___jp_1083_:
{
lean_object* v___x_1086_; 
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 1, v_a_1084_);
lean_ctor_set(v___x_1080_, 0, v___x_1082_);
v___x_1086_ = v___x_1080_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v___x_1082_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_a_1084_);
v___x_1086_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
size_t v___x_1087_; size_t v___x_1088_; 
v___x_1087_ = ((size_t)1ULL);
v___x_1088_ = lean_usize_add(v_i_1058_, v___x_1087_);
v_i_1058_ = v___x_1088_;
v_b_1059_ = v___x_1086_;
goto _start;
}
}
v___jp_1091_:
{
lean_object* v___x_1093_; 
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 1, v_snd_1078_);
lean_ctor_set(v___x_1075_, 0, v_fst_1077_);
v___x_1093_ = v___x_1075_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_fst_1077_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_snd_1078_);
v___x_1093_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
v_a_1084_ = v___x_1093_;
goto v___jp_1083_;
}
}
v___jp_1095_:
{
lean_object* v___x_1096_; 
v___x_1096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1096_, 0, v_fst_1077_);
lean_ctor_set(v___x_1096_, 1, v_snd_1078_);
v_a_1084_ = v___x_1096_;
goto v___jp_1083_;
}
v___jp_1098_:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; size_t v_sz_1104_; size_t v___x_1105_; lean_object* v___x_1106_; 
v___x_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1102_, 0, v_snd_1078_);
lean_ctor_set(v___x_1102_, 1, v___y_1100_);
v___x_1103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1103_, 0, v_fst_1077_);
lean_ctor_set(v___x_1103_, 1, v___x_1102_);
v_sz_1104_ = lean_array_size(v___y_1101_);
v___x_1105_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1054_);
lean_inc(v_a_1097_);
v___x_1106_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1097_, v_ctx_1054_, v___y_1099_, v___y_1101_, v_sz_1104_, v___x_1105_, v___x_1103_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
lean_dec_ref(v___y_1101_);
if (lean_obj_tag(v___x_1106_) == 0)
{
lean_object* v_a_1107_; lean_object* v_snd_1108_; lean_object* v_fst_1109_; lean_object* v_fst_1110_; lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1117_; 
v_a_1107_ = lean_ctor_get(v___x_1106_, 0);
lean_inc(v_a_1107_);
lean_dec_ref_known(v___x_1106_, 1);
v_snd_1108_ = lean_ctor_get(v_a_1107_, 1);
lean_inc(v_snd_1108_);
v_fst_1109_ = lean_ctor_get(v_a_1107_, 0);
lean_inc(v_fst_1109_);
lean_dec(v_a_1107_);
v_fst_1110_ = lean_ctor_get(v_snd_1108_, 0);
v_isSharedCheck_1117_ = !lean_is_exclusive(v_snd_1108_);
if (v_isSharedCheck_1117_ == 0)
{
lean_object* v_unused_1118_; 
v_unused_1118_ = lean_ctor_get(v_snd_1108_, 1);
lean_dec(v_unused_1118_);
v___x_1112_ = v_snd_1108_;
v_isShared_1113_ = v_isSharedCheck_1117_;
goto v_resetjp_1111_;
}
else
{
lean_inc(v_fst_1110_);
lean_dec(v_snd_1108_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1117_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
lean_object* v___x_1115_; 
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 1, v_fst_1110_);
lean_ctor_set(v___x_1112_, 0, v_fst_1109_);
v___x_1115_ = v___x_1112_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v_fst_1109_);
lean_ctor_set(v_reuseFailAlloc_1116_, 1, v_fst_1110_);
v___x_1115_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
v_a_1084_ = v___x_1115_;
goto v___jp_1083_;
}
}
}
else
{
lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1126_; 
lean_del_object(v___x_1080_);
lean_dec_ref(v_ctx_1054_);
v_a_1119_ = lean_ctor_get(v___x_1106_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1106_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1121_ = v___x_1106_;
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_dec(v___x_1106_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_a_1119_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
}
v___jp_1127_:
{
uint8_t v___x_1128_; 
v___x_1128_ = l_Lean_Expr_isHEq(v_a_1097_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; 
lean_inc(v_a_1097_);
v___x_1129_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1097_, v___y_1060_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
if (lean_obj_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; uint8_t v___x_1131_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1130_);
lean_dec_ref_known(v___x_1129_, 1);
v___x_1131_ = lean_unbox(v_a_1130_);
lean_dec(v_a_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; 
lean_del_object(v___x_1075_);
v___x_1132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1132_, 0, v_fst_1077_);
lean_ctor_set(v___x_1132_, 1, v_snd_1078_);
v_a_1084_ = v___x_1132_;
goto v___jp_1083_;
}
else
{
lean_object* v_isInterpreted_1133_; lean_object* v___x_1134_; 
v_isInterpreted_1133_ = lean_ctor_get(v_ctx_1054_, 0);
lean_inc_ref(v_isInterpreted_1133_);
lean_inc(v___y_1069_);
lean_inc_ref(v___y_1068_);
lean_inc(v___y_1067_);
lean_inc_ref(v___y_1066_);
lean_inc(v___y_1065_);
lean_inc_ref(v___y_1064_);
lean_inc(v___y_1063_);
lean_inc_ref(v___y_1062_);
lean_inc(v___y_1061_);
lean_inc(v___y_1060_);
lean_inc(v_a_1097_);
v___x_1134_ = lean_apply_12(v_isInterpreted_1133_, v_a_1097_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, lean_box(0));
if (lean_obj_tag(v___x_1134_) == 0)
{
lean_object* v_a_1135_; uint8_t v___x_1136_; 
v_a_1135_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_a_1135_);
lean_dec_ref_known(v___x_1134_, 1);
v___x_1136_ = lean_unbox(v_a_1135_);
lean_dec(v_a_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1137_ = l_Lean_Expr_getAppFn(v_a_1097_);
lean_inc_ref(v___x_1137_);
v___x_1138_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1137_, v___y_1068_, v___y_1069_);
if (lean_obj_tag(v___x_1138_) == 0)
{
lean_object* v_a_1139_; uint8_t v___x_1140_; 
v_a_1139_ = lean_ctor_get(v___x_1138_, 0);
lean_inc(v_a_1139_);
lean_dec_ref_known(v___x_1138_, 1);
v___x_1140_ = lean_unbox(v_a_1139_);
lean_dec(v_a_1139_);
if (v___x_1140_ == 0)
{
uint8_t v___x_1141_; 
v___x_1141_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1137_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; uint8_t v___x_1143_; 
lean_del_object(v___x_1075_);
v___x_1142_ = lean_unsigned_to_nat(0u);
v___x_1143_ = l_Lean_Expr_isApp(v_a_1097_);
if (v___x_1143_ == 0)
{
lean_object* v___x_1144_; 
v___x_1144_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1099_ = v___x_1137_;
v___y_1100_ = v___x_1142_;
v___y_1101_ = v___x_1144_;
goto v___jp_1098_;
}
else
{
lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1145_ = l_Lean_Expr_getAppNumArgs(v_a_1097_);
v___x_1146_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1145_, v_a_1097_);
lean_dec(v___x_1145_);
v___y_1099_ = v___x_1137_;
v___y_1100_ = v___x_1142_;
v___y_1101_ = v___x_1146_;
goto v___jp_1098_;
}
}
else
{
lean_dec_ref(v___x_1137_);
goto v___jp_1091_;
}
}
else
{
lean_dec_ref(v___x_1137_);
goto v___jp_1091_;
}
}
else
{
lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1154_; 
lean_dec_ref(v___x_1137_);
lean_del_object(v___x_1080_);
lean_dec(v_snd_1078_);
lean_dec(v_fst_1077_);
lean_del_object(v___x_1075_);
lean_dec_ref(v_ctx_1054_);
v_a_1147_ = lean_ctor_get(v___x_1138_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1138_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1149_ = v___x_1138_;
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_dec(v___x_1138_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1152_; 
if (v_isShared_1150_ == 0)
{
v___x_1152_ = v___x_1149_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_a_1147_);
v___x_1152_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
return v___x_1152_;
}
}
}
}
else
{
lean_object* v___x_1155_; 
lean_del_object(v___x_1075_);
v___x_1155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1155_, 0, v_fst_1077_);
lean_ctor_set(v___x_1155_, 1, v_snd_1078_);
v_a_1084_ = v___x_1155_;
goto v___jp_1083_;
}
}
else
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1163_; 
lean_del_object(v___x_1080_);
lean_dec(v_snd_1078_);
lean_dec(v_fst_1077_);
lean_del_object(v___x_1075_);
lean_dec_ref(v_ctx_1054_);
v_a_1156_ = lean_ctor_get(v___x_1134_, 0);
v_isSharedCheck_1163_ = !lean_is_exclusive(v___x_1134_);
if (v_isSharedCheck_1163_ == 0)
{
v___x_1158_ = v___x_1134_;
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1134_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v___x_1161_; 
if (v_isShared_1159_ == 0)
{
v___x_1161_ = v___x_1158_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v_a_1156_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
}
}
else
{
lean_object* v_a_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1171_; 
lean_del_object(v___x_1080_);
lean_dec(v_snd_1078_);
lean_dec(v_fst_1077_);
lean_del_object(v___x_1075_);
lean_dec_ref(v_ctx_1054_);
v_a_1164_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1166_ = v___x_1129_;
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_a_1164_);
lean_dec(v___x_1129_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1169_; 
if (v_isShared_1167_ == 0)
{
v___x_1169_ = v___x_1166_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_a_1164_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
else
{
lean_del_object(v___x_1075_);
goto v___jp_1095_;
}
}
v___jp_1172_:
{
if (v___y_1173_ == 0)
{
lean_del_object(v___x_1075_);
goto v___jp_1095_;
}
else
{
goto v___jp_1127_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20___boxed(lean_object** _args){
lean_object* v_ctx_1179_ = _args[0];
lean_object* v_a_1180_ = _args[1];
lean_object* v_as_1181_ = _args[2];
lean_object* v_sz_1182_ = _args[3];
lean_object* v_i_1183_ = _args[4];
lean_object* v_b_1184_ = _args[5];
lean_object* v___y_1185_ = _args[6];
lean_object* v___y_1186_ = _args[7];
lean_object* v___y_1187_ = _args[8];
lean_object* v___y_1188_ = _args[9];
lean_object* v___y_1189_ = _args[10];
lean_object* v___y_1190_ = _args[11];
lean_object* v___y_1191_ = _args[12];
lean_object* v___y_1192_ = _args[13];
lean_object* v___y_1193_ = _args[14];
lean_object* v___y_1194_ = _args[15];
lean_object* v___y_1195_ = _args[16];
_start:
{
uint8_t v_a_142085__boxed_1196_; size_t v_sz_boxed_1197_; size_t v_i_boxed_1198_; lean_object* v_res_1199_; 
v_a_142085__boxed_1196_ = lean_unbox(v_a_1180_);
v_sz_boxed_1197_ = lean_unbox_usize(v_sz_1182_);
lean_dec(v_sz_1182_);
v_i_boxed_1198_ = lean_unbox_usize(v_i_1183_);
lean_dec(v_i_1183_);
v_res_1199_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(v_ctx_1179_, v_a_142085__boxed_1196_, v_as_1181_, v_sz_boxed_1197_, v_i_boxed_1198_, v_b_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v_as_1181_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(lean_object* v_ctx_1200_, uint8_t v_a_1201_, lean_object* v_as_1202_, size_t v_sz_1203_, size_t v_i_1204_, lean_object* v_b_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
uint8_t v___x_1217_; 
v___x_1217_ = lean_usize_dec_lt(v_i_1204_, v_sz_1203_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; 
lean_dec_ref(v_ctx_1200_);
v___x_1218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1218_, 0, v_b_1205_);
return v___x_1218_;
}
else
{
lean_object* v_snd_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1323_; 
v_snd_1219_ = lean_ctor_get(v_b_1205_, 1);
v_isSharedCheck_1323_ = !lean_is_exclusive(v_b_1205_);
if (v_isSharedCheck_1323_ == 0)
{
lean_object* v_unused_1324_; 
v_unused_1324_ = lean_ctor_get(v_b_1205_, 0);
lean_dec(v_unused_1324_);
v___x_1221_ = v_b_1205_;
v_isShared_1222_ = v_isSharedCheck_1323_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_snd_1219_);
lean_dec(v_b_1205_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1323_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v_fst_1223_; lean_object* v_snd_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1322_; 
v_fst_1223_ = lean_ctor_get(v_snd_1219_, 0);
v_snd_1224_ = lean_ctor_get(v_snd_1219_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_snd_1219_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1226_ = v_snd_1219_;
v_isShared_1227_ = v_isSharedCheck_1322_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_snd_1224_);
lean_inc(v_fst_1223_);
lean_dec(v_snd_1219_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1322_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v___x_1228_; lean_object* v_a_1230_; lean_object* v_a_1243_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; uint8_t v___y_1319_; uint8_t v___x_1320_; 
v___x_1228_ = lean_box(0);
v_a_1243_ = lean_array_uget_borrowed(v_as_1202_, v_i_1204_);
v___x_1320_ = l_Lean_Expr_isApp(v_a_1243_);
if (v___x_1320_ == 0)
{
v___y_1319_ = v_a_1201_;
goto v___jp_1318_;
}
else
{
uint8_t v___x_1321_; 
v___x_1321_ = l_Lean_Expr_isEq(v_a_1243_);
if (v___x_1321_ == 0)
{
goto v___jp_1273_;
}
else
{
v___y_1319_ = v_a_1201_;
goto v___jp_1318_;
}
}
v___jp_1229_:
{
lean_object* v___x_1232_; 
if (v_isShared_1227_ == 0)
{
lean_ctor_set(v___x_1226_, 1, v_a_1230_);
lean_ctor_set(v___x_1226_, 0, v___x_1228_);
v___x_1232_ = v___x_1226_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_a_1230_);
v___x_1232_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
size_t v___x_1233_; size_t v___x_1234_; lean_object* v___x_1235_; 
v___x_1233_ = ((size_t)1ULL);
v___x_1234_ = lean_usize_add(v_i_1204_, v___x_1233_);
v___x_1235_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15_spec__20(v_ctx_1200_, v_a_1201_, v_as_1202_, v_sz_1203_, v___x_1234_, v___x_1232_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
return v___x_1235_;
}
}
v___jp_1237_:
{
lean_object* v___x_1239_; 
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 1, v_snd_1224_);
lean_ctor_set(v___x_1221_, 0, v_fst_1223_);
v___x_1239_ = v___x_1221_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_fst_1223_);
lean_ctor_set(v_reuseFailAlloc_1240_, 1, v_snd_1224_);
v___x_1239_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
v_a_1230_ = v___x_1239_;
goto v___jp_1229_;
}
}
v___jp_1241_:
{
lean_object* v___x_1242_; 
v___x_1242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1242_, 0, v_fst_1223_);
lean_ctor_set(v___x_1242_, 1, v_snd_1224_);
v_a_1230_ = v___x_1242_;
goto v___jp_1229_;
}
v___jp_1244_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; size_t v_sz_1250_; size_t v___x_1251_; lean_object* v___x_1252_; 
v___x_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1248_, 0, v_snd_1224_);
lean_ctor_set(v___x_1248_, 1, v___y_1245_);
v___x_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1249_, 0, v_fst_1223_);
lean_ctor_set(v___x_1249_, 1, v___x_1248_);
v_sz_1250_ = lean_array_size(v___y_1247_);
v___x_1251_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1200_);
lean_inc(v_a_1243_);
v___x_1252_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1243_, v_ctx_1200_, v___y_1246_, v___y_1247_, v_sz_1250_, v___x_1251_, v___x_1249_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
lean_dec_ref(v___y_1247_);
if (lean_obj_tag(v___x_1252_) == 0)
{
lean_object* v_a_1253_; lean_object* v_snd_1254_; lean_object* v_fst_1255_; lean_object* v_fst_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1263_; 
v_a_1253_ = lean_ctor_get(v___x_1252_, 0);
lean_inc(v_a_1253_);
lean_dec_ref_known(v___x_1252_, 1);
v_snd_1254_ = lean_ctor_get(v_a_1253_, 1);
lean_inc(v_snd_1254_);
v_fst_1255_ = lean_ctor_get(v_a_1253_, 0);
lean_inc(v_fst_1255_);
lean_dec(v_a_1253_);
v_fst_1256_ = lean_ctor_get(v_snd_1254_, 0);
v_isSharedCheck_1263_ = !lean_is_exclusive(v_snd_1254_);
if (v_isSharedCheck_1263_ == 0)
{
lean_object* v_unused_1264_; 
v_unused_1264_ = lean_ctor_get(v_snd_1254_, 1);
lean_dec(v_unused_1264_);
v___x_1258_ = v_snd_1254_;
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_fst_1256_);
lean_dec(v_snd_1254_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1261_; 
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 1, v_fst_1256_);
lean_ctor_set(v___x_1258_, 0, v_fst_1255_);
v___x_1261_ = v___x_1258_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v_fst_1255_);
lean_ctor_set(v_reuseFailAlloc_1262_, 1, v_fst_1256_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
v_a_1230_ = v___x_1261_;
goto v___jp_1229_;
}
}
}
else
{
lean_object* v_a_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1272_; 
lean_del_object(v___x_1226_);
lean_dec_ref(v_ctx_1200_);
v_a_1265_ = lean_ctor_get(v___x_1252_, 0);
v_isSharedCheck_1272_ = !lean_is_exclusive(v___x_1252_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1267_ = v___x_1252_;
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_a_1265_);
lean_dec(v___x_1252_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1270_; 
if (v_isShared_1268_ == 0)
{
v___x_1270_ = v___x_1267_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_a_1265_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
}
v___jp_1273_:
{
uint8_t v___x_1274_; 
v___x_1274_ = l_Lean_Expr_isHEq(v_a_1243_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1275_; 
lean_inc(v_a_1243_);
v___x_1275_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1243_, v___y_1206_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
if (lean_obj_tag(v___x_1275_) == 0)
{
lean_object* v_a_1276_; uint8_t v___x_1277_; 
v_a_1276_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_a_1276_);
lean_dec_ref_known(v___x_1275_, 1);
v___x_1277_ = lean_unbox(v_a_1276_);
lean_dec(v_a_1276_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; 
lean_del_object(v___x_1221_);
v___x_1278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1278_, 0, v_fst_1223_);
lean_ctor_set(v___x_1278_, 1, v_snd_1224_);
v_a_1230_ = v___x_1278_;
goto v___jp_1229_;
}
else
{
lean_object* v_isInterpreted_1279_; lean_object* v___x_1280_; 
v_isInterpreted_1279_ = lean_ctor_get(v_ctx_1200_, 0);
lean_inc_ref(v_isInterpreted_1279_);
lean_inc(v___y_1215_);
lean_inc_ref(v___y_1214_);
lean_inc(v___y_1213_);
lean_inc_ref(v___y_1212_);
lean_inc(v___y_1211_);
lean_inc_ref(v___y_1210_);
lean_inc(v___y_1209_);
lean_inc_ref(v___y_1208_);
lean_inc(v___y_1207_);
lean_inc(v___y_1206_);
lean_inc(v_a_1243_);
v___x_1280_ = lean_apply_12(v_isInterpreted_1279_, v_a_1243_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, lean_box(0));
if (lean_obj_tag(v___x_1280_) == 0)
{
lean_object* v_a_1281_; uint8_t v___x_1282_; 
v_a_1281_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1281_);
lean_dec_ref_known(v___x_1280_, 1);
v___x_1282_ = lean_unbox(v_a_1281_);
lean_dec(v_a_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = l_Lean_Expr_getAppFn(v_a_1243_);
lean_inc_ref(v___x_1283_);
v___x_1284_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1283_, v___y_1214_, v___y_1215_);
if (lean_obj_tag(v___x_1284_) == 0)
{
lean_object* v_a_1285_; uint8_t v___x_1286_; 
v_a_1285_ = lean_ctor_get(v___x_1284_, 0);
lean_inc(v_a_1285_);
lean_dec_ref_known(v___x_1284_, 1);
v___x_1286_ = lean_unbox(v_a_1285_);
lean_dec(v_a_1285_);
if (v___x_1286_ == 0)
{
uint8_t v___x_1287_; 
v___x_1287_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1283_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; uint8_t v___x_1289_; 
lean_del_object(v___x_1221_);
v___x_1288_ = lean_unsigned_to_nat(0u);
v___x_1289_ = l_Lean_Expr_isApp(v_a_1243_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; 
v___x_1290_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1245_ = v___x_1288_;
v___y_1246_ = v___x_1283_;
v___y_1247_ = v___x_1290_;
goto v___jp_1244_;
}
else
{
lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1291_ = l_Lean_Expr_getAppNumArgs(v_a_1243_);
v___x_1292_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1291_, v_a_1243_);
lean_dec(v___x_1291_);
v___y_1245_ = v___x_1288_;
v___y_1246_ = v___x_1283_;
v___y_1247_ = v___x_1292_;
goto v___jp_1244_;
}
}
else
{
lean_dec_ref(v___x_1283_);
goto v___jp_1237_;
}
}
else
{
lean_dec_ref(v___x_1283_);
goto v___jp_1237_;
}
}
else
{
lean_object* v_a_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1300_; 
lean_dec_ref(v___x_1283_);
lean_del_object(v___x_1226_);
lean_dec(v_snd_1224_);
lean_dec(v_fst_1223_);
lean_del_object(v___x_1221_);
lean_dec_ref(v_ctx_1200_);
v_a_1293_ = lean_ctor_get(v___x_1284_, 0);
v_isSharedCheck_1300_ = !lean_is_exclusive(v___x_1284_);
if (v_isSharedCheck_1300_ == 0)
{
v___x_1295_ = v___x_1284_;
v_isShared_1296_ = v_isSharedCheck_1300_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_a_1293_);
lean_dec(v___x_1284_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1300_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
lean_object* v___x_1298_; 
if (v_isShared_1296_ == 0)
{
v___x_1298_ = v___x_1295_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v_a_1293_);
v___x_1298_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
return v___x_1298_;
}
}
}
}
else
{
lean_object* v___x_1301_; 
lean_del_object(v___x_1221_);
v___x_1301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1301_, 0, v_fst_1223_);
lean_ctor_set(v___x_1301_, 1, v_snd_1224_);
v_a_1230_ = v___x_1301_;
goto v___jp_1229_;
}
}
else
{
lean_object* v_a_1302_; lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1309_; 
lean_del_object(v___x_1226_);
lean_dec(v_snd_1224_);
lean_dec(v_fst_1223_);
lean_del_object(v___x_1221_);
lean_dec_ref(v_ctx_1200_);
v_a_1302_ = lean_ctor_get(v___x_1280_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v___x_1280_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1304_ = v___x_1280_;
v_isShared_1305_ = v_isSharedCheck_1309_;
goto v_resetjp_1303_;
}
else
{
lean_inc(v_a_1302_);
lean_dec(v___x_1280_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1309_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
lean_object* v___x_1307_; 
if (v_isShared_1305_ == 0)
{
v___x_1307_ = v___x_1304_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_a_1302_);
v___x_1307_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
return v___x_1307_;
}
}
}
}
}
else
{
lean_object* v_a_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1317_; 
lean_del_object(v___x_1226_);
lean_dec(v_snd_1224_);
lean_dec(v_fst_1223_);
lean_del_object(v___x_1221_);
lean_dec_ref(v_ctx_1200_);
v_a_1310_ = lean_ctor_get(v___x_1275_, 0);
v_isSharedCheck_1317_ = !lean_is_exclusive(v___x_1275_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1312_ = v___x_1275_;
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_a_1310_);
lean_dec(v___x_1275_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v___x_1315_; 
if (v_isShared_1313_ == 0)
{
v___x_1315_ = v___x_1312_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_a_1310_);
v___x_1315_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
return v___x_1315_;
}
}
}
}
else
{
lean_del_object(v___x_1221_);
goto v___jp_1241_;
}
}
v___jp_1318_:
{
if (v___y_1319_ == 0)
{
lean_del_object(v___x_1221_);
goto v___jp_1241_;
}
else
{
goto v___jp_1273_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15___boxed(lean_object** _args){
lean_object* v_ctx_1325_ = _args[0];
lean_object* v_a_1326_ = _args[1];
lean_object* v_as_1327_ = _args[2];
lean_object* v_sz_1328_ = _args[3];
lean_object* v_i_1329_ = _args[4];
lean_object* v_b_1330_ = _args[5];
lean_object* v___y_1331_ = _args[6];
lean_object* v___y_1332_ = _args[7];
lean_object* v___y_1333_ = _args[8];
lean_object* v___y_1334_ = _args[9];
lean_object* v___y_1335_ = _args[10];
lean_object* v___y_1336_ = _args[11];
lean_object* v___y_1337_ = _args[12];
lean_object* v___y_1338_ = _args[13];
lean_object* v___y_1339_ = _args[14];
lean_object* v___y_1340_ = _args[15];
lean_object* v___y_1341_ = _args[16];
_start:
{
uint8_t v_a_142321__boxed_1342_; size_t v_sz_boxed_1343_; size_t v_i_boxed_1344_; lean_object* v_res_1345_; 
v_a_142321__boxed_1342_ = lean_unbox(v_a_1326_);
v_sz_boxed_1343_ = lean_unbox_usize(v_sz_1328_);
lean_dec(v_sz_1328_);
v_i_boxed_1344_ = lean_unbox_usize(v_i_1329_);
lean_dec(v_i_1329_);
v_res_1345_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(v_ctx_1325_, v_a_142321__boxed_1342_, v_as_1327_, v_sz_boxed_1343_, v_i_boxed_1344_, v_b_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
lean_dec(v___y_1332_);
lean_dec(v___y_1331_);
lean_dec_ref(v_as_1327_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(lean_object* v_ctx_1346_, uint8_t v_a_1347_, lean_object* v_as_1348_, size_t v_sz_1349_, size_t v_i_1350_, lean_object* v_b_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
uint8_t v___x_1363_; 
v___x_1363_ = lean_usize_dec_lt(v_i_1350_, v_sz_1349_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1364_; 
lean_dec_ref(v_ctx_1346_);
v___x_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1364_, 0, v_b_1351_);
return v___x_1364_;
}
else
{
lean_object* v_snd_1365_; lean_object* v___x_1367_; uint8_t v_isShared_1368_; uint8_t v_isSharedCheck_1469_; 
v_snd_1365_ = lean_ctor_get(v_b_1351_, 1);
v_isSharedCheck_1469_ = !lean_is_exclusive(v_b_1351_);
if (v_isSharedCheck_1469_ == 0)
{
lean_object* v_unused_1470_; 
v_unused_1470_ = lean_ctor_get(v_b_1351_, 0);
lean_dec(v_unused_1470_);
v___x_1367_ = v_b_1351_;
v_isShared_1368_ = v_isSharedCheck_1469_;
goto v_resetjp_1366_;
}
else
{
lean_inc(v_snd_1365_);
lean_dec(v_b_1351_);
v___x_1367_ = lean_box(0);
v_isShared_1368_ = v_isSharedCheck_1469_;
goto v_resetjp_1366_;
}
v_resetjp_1366_:
{
lean_object* v_fst_1369_; lean_object* v_snd_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1468_; 
v_fst_1369_ = lean_ctor_get(v_snd_1365_, 0);
v_snd_1370_ = lean_ctor_get(v_snd_1365_, 1);
v_isSharedCheck_1468_ = !lean_is_exclusive(v_snd_1365_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1372_ = v_snd_1365_;
v_isShared_1373_ = v_isSharedCheck_1468_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_snd_1370_);
lean_inc(v_fst_1369_);
lean_dec(v_snd_1365_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1468_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; lean_object* v_a_1376_; lean_object* v_a_1389_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v___y_1393_; uint8_t v___y_1465_; uint8_t v___x_1466_; 
v___x_1374_ = lean_box(0);
v_a_1389_ = lean_array_uget_borrowed(v_as_1348_, v_i_1350_);
v___x_1466_ = l_Lean_Expr_isApp(v_a_1389_);
if (v___x_1466_ == 0)
{
v___y_1465_ = v_a_1347_;
goto v___jp_1464_;
}
else
{
uint8_t v___x_1467_; 
v___x_1467_ = l_Lean_Expr_isEq(v_a_1389_);
if (v___x_1467_ == 0)
{
goto v___jp_1419_;
}
else
{
v___y_1465_ = v_a_1347_;
goto v___jp_1464_;
}
}
v___jp_1375_:
{
lean_object* v___x_1378_; 
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 1, v_a_1376_);
lean_ctor_set(v___x_1372_, 0, v___x_1374_);
v___x_1378_ = v___x_1372_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1374_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v_a_1376_);
v___x_1378_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
size_t v___x_1379_; size_t v___x_1380_; 
v___x_1379_ = ((size_t)1ULL);
v___x_1380_ = lean_usize_add(v_i_1350_, v___x_1379_);
v_i_1350_ = v___x_1380_;
v_b_1351_ = v___x_1378_;
goto _start;
}
}
v___jp_1383_:
{
lean_object* v___x_1385_; 
if (v_isShared_1368_ == 0)
{
lean_ctor_set(v___x_1367_, 1, v_snd_1370_);
lean_ctor_set(v___x_1367_, 0, v_fst_1369_);
v___x_1385_ = v___x_1367_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_fst_1369_);
lean_ctor_set(v_reuseFailAlloc_1386_, 1, v_snd_1370_);
v___x_1385_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
v_a_1376_ = v___x_1385_;
goto v___jp_1375_;
}
}
v___jp_1387_:
{
lean_object* v___x_1388_; 
v___x_1388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1388_, 0, v_fst_1369_);
lean_ctor_set(v___x_1388_, 1, v_snd_1370_);
v_a_1376_ = v___x_1388_;
goto v___jp_1375_;
}
v___jp_1390_:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; size_t v_sz_1396_; size_t v___x_1397_; lean_object* v___x_1398_; 
v___x_1394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1394_, 0, v_snd_1370_);
lean_ctor_set(v___x_1394_, 1, v___y_1392_);
v___x_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1395_, 0, v_fst_1369_);
lean_ctor_set(v___x_1395_, 1, v___x_1394_);
v_sz_1396_ = lean_array_size(v___y_1393_);
v___x_1397_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1346_);
lean_inc(v_a_1389_);
v___x_1398_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1389_, v_ctx_1346_, v___y_1391_, v___y_1393_, v_sz_1396_, v___x_1397_, v___x_1395_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
lean_dec_ref(v___y_1393_);
if (lean_obj_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; lean_object* v_snd_1400_; lean_object* v_fst_1401_; lean_object* v_fst_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1409_; 
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1399_);
lean_dec_ref_known(v___x_1398_, 1);
v_snd_1400_ = lean_ctor_get(v_a_1399_, 1);
lean_inc(v_snd_1400_);
v_fst_1401_ = lean_ctor_get(v_a_1399_, 0);
lean_inc(v_fst_1401_);
lean_dec(v_a_1399_);
v_fst_1402_ = lean_ctor_get(v_snd_1400_, 0);
v_isSharedCheck_1409_ = !lean_is_exclusive(v_snd_1400_);
if (v_isSharedCheck_1409_ == 0)
{
lean_object* v_unused_1410_; 
v_unused_1410_ = lean_ctor_get(v_snd_1400_, 1);
lean_dec(v_unused_1410_);
v___x_1404_ = v_snd_1400_;
v_isShared_1405_ = v_isSharedCheck_1409_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_fst_1402_);
lean_dec(v_snd_1400_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1409_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1407_; 
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 1, v_fst_1402_);
lean_ctor_set(v___x_1404_, 0, v_fst_1401_);
v___x_1407_ = v___x_1404_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v_fst_1401_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v_fst_1402_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
v_a_1376_ = v___x_1407_;
goto v___jp_1375_;
}
}
}
else
{
lean_object* v_a_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1418_; 
lean_del_object(v___x_1372_);
lean_dec_ref(v_ctx_1346_);
v_a_1411_ = lean_ctor_get(v___x_1398_, 0);
v_isSharedCheck_1418_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1413_ = v___x_1398_;
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_a_1411_);
lean_dec(v___x_1398_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v___x_1416_; 
if (v_isShared_1414_ == 0)
{
v___x_1416_ = v___x_1413_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_a_1411_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
return v___x_1416_;
}
}
}
}
v___jp_1419_:
{
uint8_t v___x_1420_; 
v___x_1420_ = l_Lean_Expr_isHEq(v_a_1389_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; 
lean_inc(v_a_1389_);
v___x_1421_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1389_, v___y_1352_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
if (lean_obj_tag(v___x_1421_) == 0)
{
lean_object* v_a_1422_; uint8_t v___x_1423_; 
v_a_1422_ = lean_ctor_get(v___x_1421_, 0);
lean_inc(v_a_1422_);
lean_dec_ref_known(v___x_1421_, 1);
v___x_1423_ = lean_unbox(v_a_1422_);
lean_dec(v_a_1422_);
if (v___x_1423_ == 0)
{
lean_object* v___x_1424_; 
lean_del_object(v___x_1367_);
v___x_1424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1424_, 0, v_fst_1369_);
lean_ctor_set(v___x_1424_, 1, v_snd_1370_);
v_a_1376_ = v___x_1424_;
goto v___jp_1375_;
}
else
{
lean_object* v_isInterpreted_1425_; lean_object* v___x_1426_; 
v_isInterpreted_1425_ = lean_ctor_get(v_ctx_1346_, 0);
lean_inc_ref(v_isInterpreted_1425_);
lean_inc(v___y_1361_);
lean_inc_ref(v___y_1360_);
lean_inc(v___y_1359_);
lean_inc_ref(v___y_1358_);
lean_inc(v___y_1357_);
lean_inc_ref(v___y_1356_);
lean_inc(v___y_1355_);
lean_inc_ref(v___y_1354_);
lean_inc(v___y_1353_);
lean_inc(v___y_1352_);
lean_inc(v_a_1389_);
v___x_1426_ = lean_apply_12(v_isInterpreted_1425_, v_a_1389_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, lean_box(0));
if (lean_obj_tag(v___x_1426_) == 0)
{
lean_object* v_a_1427_; uint8_t v___x_1428_; 
v_a_1427_ = lean_ctor_get(v___x_1426_, 0);
lean_inc(v_a_1427_);
lean_dec_ref_known(v___x_1426_, 1);
v___x_1428_ = lean_unbox(v_a_1427_);
lean_dec(v_a_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1429_ = l_Lean_Expr_getAppFn(v_a_1389_);
lean_inc_ref(v___x_1429_);
v___x_1430_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1429_, v___y_1360_, v___y_1361_);
if (lean_obj_tag(v___x_1430_) == 0)
{
lean_object* v_a_1431_; uint8_t v___x_1432_; 
v_a_1431_ = lean_ctor_get(v___x_1430_, 0);
lean_inc(v_a_1431_);
lean_dec_ref_known(v___x_1430_, 1);
v___x_1432_ = lean_unbox(v_a_1431_);
lean_dec(v_a_1431_);
if (v___x_1432_ == 0)
{
uint8_t v___x_1433_; 
v___x_1433_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1429_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; uint8_t v___x_1435_; 
lean_del_object(v___x_1367_);
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = l_Lean_Expr_isApp(v_a_1389_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; 
v___x_1436_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1391_ = v___x_1429_;
v___y_1392_ = v___x_1434_;
v___y_1393_ = v___x_1436_;
goto v___jp_1390_;
}
else
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = l_Lean_Expr_getAppNumArgs(v_a_1389_);
v___x_1438_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1437_, v_a_1389_);
lean_dec(v___x_1437_);
v___y_1391_ = v___x_1429_;
v___y_1392_ = v___x_1434_;
v___y_1393_ = v___x_1438_;
goto v___jp_1390_;
}
}
else
{
lean_dec_ref(v___x_1429_);
goto v___jp_1383_;
}
}
else
{
lean_dec_ref(v___x_1429_);
goto v___jp_1383_;
}
}
else
{
lean_object* v_a_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1446_; 
lean_dec_ref(v___x_1429_);
lean_del_object(v___x_1372_);
lean_dec(v_snd_1370_);
lean_dec(v_fst_1369_);
lean_del_object(v___x_1367_);
lean_dec_ref(v_ctx_1346_);
v_a_1439_ = lean_ctor_get(v___x_1430_, 0);
v_isSharedCheck_1446_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1441_ = v___x_1430_;
v_isShared_1442_ = v_isSharedCheck_1446_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_a_1439_);
lean_dec(v___x_1430_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1446_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v___x_1444_; 
if (v_isShared_1442_ == 0)
{
v___x_1444_ = v___x_1441_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v_a_1439_);
v___x_1444_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
return v___x_1444_;
}
}
}
}
else
{
lean_object* v___x_1447_; 
lean_del_object(v___x_1367_);
v___x_1447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1447_, 0, v_fst_1369_);
lean_ctor_set(v___x_1447_, 1, v_snd_1370_);
v_a_1376_ = v___x_1447_;
goto v___jp_1375_;
}
}
else
{
lean_object* v_a_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1455_; 
lean_del_object(v___x_1372_);
lean_dec(v_snd_1370_);
lean_dec(v_fst_1369_);
lean_del_object(v___x_1367_);
lean_dec_ref(v_ctx_1346_);
v_a_1448_ = lean_ctor_get(v___x_1426_, 0);
v_isSharedCheck_1455_ = !lean_is_exclusive(v___x_1426_);
if (v_isSharedCheck_1455_ == 0)
{
v___x_1450_ = v___x_1426_;
v_isShared_1451_ = v_isSharedCheck_1455_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_a_1448_);
lean_dec(v___x_1426_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1455_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1453_; 
if (v_isShared_1451_ == 0)
{
v___x_1453_ = v___x_1450_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v_a_1448_);
v___x_1453_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
return v___x_1453_;
}
}
}
}
}
else
{
lean_object* v_a_1456_; lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1463_; 
lean_del_object(v___x_1372_);
lean_dec(v_snd_1370_);
lean_dec(v_fst_1369_);
lean_del_object(v___x_1367_);
lean_dec_ref(v_ctx_1346_);
v_a_1456_ = lean_ctor_get(v___x_1421_, 0);
v_isSharedCheck_1463_ = !lean_is_exclusive(v___x_1421_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1458_ = v___x_1421_;
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
else
{
lean_inc(v_a_1456_);
lean_dec(v___x_1421_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v___x_1461_; 
if (v_isShared_1459_ == 0)
{
v___x_1461_ = v___x_1458_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v_a_1456_);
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
else
{
lean_del_object(v___x_1367_);
goto v___jp_1387_;
}
}
v___jp_1464_:
{
if (v___y_1465_ == 0)
{
lean_del_object(v___x_1367_);
goto v___jp_1387_;
}
else
{
goto v___jp_1419_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26___boxed(lean_object** _args){
lean_object* v_ctx_1471_ = _args[0];
lean_object* v_a_1472_ = _args[1];
lean_object* v_as_1473_ = _args[2];
lean_object* v_sz_1474_ = _args[3];
lean_object* v_i_1475_ = _args[4];
lean_object* v_b_1476_ = _args[5];
lean_object* v___y_1477_ = _args[6];
lean_object* v___y_1478_ = _args[7];
lean_object* v___y_1479_ = _args[8];
lean_object* v___y_1480_ = _args[9];
lean_object* v___y_1481_ = _args[10];
lean_object* v___y_1482_ = _args[11];
lean_object* v___y_1483_ = _args[12];
lean_object* v___y_1484_ = _args[13];
lean_object* v___y_1485_ = _args[14];
lean_object* v___y_1486_ = _args[15];
lean_object* v___y_1487_ = _args[16];
_start:
{
uint8_t v_a_142557__boxed_1488_; size_t v_sz_boxed_1489_; size_t v_i_boxed_1490_; lean_object* v_res_1491_; 
v_a_142557__boxed_1488_ = lean_unbox(v_a_1472_);
v_sz_boxed_1489_ = lean_unbox_usize(v_sz_1474_);
lean_dec(v_sz_1474_);
v_i_boxed_1490_ = lean_unbox_usize(v_i_1475_);
lean_dec(v_i_1475_);
v_res_1491_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(v_ctx_1471_, v_a_142557__boxed_1488_, v_as_1473_, v_sz_boxed_1489_, v_i_boxed_1490_, v_b_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec(v___y_1477_);
lean_dec_ref(v_as_1473_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(lean_object* v_ctx_1492_, uint8_t v_a_1493_, lean_object* v_as_1494_, size_t v_sz_1495_, size_t v_i_1496_, lean_object* v_b_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_usize_dec_lt(v_i_1496_, v_sz_1495_);
if (v___x_1509_ == 0)
{
lean_object* v___x_1510_; 
lean_dec_ref(v_ctx_1492_);
v___x_1510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1510_, 0, v_b_1497_);
return v___x_1510_;
}
else
{
lean_object* v_snd_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1615_; 
v_snd_1511_ = lean_ctor_get(v_b_1497_, 1);
v_isSharedCheck_1615_ = !lean_is_exclusive(v_b_1497_);
if (v_isSharedCheck_1615_ == 0)
{
lean_object* v_unused_1616_; 
v_unused_1616_ = lean_ctor_get(v_b_1497_, 0);
lean_dec(v_unused_1616_);
v___x_1513_ = v_b_1497_;
v_isShared_1514_ = v_isSharedCheck_1615_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_snd_1511_);
lean_dec(v_b_1497_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1615_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v_fst_1515_; lean_object* v_snd_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1614_; 
v_fst_1515_ = lean_ctor_get(v_snd_1511_, 0);
v_snd_1516_ = lean_ctor_get(v_snd_1511_, 1);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_snd_1511_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1518_ = v_snd_1511_;
v_isShared_1519_ = v_isSharedCheck_1614_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_snd_1516_);
lean_inc(v_fst_1515_);
lean_dec(v_snd_1511_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1614_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1520_; lean_object* v_a_1522_; lean_object* v_a_1535_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; uint8_t v___y_1611_; uint8_t v___x_1612_; 
v___x_1520_ = lean_box(0);
v_a_1535_ = lean_array_uget_borrowed(v_as_1494_, v_i_1496_);
v___x_1612_ = l_Lean_Expr_isApp(v_a_1535_);
if (v___x_1612_ == 0)
{
v___y_1611_ = v_a_1493_;
goto v___jp_1610_;
}
else
{
uint8_t v___x_1613_; 
v___x_1613_ = l_Lean_Expr_isEq(v_a_1535_);
if (v___x_1613_ == 0)
{
goto v___jp_1565_;
}
else
{
v___y_1611_ = v_a_1493_;
goto v___jp_1610_;
}
}
v___jp_1521_:
{
lean_object* v___x_1524_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 1, v_a_1522_);
lean_ctor_set(v___x_1518_, 0, v___x_1520_);
v___x_1524_ = v___x_1518_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v___x_1520_);
lean_ctor_set(v_reuseFailAlloc_1528_, 1, v_a_1522_);
v___x_1524_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
size_t v___x_1525_; size_t v___x_1526_; lean_object* v___x_1527_; 
v___x_1525_ = ((size_t)1ULL);
v___x_1526_ = lean_usize_add(v_i_1496_, v___x_1525_);
v___x_1527_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18_spec__26(v_ctx_1492_, v_a_1493_, v_as_1494_, v_sz_1495_, v___x_1526_, v___x_1524_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
return v___x_1527_;
}
}
v___jp_1529_:
{
lean_object* v___x_1531_; 
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 1, v_snd_1516_);
lean_ctor_set(v___x_1513_, 0, v_fst_1515_);
v___x_1531_ = v___x_1513_;
goto v_reusejp_1530_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v_fst_1515_);
lean_ctor_set(v_reuseFailAlloc_1532_, 1, v_snd_1516_);
v___x_1531_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1530_;
}
v_reusejp_1530_:
{
v_a_1522_ = v___x_1531_;
goto v___jp_1521_;
}
}
v___jp_1533_:
{
lean_object* v___x_1534_; 
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v_fst_1515_);
lean_ctor_set(v___x_1534_, 1, v_snd_1516_);
v_a_1522_ = v___x_1534_;
goto v___jp_1521_;
}
v___jp_1536_:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; size_t v_sz_1542_; size_t v___x_1543_; lean_object* v___x_1544_; 
v___x_1540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1540_, 0, v_snd_1516_);
lean_ctor_set(v___x_1540_, 1, v___y_1537_);
v___x_1541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1541_, 0, v_fst_1515_);
lean_ctor_set(v___x_1541_, 1, v___x_1540_);
v_sz_1542_ = lean_array_size(v___y_1539_);
v___x_1543_ = ((size_t)0ULL);
lean_inc_ref(v_ctx_1492_);
lean_inc(v_a_1535_);
v___x_1544_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6(v_a_1535_, v_ctx_1492_, v___y_1538_, v___y_1539_, v_sz_1542_, v___x_1543_, v___x_1541_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
lean_dec_ref(v___y_1539_);
if (lean_obj_tag(v___x_1544_) == 0)
{
lean_object* v_a_1545_; lean_object* v_snd_1546_; lean_object* v_fst_1547_; lean_object* v_fst_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1555_; 
v_a_1545_ = lean_ctor_get(v___x_1544_, 0);
lean_inc(v_a_1545_);
lean_dec_ref_known(v___x_1544_, 1);
v_snd_1546_ = lean_ctor_get(v_a_1545_, 1);
lean_inc(v_snd_1546_);
v_fst_1547_ = lean_ctor_get(v_a_1545_, 0);
lean_inc(v_fst_1547_);
lean_dec(v_a_1545_);
v_fst_1548_ = lean_ctor_get(v_snd_1546_, 0);
v_isSharedCheck_1555_ = !lean_is_exclusive(v_snd_1546_);
if (v_isSharedCheck_1555_ == 0)
{
lean_object* v_unused_1556_; 
v_unused_1556_ = lean_ctor_get(v_snd_1546_, 1);
lean_dec(v_unused_1556_);
v___x_1550_ = v_snd_1546_;
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_fst_1548_);
lean_dec(v_snd_1546_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1553_; 
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 1, v_fst_1548_);
lean_ctor_set(v___x_1550_, 0, v_fst_1547_);
v___x_1553_ = v___x_1550_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_fst_1547_);
lean_ctor_set(v_reuseFailAlloc_1554_, 1, v_fst_1548_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
v_a_1522_ = v___x_1553_;
goto v___jp_1521_;
}
}
}
else
{
lean_object* v_a_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1564_; 
lean_del_object(v___x_1518_);
lean_dec_ref(v_ctx_1492_);
v_a_1557_ = lean_ctor_get(v___x_1544_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1559_ = v___x_1544_;
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_a_1557_);
lean_dec(v___x_1544_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1562_; 
if (v_isShared_1560_ == 0)
{
v___x_1562_ = v___x_1559_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_a_1557_);
v___x_1562_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
return v___x_1562_;
}
}
}
}
v___jp_1565_:
{
uint8_t v___x_1566_; 
v___x_1566_ = l_Lean_Expr_isHEq(v_a_1535_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1567_; 
lean_inc(v_a_1535_);
v___x_1567_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_a_1535_, v___y_1498_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
if (lean_obj_tag(v___x_1567_) == 0)
{
lean_object* v_a_1568_; uint8_t v___x_1569_; 
v_a_1568_ = lean_ctor_get(v___x_1567_, 0);
lean_inc(v_a_1568_);
lean_dec_ref_known(v___x_1567_, 1);
v___x_1569_ = lean_unbox(v_a_1568_);
lean_dec(v_a_1568_);
if (v___x_1569_ == 0)
{
lean_object* v___x_1570_; 
lean_del_object(v___x_1513_);
v___x_1570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1570_, 0, v_fst_1515_);
lean_ctor_set(v___x_1570_, 1, v_snd_1516_);
v_a_1522_ = v___x_1570_;
goto v___jp_1521_;
}
else
{
lean_object* v_isInterpreted_1571_; lean_object* v___x_1572_; 
v_isInterpreted_1571_ = lean_ctor_get(v_ctx_1492_, 0);
lean_inc_ref(v_isInterpreted_1571_);
lean_inc(v___y_1507_);
lean_inc_ref(v___y_1506_);
lean_inc(v___y_1505_);
lean_inc_ref(v___y_1504_);
lean_inc(v___y_1503_);
lean_inc_ref(v___y_1502_);
lean_inc(v___y_1501_);
lean_inc_ref(v___y_1500_);
lean_inc(v___y_1499_);
lean_inc(v___y_1498_);
lean_inc(v_a_1535_);
v___x_1572_ = lean_apply_12(v_isInterpreted_1571_, v_a_1535_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, lean_box(0));
if (lean_obj_tag(v___x_1572_) == 0)
{
lean_object* v_a_1573_; uint8_t v___x_1574_; 
v_a_1573_ = lean_ctor_get(v___x_1572_, 0);
lean_inc(v_a_1573_);
lean_dec_ref_known(v___x_1572_, 1);
v___x_1574_ = lean_unbox(v_a_1573_);
lean_dec(v_a_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
v___x_1575_ = l_Lean_Expr_getAppFn(v_a_1535_);
lean_inc_ref(v___x_1575_);
v___x_1576_ = l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_isFnInstance(v___x_1575_, v___y_1506_, v___y_1507_);
if (lean_obj_tag(v___x_1576_) == 0)
{
lean_object* v_a_1577_; uint8_t v___x_1578_; 
v_a_1577_ = lean_ctor_get(v___x_1576_, 0);
lean_inc(v_a_1577_);
lean_dec_ref_known(v___x_1576_, 1);
v___x_1578_ = lean_unbox(v_a_1577_);
lean_dec(v_a_1577_);
if (v___x_1578_ == 0)
{
uint8_t v___x_1579_; 
v___x_1579_ = l_Lean_Meta_Grind_isEnvelopeEmbeddingFn(v___x_1575_);
if (v___x_1579_ == 0)
{
lean_object* v___x_1580_; uint8_t v___x_1581_; 
lean_del_object(v___x_1513_);
v___x_1580_ = lean_unsigned_to_nat(0u);
v___x_1581_ = l_Lean_Expr_isApp(v_a_1535_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1582_; 
v___x_1582_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MBTC_0__Lean_Meta_Grind_mkKey___closed__0));
v___y_1537_ = v___x_1580_;
v___y_1538_ = v___x_1575_;
v___y_1539_ = v___x_1582_;
goto v___jp_1536_;
}
else
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = l_Lean_Expr_getAppNumArgs(v_a_1535_);
v___x_1584_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1583_, v_a_1535_);
lean_dec(v___x_1583_);
v___y_1537_ = v___x_1580_;
v___y_1538_ = v___x_1575_;
v___y_1539_ = v___x_1584_;
goto v___jp_1536_;
}
}
else
{
lean_dec_ref(v___x_1575_);
goto v___jp_1529_;
}
}
else
{
lean_dec_ref(v___x_1575_);
goto v___jp_1529_;
}
}
else
{
lean_object* v_a_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1592_; 
lean_dec_ref(v___x_1575_);
lean_del_object(v___x_1518_);
lean_dec(v_snd_1516_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec_ref(v_ctx_1492_);
v_a_1585_ = lean_ctor_get(v___x_1576_, 0);
v_isSharedCheck_1592_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1587_ = v___x_1576_;
v_isShared_1588_ = v_isSharedCheck_1592_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_a_1585_);
lean_dec(v___x_1576_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1592_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1590_; 
if (v_isShared_1588_ == 0)
{
v___x_1590_ = v___x_1587_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_a_1585_);
v___x_1590_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
return v___x_1590_;
}
}
}
}
else
{
lean_object* v___x_1593_; 
lean_del_object(v___x_1513_);
v___x_1593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1593_, 0, v_fst_1515_);
lean_ctor_set(v___x_1593_, 1, v_snd_1516_);
v_a_1522_ = v___x_1593_;
goto v___jp_1521_;
}
}
else
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1601_; 
lean_del_object(v___x_1518_);
lean_dec(v_snd_1516_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec_ref(v_ctx_1492_);
v_a_1594_ = lean_ctor_get(v___x_1572_, 0);
v_isSharedCheck_1601_ = !lean_is_exclusive(v___x_1572_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1596_ = v___x_1572_;
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v___x_1572_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1599_; 
if (v_isShared_1597_ == 0)
{
v___x_1599_ = v___x_1596_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_a_1594_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
}
}
}
else
{
lean_object* v_a_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1609_; 
lean_del_object(v___x_1518_);
lean_dec(v_snd_1516_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec_ref(v_ctx_1492_);
v_a_1602_ = lean_ctor_get(v___x_1567_, 0);
v_isSharedCheck_1609_ = !lean_is_exclusive(v___x_1567_);
if (v_isSharedCheck_1609_ == 0)
{
v___x_1604_ = v___x_1567_;
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_a_1602_);
lean_dec(v___x_1567_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v___x_1607_; 
if (v_isShared_1605_ == 0)
{
v___x_1607_ = v___x_1604_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_a_1602_);
v___x_1607_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
return v___x_1607_;
}
}
}
}
else
{
lean_del_object(v___x_1513_);
goto v___jp_1533_;
}
}
v___jp_1610_:
{
if (v___y_1611_ == 0)
{
lean_del_object(v___x_1513_);
goto v___jp_1533_;
}
else
{
goto v___jp_1565_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18___boxed(lean_object** _args){
lean_object* v_ctx_1617_ = _args[0];
lean_object* v_a_1618_ = _args[1];
lean_object* v_as_1619_ = _args[2];
lean_object* v_sz_1620_ = _args[3];
lean_object* v_i_1621_ = _args[4];
lean_object* v_b_1622_ = _args[5];
lean_object* v___y_1623_ = _args[6];
lean_object* v___y_1624_ = _args[7];
lean_object* v___y_1625_ = _args[8];
lean_object* v___y_1626_ = _args[9];
lean_object* v___y_1627_ = _args[10];
lean_object* v___y_1628_ = _args[11];
lean_object* v___y_1629_ = _args[12];
lean_object* v___y_1630_ = _args[13];
lean_object* v___y_1631_ = _args[14];
lean_object* v___y_1632_ = _args[15];
lean_object* v___y_1633_ = _args[16];
_start:
{
uint8_t v_a_142793__boxed_1634_; size_t v_sz_boxed_1635_; size_t v_i_boxed_1636_; lean_object* v_res_1637_; 
v_a_142793__boxed_1634_ = lean_unbox(v_a_1618_);
v_sz_boxed_1635_ = lean_unbox_usize(v_sz_1620_);
lean_dec(v_sz_1620_);
v_i_boxed_1636_ = lean_unbox_usize(v_i_1621_);
lean_dec(v_i_1621_);
v_res_1637_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(v_ctx_1617_, v_a_142793__boxed_1634_, v_as_1619_, v_sz_boxed_1635_, v_i_boxed_1636_, v_b_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
lean_dec(v___y_1628_);
lean_dec_ref(v___y_1627_);
lean_dec(v___y_1626_);
lean_dec_ref(v___y_1625_);
lean_dec(v___y_1624_);
lean_dec(v___y_1623_);
lean_dec_ref(v_as_1619_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(lean_object* v_init_1638_, lean_object* v_ctx_1639_, uint8_t v_a_1640_, lean_object* v_n_1641_, lean_object* v_b_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
if (lean_obj_tag(v_n_1641_) == 0)
{
lean_object* v_cs_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; size_t v_sz_1657_; size_t v___x_1658_; lean_object* v___x_1659_; 
v_cs_1654_ = lean_ctor_get(v_n_1641_, 0);
v___x_1655_ = lean_box(0);
v___x_1656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1655_);
lean_ctor_set(v___x_1656_, 1, v_b_1642_);
v_sz_1657_ = lean_array_size(v_cs_1654_);
v___x_1658_ = ((size_t)0ULL);
v___x_1659_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(v_init_1638_, v_ctx_1639_, v_a_1640_, v_cs_1654_, v_sz_1657_, v___x_1658_, v___x_1656_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
if (lean_obj_tag(v___x_1659_) == 0)
{
lean_object* v_a_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1674_; 
v_a_1660_ = lean_ctor_get(v___x_1659_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1659_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1662_ = v___x_1659_;
v_isShared_1663_ = v_isSharedCheck_1674_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_a_1660_);
lean_dec(v___x_1659_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1674_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v_fst_1664_; 
v_fst_1664_ = lean_ctor_get(v_a_1660_, 0);
if (lean_obj_tag(v_fst_1664_) == 0)
{
lean_object* v_snd_1665_; lean_object* v___x_1666_; lean_object* v___x_1668_; 
v_snd_1665_ = lean_ctor_get(v_a_1660_, 1);
lean_inc(v_snd_1665_);
lean_dec(v_a_1660_);
v___x_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1666_, 0, v_snd_1665_);
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 0, v___x_1666_);
v___x_1668_ = v___x_1662_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v___x_1666_);
v___x_1668_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
return v___x_1668_;
}
}
else
{
lean_object* v_val_1670_; lean_object* v___x_1672_; 
lean_inc_ref(v_fst_1664_);
lean_dec(v_a_1660_);
v_val_1670_ = lean_ctor_get(v_fst_1664_, 0);
lean_inc(v_val_1670_);
lean_dec_ref_known(v_fst_1664_, 1);
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 0, v_val_1670_);
v___x_1672_ = v___x_1662_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_val_1670_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return v___x_1672_;
}
}
}
}
else
{
lean_object* v_a_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1682_; 
v_a_1675_ = lean_ctor_get(v___x_1659_, 0);
v_isSharedCheck_1682_ = !lean_is_exclusive(v___x_1659_);
if (v_isSharedCheck_1682_ == 0)
{
v___x_1677_ = v___x_1659_;
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_a_1675_);
lean_dec(v___x_1659_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1680_; 
if (v_isShared_1678_ == 0)
{
v___x_1680_ = v___x_1677_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v_a_1675_);
v___x_1680_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
return v___x_1680_;
}
}
}
}
else
{
lean_object* v_vs_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; size_t v_sz_1686_; size_t v___x_1687_; lean_object* v___x_1688_; 
v_vs_1683_ = lean_ctor_get(v_n_1641_, 0);
v___x_1684_ = lean_box(0);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
lean_ctor_set(v___x_1685_, 1, v_b_1642_);
v_sz_1686_ = lean_array_size(v_vs_1683_);
v___x_1687_ = ((size_t)0ULL);
v___x_1688_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__18(v_ctx_1639_, v_a_1640_, v_vs_1683_, v_sz_1686_, v___x_1687_, v___x_1685_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
if (lean_obj_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1703_; 
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1691_ = v___x_1688_;
v_isShared_1692_ = v_isSharedCheck_1703_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_a_1689_);
lean_dec(v___x_1688_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1703_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v_fst_1693_; 
v_fst_1693_ = lean_ctor_get(v_a_1689_, 0);
if (lean_obj_tag(v_fst_1693_) == 0)
{
lean_object* v_snd_1694_; lean_object* v___x_1695_; lean_object* v___x_1697_; 
v_snd_1694_ = lean_ctor_get(v_a_1689_, 1);
lean_inc(v_snd_1694_);
lean_dec(v_a_1689_);
v___x_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1695_, 0, v_snd_1694_);
if (v_isShared_1692_ == 0)
{
lean_ctor_set(v___x_1691_, 0, v___x_1695_);
v___x_1697_ = v___x_1691_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v___x_1695_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
else
{
lean_object* v_val_1699_; lean_object* v___x_1701_; 
lean_inc_ref(v_fst_1693_);
lean_dec(v_a_1689_);
v_val_1699_ = lean_ctor_get(v_fst_1693_, 0);
lean_inc(v_val_1699_);
lean_dec_ref_known(v_fst_1693_, 1);
if (v_isShared_1692_ == 0)
{
lean_ctor_set(v___x_1691_, 0, v_val_1699_);
v___x_1701_ = v___x_1691_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_val_1699_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
else
{
lean_object* v_a_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1711_; 
v_a_1704_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1711_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1706_ = v___x_1688_;
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_a_1704_);
lean_dec(v___x_1688_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1709_; 
if (v_isShared_1707_ == 0)
{
v___x_1709_ = v___x_1706_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v_a_1704_);
v___x_1709_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
return v___x_1709_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(lean_object* v_init_1712_, lean_object* v_ctx_1713_, uint8_t v_a_1714_, lean_object* v_as_1715_, size_t v_sz_1716_, size_t v_i_1717_, lean_object* v_b_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
uint8_t v___x_1730_; 
v___x_1730_ = lean_usize_dec_lt(v_i_1717_, v_sz_1716_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1731_; 
lean_dec_ref(v_ctx_1713_);
v___x_1731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1731_, 0, v_b_1718_);
return v___x_1731_;
}
else
{
lean_object* v_snd_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1766_; 
v_snd_1732_ = lean_ctor_get(v_b_1718_, 1);
v_isSharedCheck_1766_ = !lean_is_exclusive(v_b_1718_);
if (v_isSharedCheck_1766_ == 0)
{
lean_object* v_unused_1767_; 
v_unused_1767_ = lean_ctor_get(v_b_1718_, 0);
lean_dec(v_unused_1767_);
v___x_1734_ = v_b_1718_;
v_isShared_1735_ = v_isSharedCheck_1766_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_snd_1732_);
lean_dec(v_b_1718_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1766_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v___x_1736_; lean_object* v_a_1737_; lean_object* v___x_1738_; 
v___x_1736_ = lean_box(0);
v_a_1737_ = lean_array_uget_borrowed(v_as_1715_, v_i_1717_);
lean_inc(v_snd_1732_);
lean_inc_ref(v_ctx_1713_);
v___x_1738_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1712_, v_ctx_1713_, v_a_1714_, v_a_1737_, v_snd_1732_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_);
if (lean_obj_tag(v___x_1738_) == 0)
{
lean_object* v_a_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1757_; 
v_a_1739_ = lean_ctor_get(v___x_1738_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1738_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1741_ = v___x_1738_;
v_isShared_1742_ = v_isSharedCheck_1757_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_a_1739_);
lean_dec(v___x_1738_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1757_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
if (lean_obj_tag(v_a_1739_) == 0)
{
lean_object* v___x_1743_; lean_object* v___x_1745_; 
lean_dec_ref(v_ctx_1713_);
v___x_1743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1743_, 0, v_a_1739_);
if (v_isShared_1735_ == 0)
{
lean_ctor_set(v___x_1734_, 0, v___x_1743_);
v___x_1745_ = v___x_1734_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v___x_1743_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v_snd_1732_);
v___x_1745_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
lean_object* v___x_1747_; 
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 0, v___x_1745_);
v___x_1747_ = v___x_1741_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1745_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
}
else
{
lean_object* v_a_1750_; lean_object* v___x_1752_; 
lean_del_object(v___x_1741_);
lean_dec(v_snd_1732_);
v_a_1750_ = lean_ctor_get(v_a_1739_, 0);
lean_inc(v_a_1750_);
lean_dec_ref_known(v_a_1739_, 1);
if (v_isShared_1735_ == 0)
{
lean_ctor_set(v___x_1734_, 1, v_a_1750_);
lean_ctor_set(v___x_1734_, 0, v___x_1736_);
v___x_1752_ = v___x_1734_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1736_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_a_1750_);
v___x_1752_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
size_t v___x_1753_; size_t v___x_1754_; 
v___x_1753_ = ((size_t)1ULL);
v___x_1754_ = lean_usize_add(v_i_1717_, v___x_1753_);
v_i_1717_ = v___x_1754_;
v_b_1718_ = v___x_1752_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1765_; 
lean_del_object(v___x_1734_);
lean_dec(v_snd_1732_);
lean_dec_ref(v_ctx_1713_);
v_a_1758_ = lean_ctor_get(v___x_1738_, 0);
v_isSharedCheck_1765_ = !lean_is_exclusive(v___x_1738_);
if (v_isSharedCheck_1765_ == 0)
{
v___x_1760_ = v___x_1738_;
v_isShared_1761_ = v_isSharedCheck_1765_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_a_1758_);
lean_dec(v___x_1738_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1765_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1763_; 
if (v_isShared_1761_ == 0)
{
v___x_1763_ = v___x_1760_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1764_; 
v_reuseFailAlloc_1764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1764_, 0, v_a_1758_);
v___x_1763_ = v_reuseFailAlloc_1764_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
return v___x_1763_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17___boxed(lean_object** _args){
lean_object* v_init_1768_ = _args[0];
lean_object* v_ctx_1769_ = _args[1];
lean_object* v_a_1770_ = _args[2];
lean_object* v_as_1771_ = _args[3];
lean_object* v_sz_1772_ = _args[4];
lean_object* v_i_1773_ = _args[5];
lean_object* v_b_1774_ = _args[6];
lean_object* v___y_1775_ = _args[7];
lean_object* v___y_1776_ = _args[8];
lean_object* v___y_1777_ = _args[9];
lean_object* v___y_1778_ = _args[10];
lean_object* v___y_1779_ = _args[11];
lean_object* v___y_1780_ = _args[12];
lean_object* v___y_1781_ = _args[13];
lean_object* v___y_1782_ = _args[14];
lean_object* v___y_1783_ = _args[15];
lean_object* v___y_1784_ = _args[16];
lean_object* v___y_1785_ = _args[17];
_start:
{
uint8_t v_a_143027__boxed_1786_; size_t v_sz_boxed_1787_; size_t v_i_boxed_1788_; lean_object* v_res_1789_; 
v_a_143027__boxed_1786_ = lean_unbox(v_a_1770_);
v_sz_boxed_1787_ = lean_unbox_usize(v_sz_1772_);
lean_dec(v_sz_1772_);
v_i_boxed_1788_ = lean_unbox_usize(v_i_1773_);
lean_dec(v_i_1773_);
v_res_1789_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14_spec__17(v_init_1768_, v_ctx_1769_, v_a_143027__boxed_1786_, v_as_1771_, v_sz_boxed_1787_, v_i_boxed_1788_, v_b_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec(v___y_1776_);
lean_dec(v___y_1775_);
lean_dec_ref(v_as_1771_);
lean_dec_ref(v_init_1768_);
return v_res_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14___boxed(lean_object* v_init_1790_, lean_object* v_ctx_1791_, lean_object* v_a_1792_, lean_object* v_n_1793_, lean_object* v_b_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
uint8_t v_a_143055__boxed_1806_; lean_object* v_res_1807_; 
v_a_143055__boxed_1806_ = lean_unbox(v_a_1792_);
v_res_1807_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1790_, v_ctx_1791_, v_a_143055__boxed_1806_, v_n_1793_, v_b_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
lean_dec(v___y_1804_);
lean_dec_ref(v___y_1803_);
lean_dec(v___y_1802_);
lean_dec_ref(v___y_1801_);
lean_dec(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
lean_dec(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec_ref(v_n_1793_);
lean_dec_ref(v_init_1790_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(lean_object* v_ctx_1808_, uint8_t v_a_1809_, lean_object* v_t_1810_, lean_object* v_init_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_){
_start:
{
lean_object* v_root_1823_; lean_object* v_tail_1824_; lean_object* v___x_1825_; 
v_root_1823_ = lean_ctor_get(v_t_1810_, 0);
v_tail_1824_ = lean_ctor_get(v_t_1810_, 1);
lean_inc_ref(v_ctx_1808_);
lean_inc_ref(v_init_1811_);
v___x_1825_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__14(v_init_1811_, v_ctx_1808_, v_a_1809_, v_root_1823_, v_init_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
lean_dec_ref(v_init_1811_);
if (lean_obj_tag(v___x_1825_) == 0)
{
lean_object* v_a_1826_; lean_object* v___x_1828_; uint8_t v_isShared_1829_; uint8_t v_isSharedCheck_1862_; 
v_a_1826_ = lean_ctor_get(v___x_1825_, 0);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1828_ = v___x_1825_;
v_isShared_1829_ = v_isSharedCheck_1862_;
goto v_resetjp_1827_;
}
else
{
lean_inc(v_a_1826_);
lean_dec(v___x_1825_);
v___x_1828_ = lean_box(0);
v_isShared_1829_ = v_isSharedCheck_1862_;
goto v_resetjp_1827_;
}
v_resetjp_1827_:
{
if (lean_obj_tag(v_a_1826_) == 0)
{
lean_object* v_a_1830_; lean_object* v___x_1832_; 
lean_dec_ref(v_ctx_1808_);
v_a_1830_ = lean_ctor_get(v_a_1826_, 0);
lean_inc(v_a_1830_);
lean_dec_ref_known(v_a_1826_, 1);
if (v_isShared_1829_ == 0)
{
lean_ctor_set(v___x_1828_, 0, v_a_1830_);
v___x_1832_ = v___x_1828_;
goto v_reusejp_1831_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_a_1830_);
v___x_1832_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1831_;
}
v_reusejp_1831_:
{
return v___x_1832_;
}
}
else
{
lean_object* v_a_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; size_t v_sz_1837_; size_t v___x_1838_; lean_object* v___x_1839_; 
lean_del_object(v___x_1828_);
v_a_1834_ = lean_ctor_get(v_a_1826_, 0);
lean_inc(v_a_1834_);
lean_dec_ref_known(v_a_1826_, 1);
v___x_1835_ = lean_box(0);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1835_);
lean_ctor_set(v___x_1836_, 1, v_a_1834_);
v_sz_1837_ = lean_array_size(v_tail_1824_);
v___x_1838_ = ((size_t)0ULL);
v___x_1839_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7_spec__15(v_ctx_1808_, v_a_1809_, v_tail_1824_, v_sz_1837_, v___x_1838_, v___x_1836_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
if (lean_obj_tag(v___x_1839_) == 0)
{
lean_object* v_a_1840_; lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1853_; 
v_a_1840_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1842_ = v___x_1839_;
v_isShared_1843_ = v_isSharedCheck_1853_;
goto v_resetjp_1841_;
}
else
{
lean_inc(v_a_1840_);
lean_dec(v___x_1839_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1853_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v_fst_1844_; 
v_fst_1844_ = lean_ctor_get(v_a_1840_, 0);
if (lean_obj_tag(v_fst_1844_) == 0)
{
lean_object* v_snd_1845_; lean_object* v___x_1847_; 
v_snd_1845_ = lean_ctor_get(v_a_1840_, 1);
lean_inc(v_snd_1845_);
lean_dec(v_a_1840_);
if (v_isShared_1843_ == 0)
{
lean_ctor_set(v___x_1842_, 0, v_snd_1845_);
v___x_1847_ = v___x_1842_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v_snd_1845_);
v___x_1847_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
return v___x_1847_;
}
}
else
{
lean_object* v_val_1849_; lean_object* v___x_1851_; 
lean_inc_ref(v_fst_1844_);
lean_dec(v_a_1840_);
v_val_1849_ = lean_ctor_get(v_fst_1844_, 0);
lean_inc(v_val_1849_);
lean_dec_ref_known(v_fst_1844_, 1);
if (v_isShared_1843_ == 0)
{
lean_ctor_set(v___x_1842_, 0, v_val_1849_);
v___x_1851_ = v___x_1842_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_val_1849_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
}
else
{
lean_object* v_a_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1861_; 
v_a_1854_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1861_ == 0)
{
v___x_1856_ = v___x_1839_;
v_isShared_1857_ = v_isSharedCheck_1861_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_a_1854_);
lean_dec(v___x_1839_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1861_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1859_; 
if (v_isShared_1857_ == 0)
{
v___x_1859_ = v___x_1856_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v_a_1854_);
v___x_1859_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
return v___x_1859_;
}
}
}
}
}
}
else
{
lean_object* v_a_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1870_; 
lean_dec_ref(v_ctx_1808_);
v_a_1863_ = lean_ctor_get(v___x_1825_, 0);
v_isSharedCheck_1870_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1870_ == 0)
{
v___x_1865_ = v___x_1825_;
v_isShared_1866_ = v_isSharedCheck_1870_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_a_1863_);
lean_dec(v___x_1825_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1870_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___x_1868_; 
if (v_isShared_1866_ == 0)
{
v___x_1868_ = v___x_1865_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v_a_1863_);
v___x_1868_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
return v___x_1868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7___boxed(lean_object* v_ctx_1871_, lean_object* v_a_1872_, lean_object* v_t_1873_, lean_object* v_init_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_){
_start:
{
uint8_t v_a_143276__boxed_1886_; lean_object* v_res_1887_; 
v_a_143276__boxed_1886_ = lean_unbox(v_a_1872_);
v_res_1887_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(v_ctx_1871_, v_a_143276__boxed_1886_, v_t_1873_, v_init_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_);
lean_dec(v___y_1884_);
lean_dec_ref(v___y_1883_);
lean_dec(v___y_1882_);
lean_dec_ref(v___y_1881_);
lean_dec(v___y_1880_);
lean_dec_ref(v___y_1879_);
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1877_);
lean_dec(v___y_1876_);
lean_dec(v___y_1875_);
lean_dec_ref(v_t_1873_);
return v_res_1887_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1(void){
_start:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
v___x_1891_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0));
v___x_1892_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__6___closed__5));
v___x_1893_ = l_Lean_Name_append(v___x_1892_, v___x_1891_);
return v___x_1893_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(lean_object* v_as_1894_, size_t v_i_1895_, size_t v_stop_1896_, lean_object* v_b_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_){
_start:
{
lean_object* v_a_1910_; uint8_t v___x_1914_; 
v___x_1914_ = lean_usize_dec_eq(v_i_1895_, v_stop_1896_);
if (v___x_1914_ == 0)
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = lean_array_uget_borrowed(v_as_1894_, v_i_1895_);
v___x_1916_ = l_Lean_Meta_Grind_isKnownCaseSplit___redArg(v___x_1915_, v___y_1898_);
if (lean_obj_tag(v___x_1916_) == 0)
{
lean_object* v_a_1917_; uint8_t v___x_1918_; 
v_a_1917_ = lean_ctor_get(v___x_1916_, 0);
lean_inc(v_a_1917_);
lean_dec_ref_known(v___x_1916_, 1);
v___x_1918_ = lean_unbox(v_a_1917_);
lean_dec(v_a_1917_);
if (v___x_1918_ == 0)
{
if (lean_obj_tag(v___x_1915_) == 2)
{
lean_object* v_a_1919_; lean_object* v_b_1920_; lean_object* v_eq_1921_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v___y_1933_; lean_object* v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v_toCold_1977_; lean_object* v_options_1978_; uint8_t v_hasTrace_1979_; 
v_a_1919_ = lean_ctor_get(v___x_1915_, 0);
v_b_1920_ = lean_ctor_get(v___x_1915_, 1);
v_eq_1921_ = lean_ctor_get(v___x_1915_, 3);
v_toCold_1977_ = lean_ctor_get(v___y_1906_, 0);
v_options_1978_ = lean_ctor_get(v_toCold_1977_, 2);
v_hasTrace_1979_ = lean_ctor_get_uint8(v_options_1978_, sizeof(void*)*1);
if (v_hasTrace_1979_ == 0)
{
v___y_1946_ = v___y_1898_;
v___y_1947_ = v___y_1899_;
v___y_1948_ = v___y_1900_;
v___y_1949_ = v___y_1901_;
v___y_1950_ = v___y_1902_;
v___y_1951_ = v___y_1903_;
v___y_1952_ = v___y_1904_;
v___y_1953_ = v___y_1905_;
v___y_1954_ = v___y_1906_;
v___y_1955_ = v___y_1907_;
goto v___jp_1945_;
}
else
{
lean_object* v_inheritedTraceOptions_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; uint8_t v___x_1983_; 
v_inheritedTraceOptions_1980_ = lean_ctor_get(v_toCold_1977_, 11);
v___x_1981_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__0));
v___x_1982_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___closed__1);
v___x_1983_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1980_, v_options_1978_, v___x_1982_);
if (v___x_1983_ == 0)
{
v___y_1946_ = v___y_1898_;
v___y_1947_ = v___y_1899_;
v___y_1948_ = v___y_1900_;
v___y_1949_ = v___y_1901_;
v___y_1950_ = v___y_1902_;
v___y_1951_ = v___y_1903_;
v___y_1952_ = v___y_1904_;
v___y_1953_ = v___y_1905_;
v___y_1954_ = v___y_1906_;
v___y_1955_ = v___y_1907_;
goto v___jp_1945_;
}
else
{
lean_object* v___x_1984_; lean_object* v___x_1985_; 
lean_inc_ref(v_eq_1921_);
v___x_1984_ = l_Lean_MessageData_ofExpr(v_eq_1921_);
v___x_1985_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v___x_1981_, v___x_1984_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
if (lean_obj_tag(v___x_1985_) == 0)
{
lean_dec_ref_known(v___x_1985_, 1);
v___y_1946_ = v___y_1898_;
v___y_1947_ = v___y_1899_;
v___y_1948_ = v___y_1900_;
v___y_1949_ = v___y_1901_;
v___y_1950_ = v___y_1902_;
v___y_1951_ = v___y_1903_;
v___y_1952_ = v___y_1904_;
v___y_1953_ = v___y_1905_;
v___y_1954_ = v___y_1906_;
v___y_1955_ = v___y_1907_;
goto v___jp_1945_;
}
else
{
lean_object* v_a_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1993_; 
lean_dec_ref(v_b_1897_);
v_a_1986_ = lean_ctor_get(v___x_1985_, 0);
v_isSharedCheck_1993_ = !lean_is_exclusive(v___x_1985_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1988_ = v___x_1985_;
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_a_1986_);
lean_dec(v___x_1985_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1991_; 
if (v_isShared_1989_ == 0)
{
v___x_1991_ = v___x_1988_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_a_1986_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
return v___x_1991_;
}
}
}
}
}
v___jp_1922_:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___x_1934_ = lean_box(0);
lean_inc_ref(v_eq_1921_);
v___x_1935_ = lean_grind_internalize(v_eq_1921_, v___y_1933_, v___x_1934_, v___y_1932_, v___y_1928_, v___y_1929_, v___y_1926_, v___y_1925_, v___y_1931_, v___y_1927_, v___y_1930_, v___y_1923_, v___y_1924_);
if (lean_obj_tag(v___x_1935_) == 0)
{
lean_object* v___x_1936_; 
lean_dec_ref_known(v___x_1935_, 1);
lean_inc_ref(v___x_1915_);
v___x_1936_ = lean_array_push(v_b_1897_, v___x_1915_);
v_a_1910_ = v___x_1936_;
goto v___jp_1909_;
}
else
{
lean_object* v_a_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1944_; 
lean_dec_ref(v_b_1897_);
v_a_1937_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_1944_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1939_ = v___x_1935_;
v_isShared_1940_ = v_isSharedCheck_1944_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_a_1937_);
lean_dec(v___x_1935_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1944_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v___x_1942_; 
if (v_isShared_1940_ == 0)
{
v___x_1942_ = v___x_1939_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v_a_1937_);
v___x_1942_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
return v___x_1942_;
}
}
}
}
v___jp_1945_:
{
lean_object* v___x_1956_; 
v___x_1956_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_1919_, v___y_1946_);
if (lean_obj_tag(v___x_1956_) == 0)
{
lean_object* v_a_1957_; lean_object* v___x_1958_; 
v_a_1957_ = lean_ctor_get(v___x_1956_, 0);
lean_inc(v_a_1957_);
lean_dec_ref_known(v___x_1956_, 1);
v___x_1958_ = l_Lean_Meta_Grind_getGeneration___redArg(v_b_1920_, v___y_1946_);
if (lean_obj_tag(v___x_1958_) == 0)
{
lean_object* v_a_1959_; uint8_t v___x_1960_; 
v_a_1959_ = lean_ctor_get(v___x_1958_, 0);
lean_inc(v_a_1959_);
lean_dec_ref_known(v___x_1958_, 1);
v___x_1960_ = lean_nat_dec_le(v_a_1957_, v_a_1959_);
if (v___x_1960_ == 0)
{
lean_dec(v_a_1959_);
v___y_1923_ = v___y_1954_;
v___y_1924_ = v___y_1955_;
v___y_1925_ = v___y_1950_;
v___y_1926_ = v___y_1949_;
v___y_1927_ = v___y_1952_;
v___y_1928_ = v___y_1947_;
v___y_1929_ = v___y_1948_;
v___y_1930_ = v___y_1953_;
v___y_1931_ = v___y_1951_;
v___y_1932_ = v___y_1946_;
v___y_1933_ = v_a_1957_;
goto v___jp_1922_;
}
else
{
lean_dec(v_a_1957_);
v___y_1923_ = v___y_1954_;
v___y_1924_ = v___y_1955_;
v___y_1925_ = v___y_1950_;
v___y_1926_ = v___y_1949_;
v___y_1927_ = v___y_1952_;
v___y_1928_ = v___y_1947_;
v___y_1929_ = v___y_1948_;
v___y_1930_ = v___y_1953_;
v___y_1931_ = v___y_1951_;
v___y_1932_ = v___y_1946_;
v___y_1933_ = v_a_1959_;
goto v___jp_1922_;
}
}
else
{
lean_object* v_a_1961_; lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1968_; 
lean_dec(v_a_1957_);
lean_dec_ref(v_b_1897_);
v_a_1961_ = lean_ctor_get(v___x_1958_, 0);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1963_ = v___x_1958_;
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
else
{
lean_inc(v_a_1961_);
lean_dec(v___x_1958_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1966_; 
if (v_isShared_1964_ == 0)
{
v___x_1966_ = v___x_1963_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_a_1961_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
}
else
{
lean_object* v_a_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1976_; 
lean_dec_ref(v_b_1897_);
v_a_1969_ = lean_ctor_get(v___x_1956_, 0);
v_isSharedCheck_1976_ = !lean_is_exclusive(v___x_1956_);
if (v_isSharedCheck_1976_ == 0)
{
v___x_1971_ = v___x_1956_;
v_isShared_1972_ = v_isSharedCheck_1976_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_a_1969_);
lean_dec(v___x_1956_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1976_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1974_; 
if (v_isShared_1972_ == 0)
{
v___x_1974_ = v___x_1971_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v_a_1969_);
v___x_1974_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
return v___x_1974_;
}
}
}
}
}
else
{
v_a_1910_ = v_b_1897_;
goto v___jp_1909_;
}
}
else
{
v_a_1910_ = v_b_1897_;
goto v___jp_1909_;
}
}
else
{
lean_object* v_a_1994_; lean_object* v___x_1996_; uint8_t v_isShared_1997_; uint8_t v_isSharedCheck_2001_; 
lean_dec_ref(v_b_1897_);
v_a_1994_ = lean_ctor_get(v___x_1916_, 0);
v_isSharedCheck_2001_ = !lean_is_exclusive(v___x_1916_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1996_ = v___x_1916_;
v_isShared_1997_ = v_isSharedCheck_2001_;
goto v_resetjp_1995_;
}
else
{
lean_inc(v_a_1994_);
lean_dec(v___x_1916_);
v___x_1996_ = lean_box(0);
v_isShared_1997_ = v_isSharedCheck_2001_;
goto v_resetjp_1995_;
}
v_resetjp_1995_:
{
lean_object* v___x_1999_; 
if (v_isShared_1997_ == 0)
{
v___x_1999_ = v___x_1996_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_a_1994_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
}
}
else
{
lean_object* v___x_2002_; 
v___x_2002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2002_, 0, v_b_1897_);
return v___x_2002_;
}
v___jp_1909_:
{
size_t v___x_1911_; size_t v___x_1912_; 
v___x_1911_ = ((size_t)1ULL);
v___x_1912_ = lean_usize_add(v_i_1895_, v___x_1911_);
v_i_1895_ = v___x_1912_;
v_b_1897_ = v_a_1910_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17___boxed(lean_object* v_as_2003_, lean_object* v_i_2004_, lean_object* v_stop_2005_, lean_object* v_b_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_){
_start:
{
size_t v_i_boxed_2018_; size_t v_stop_boxed_2019_; lean_object* v_res_2020_; 
v_i_boxed_2018_ = lean_unbox_usize(v_i_2004_);
lean_dec(v_i_2004_);
v_stop_boxed_2019_ = lean_unbox_usize(v_stop_2005_);
lean_dec(v_stop_2005_);
v_res_2020_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_2003_, v_i_boxed_2018_, v_stop_boxed_2019_, v_b_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
lean_dec(v___y_2014_);
lean_dec_ref(v___y_2013_);
lean_dec(v___y_2012_);
lean_dec_ref(v___y_2011_);
lean_dec(v___y_2010_);
lean_dec_ref(v___y_2009_);
lean_dec(v___y_2008_);
lean_dec(v___y_2007_);
lean_dec_ref(v_as_2003_);
return v_res_2020_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(lean_object* v_as_2023_, lean_object* v_start_2024_, lean_object* v_stop_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
lean_object* v___x_2037_; uint8_t v___x_2038_; 
v___x_2037_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___closed__0));
v___x_2038_ = lean_nat_dec_lt(v_start_2024_, v_stop_2025_);
if (v___x_2038_ == 0)
{
lean_object* v___x_2039_; 
v___x_2039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2039_, 0, v___x_2037_);
return v___x_2039_;
}
else
{
lean_object* v___x_2040_; uint8_t v___x_2041_; 
v___x_2040_ = lean_array_get_size(v_as_2023_);
v___x_2041_ = lean_nat_dec_le(v_stop_2025_, v___x_2040_);
if (v___x_2041_ == 0)
{
uint8_t v___x_2042_; 
v___x_2042_ = lean_nat_dec_lt(v_start_2024_, v___x_2040_);
if (v___x_2042_ == 0)
{
lean_object* v___x_2043_; 
v___x_2043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2037_);
return v___x_2043_;
}
else
{
size_t v___x_2044_; size_t v___x_2045_; lean_object* v___x_2046_; 
v___x_2044_ = lean_usize_of_nat(v_start_2024_);
v___x_2045_ = lean_usize_of_nat(v___x_2040_);
v___x_2046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_2023_, v___x_2044_, v___x_2045_, v___x_2037_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
return v___x_2046_;
}
}
else
{
size_t v___x_2047_; size_t v___x_2048_; lean_object* v___x_2049_; 
v___x_2047_ = lean_usize_of_nat(v_start_2024_);
v___x_2048_ = lean_usize_of_nat(v_stop_2025_);
v___x_2049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8_spec__17(v_as_2023_, v___x_2047_, v___x_2048_, v___x_2037_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
return v___x_2049_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8___boxed(lean_object* v_as_2050_, lean_object* v_start_2051_, lean_object* v_stop_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_){
_start:
{
lean_object* v_res_2064_; 
v_res_2064_ = l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(v_as_2050_, v_start_2051_, v_stop_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_, v___y_2060_, v___y_2061_, v___y_2062_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
lean_dec(v___y_2060_);
lean_dec_ref(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec_ref(v___y_2057_);
lean_dec(v___y_2056_);
lean_dec_ref(v___y_2055_);
lean_dec(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec(v_stop_2052_);
lean_dec(v_start_2051_);
lean_dec_ref(v_as_2050_);
return v_res_2064_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__0(void){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2065_ = lean_box(0);
v___x_2066_ = lean_unsigned_to_nat(16u);
v___x_2067_ = lean_mk_array(v___x_2066_, v___x_2065_);
return v___x_2067_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__1(void){
_start:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; 
v___x_2068_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__0, &l_Lean_Meta_Grind_mbtc___closed__0_once, _init_l_Lean_Meta_Grind_mbtc___closed__0);
v___x_2069_ = lean_unsigned_to_nat(0u);
v___x_2070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
lean_ctor_set(v___x_2070_, 1, v___x_2068_);
return v___x_2070_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mbtc___closed__2(void){
_start:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2071_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__1, &l_Lean_Meta_Grind_mbtc___closed__1_once, _init_l_Lean_Meta_Grind_mbtc___closed__1);
v___x_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2071_);
lean_ctor_set(v___x_2072_, 1, v___x_2071_);
return v___x_2072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc(lean_object* v_ctx_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_2076_);
if (lean_obj_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2203_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 0);
v_isSharedCheck_2203_ = !lean_is_exclusive(v___x_2085_);
if (v_isSharedCheck_2203_ == 0)
{
v___x_2088_ = v___x_2085_;
v_isShared_2089_ = v_isSharedCheck_2203_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_a_2086_);
lean_dec(v___x_2085_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2203_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
uint8_t v_mbtc_2090_; 
v_mbtc_2090_ = lean_ctor_get_uint8(v_a_2086_, sizeof(void*)*19 + 19);
lean_dec(v_a_2086_);
if (v_mbtc_2090_ == 0)
{
lean_object* v___x_2091_; lean_object* v___x_2093_; 
lean_dec_ref(v_ctx_2073_);
v___x_2091_ = lean_box(v_mbtc_2090_);
if (v_isShared_2089_ == 0)
{
lean_ctor_set(v___x_2088_, 0, v___x_2091_);
v___x_2093_ = v___x_2088_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v___x_2091_);
v___x_2093_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
return v___x_2093_;
}
}
else
{
lean_object* v___x_2095_; 
lean_del_object(v___x_2088_);
v___x_2095_ = l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(v_a_2076_, v_a_2077_);
if (lean_obj_tag(v___x_2095_) == 0)
{
lean_object* v_a_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2202_; 
v_a_2096_ = lean_ctor_get(v___x_2095_, 0);
v_isSharedCheck_2202_ = !lean_is_exclusive(v___x_2095_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2098_ = v___x_2095_;
v_isShared_2099_ = v_isSharedCheck_2202_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_a_2096_);
lean_dec(v___x_2095_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2202_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
uint8_t v___x_2100_; 
v___x_2100_ = lean_unbox(v_a_2096_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v_toGoalState_2103_; lean_object* v_exprs_2104_; lean_object* v___x_2105_; uint8_t v___x_2106_; lean_object* v___x_2107_; 
lean_del_object(v___x_2098_);
v___x_2101_ = lean_unsigned_to_nat(0u);
v___x_2102_ = lean_st_ref_get(v_a_2074_);
v_toGoalState_2103_ = lean_ctor_get(v___x_2102_, 0);
lean_inc_ref(v_toGoalState_2103_);
lean_dec(v___x_2102_);
v_exprs_2104_ = lean_ctor_get(v_toGoalState_2103_, 2);
lean_inc_ref(v_exprs_2104_);
lean_dec_ref(v_toGoalState_2103_);
v___x_2105_ = lean_obj_once(&l_Lean_Meta_Grind_mbtc___closed__2, &l_Lean_Meta_Grind_mbtc___closed__2_once, _init_l_Lean_Meta_Grind_mbtc___closed__2);
v___x_2106_ = lean_unbox(v_a_2096_);
v___x_2107_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_mbtc_spec__7(v_ctx_2073_, v___x_2106_, v_exprs_2104_, v___x_2105_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
lean_dec_ref(v_exprs_2104_);
if (lean_obj_tag(v___x_2107_) == 0)
{
lean_object* v_a_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2188_; 
v_a_2108_ = lean_ctor_get(v___x_2107_, 0);
v_isSharedCheck_2188_ = !lean_is_exclusive(v___x_2107_);
if (v_isSharedCheck_2188_ == 0)
{
v___x_2110_ = v___x_2107_;
v_isShared_2111_ = v_isSharedCheck_2188_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_a_2108_);
lean_dec(v___x_2107_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2188_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v_snd_2112_; lean_object* v_size_2113_; lean_object* v_buckets_2114_; uint8_t v___x_2115_; lean_object* v___y_2117_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2167_; lean_object* v___y_2168_; lean_object* v___y_2169_; lean_object* v___y_2170_; lean_object* v___y_2173_; 
v_snd_2112_ = lean_ctor_get(v_a_2108_, 1);
lean_inc(v_snd_2112_);
lean_dec(v_a_2108_);
v_size_2113_ = lean_ctor_get(v_snd_2112_, 0);
lean_inc(v_size_2113_);
v_buckets_2114_ = lean_ctor_get(v_snd_2112_, 1);
lean_inc_ref(v_buckets_2114_);
lean_dec(v_snd_2112_);
v___x_2115_ = lean_nat_dec_eq(v_size_2113_, v___x_2101_);
if (v___x_2115_ == 0)
{
lean_object* v___x_2179_; lean_object* v___x_2180_; uint8_t v___x_2181_; 
lean_del_object(v___x_2110_);
lean_dec(v_a_2096_);
v___x_2179_ = lean_mk_empty_array_with_capacity(v_size_2113_);
lean_dec(v_size_2113_);
v___x_2180_ = lean_array_get_size(v_buckets_2114_);
v___x_2181_ = lean_nat_dec_lt(v___x_2101_, v___x_2180_);
if (v___x_2181_ == 0)
{
lean_dec_ref(v_buckets_2114_);
v___y_2173_ = v___x_2179_;
goto v___jp_2172_;
}
else
{
size_t v___x_2182_; size_t v___x_2183_; lean_object* v___x_2184_; 
v___x_2182_ = ((size_t)0ULL);
v___x_2183_ = lean_usize_of_nat(v___x_2180_);
v___x_2184_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_mbtc_spec__12(v_buckets_2114_, v___x_2182_, v___x_2183_, v___x_2179_);
lean_dec_ref(v_buckets_2114_);
v___y_2173_ = v___x_2184_;
goto v___jp_2172_;
}
}
else
{
lean_object* v___x_2186_; 
lean_dec_ref(v_buckets_2114_);
lean_dec(v_size_2113_);
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 0, v_a_2096_);
v___x_2186_ = v___x_2110_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2187_; 
v_reuseFailAlloc_2187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2187_, 0, v_a_2096_);
v___x_2186_ = v_reuseFailAlloc_2187_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
return v___x_2186_;
}
}
v___jp_2116_:
{
lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2118_ = lean_array_get_size(v___y_2117_);
v___x_2119_ = l_Array_filterMapM___at___00Lean_Meta_Grind_mbtc_spec__8(v___y_2117_, v___x_2101_, v___x_2118_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
lean_dec_ref(v___y_2117_);
if (lean_obj_tag(v___x_2119_) == 0)
{
lean_object* v_a_2120_; lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2151_; 
v_a_2120_ = lean_ctor_get(v___x_2119_, 0);
v_isSharedCheck_2151_ = !lean_is_exclusive(v___x_2119_);
if (v_isSharedCheck_2151_ == 0)
{
v___x_2122_ = v___x_2119_;
v_isShared_2123_ = v_isSharedCheck_2151_;
goto v_resetjp_2121_;
}
else
{
lean_inc(v_a_2120_);
lean_dec(v___x_2119_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2151_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
lean_object* v___x_2124_; uint8_t v___x_2125_; 
v___x_2124_ = lean_array_get_size(v_a_2120_);
v___x_2125_ = lean_nat_dec_eq(v___x_2124_, v___x_2101_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2126_; size_t v_sz_2127_; size_t v___x_2128_; lean_object* v___x_2129_; 
lean_del_object(v___x_2122_);
v___x_2126_ = lean_box(0);
v_sz_2127_ = lean_array_size(v_a_2120_);
v___x_2128_ = ((size_t)0ULL);
v___x_2129_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mbtc_spec__9(v_a_2120_, v_sz_2127_, v___x_2128_, v___x_2126_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
lean_dec(v_a_2120_);
if (lean_obj_tag(v___x_2129_) == 0)
{
lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2137_; 
v_isSharedCheck_2137_ = !lean_is_exclusive(v___x_2129_);
if (v_isSharedCheck_2137_ == 0)
{
lean_object* v_unused_2138_; 
v_unused_2138_ = lean_ctor_get(v___x_2129_, 0);
lean_dec(v_unused_2138_);
v___x_2131_ = v___x_2129_;
v_isShared_2132_ = v_isSharedCheck_2137_;
goto v_resetjp_2130_;
}
else
{
lean_dec(v___x_2129_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2137_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2133_; lean_object* v___x_2135_; 
v___x_2133_ = lean_box(v_mbtc_2090_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 0, v___x_2133_);
v___x_2135_ = v___x_2131_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___x_2133_);
v___x_2135_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
return v___x_2135_;
}
}
}
else
{
lean_object* v_a_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2146_; 
v_a_2139_ = lean_ctor_get(v___x_2129_, 0);
v_isSharedCheck_2146_ = !lean_is_exclusive(v___x_2129_);
if (v_isSharedCheck_2146_ == 0)
{
v___x_2141_ = v___x_2129_;
v_isShared_2142_ = v_isSharedCheck_2146_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_a_2139_);
lean_dec(v___x_2129_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2146_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2144_; 
if (v_isShared_2142_ == 0)
{
v___x_2144_ = v___x_2141_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v_a_2139_);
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
lean_object* v___x_2147_; lean_object* v___x_2149_; 
lean_dec(v_a_2120_);
v___x_2147_ = lean_box(v___x_2115_);
if (v_isShared_2123_ == 0)
{
lean_ctor_set(v___x_2122_, 0, v___x_2147_);
v___x_2149_ = v___x_2122_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2147_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
}
}
else
{
lean_object* v_a_2152_; lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2159_; 
v_a_2152_ = lean_ctor_get(v___x_2119_, 0);
v_isSharedCheck_2159_ = !lean_is_exclusive(v___x_2119_);
if (v_isSharedCheck_2159_ == 0)
{
v___x_2154_ = v___x_2119_;
v_isShared_2155_ = v_isSharedCheck_2159_;
goto v_resetjp_2153_;
}
else
{
lean_inc(v_a_2152_);
lean_dec(v___x_2119_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2159_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
lean_object* v___x_2157_; 
if (v_isShared_2155_ == 0)
{
v___x_2157_ = v___x_2154_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v_a_2152_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
return v___x_2157_;
}
}
}
}
v___jp_2160_:
{
lean_object* v___x_2165_; 
v___x_2165_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v___y_2162_, v___y_2163_, v___y_2161_, v___y_2164_);
lean_dec(v___y_2164_);
lean_dec(v___y_2162_);
v___y_2117_ = v___x_2165_;
goto v___jp_2116_;
}
v___jp_2166_:
{
uint8_t v___x_2171_; 
v___x_2171_ = lean_nat_dec_le(v___y_2170_, v___y_2167_);
if (v___x_2171_ == 0)
{
lean_dec(v___y_2167_);
lean_inc(v___y_2170_);
v___y_2161_ = v___y_2170_;
v___y_2162_ = v___y_2168_;
v___y_2163_ = v___y_2169_;
v___y_2164_ = v___y_2170_;
goto v___jp_2160_;
}
else
{
v___y_2161_ = v___y_2170_;
v___y_2162_ = v___y_2168_;
v___y_2163_ = v___y_2169_;
v___y_2164_ = v___y_2167_;
goto v___jp_2160_;
}
}
v___jp_2172_:
{
lean_object* v___x_2174_; uint8_t v___x_2175_; 
v___x_2174_ = lean_array_get_size(v___y_2173_);
v___x_2175_ = lean_nat_dec_eq(v___x_2174_, v___x_2101_);
if (v___x_2175_ == 0)
{
lean_object* v___x_2176_; lean_object* v___x_2177_; uint8_t v___x_2178_; 
v___x_2176_ = lean_unsigned_to_nat(1u);
v___x_2177_ = lean_nat_sub(v___x_2174_, v___x_2176_);
v___x_2178_ = lean_nat_dec_le(v___x_2101_, v___x_2177_);
if (v___x_2178_ == 0)
{
lean_inc(v___x_2177_);
v___y_2167_ = v___x_2177_;
v___y_2168_ = v___x_2174_;
v___y_2169_ = v___y_2173_;
v___y_2170_ = v___x_2177_;
goto v___jp_2166_;
}
else
{
v___y_2167_ = v___x_2177_;
v___y_2168_ = v___x_2174_;
v___y_2169_ = v___y_2173_;
v___y_2170_ = v___x_2101_;
goto v___jp_2166_;
}
}
else
{
v___y_2117_ = v___y_2173_;
goto v___jp_2116_;
}
}
}
}
else
{
lean_object* v_a_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2196_; 
lean_dec(v_a_2096_);
v_a_2189_ = lean_ctor_get(v___x_2107_, 0);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2107_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2191_ = v___x_2107_;
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_a_2189_);
lean_dec(v___x_2107_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2194_; 
if (v_isShared_2192_ == 0)
{
v___x_2194_ = v___x_2191_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_a_2189_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
return v___x_2194_;
}
}
}
}
else
{
uint8_t v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2200_; 
lean_dec(v_a_2096_);
lean_dec_ref(v_ctx_2073_);
v___x_2197_ = 0;
v___x_2198_ = lean_box(v___x_2197_);
if (v_isShared_2099_ == 0)
{
lean_ctor_set(v___x_2098_, 0, v___x_2198_);
v___x_2200_ = v___x_2098_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v___x_2198_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
return v___x_2200_;
}
}
}
}
else
{
lean_dec_ref(v_ctx_2073_);
return v___x_2095_;
}
}
}
}
else
{
lean_object* v_a_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2211_; 
lean_dec_ref(v_ctx_2073_);
v_a_2204_ = lean_ctor_get(v___x_2085_, 0);
v_isSharedCheck_2211_ = !lean_is_exclusive(v___x_2085_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2206_ = v___x_2085_;
v_isShared_2207_ = v_isSharedCheck_2211_;
goto v_resetjp_2205_;
}
else
{
lean_inc(v_a_2204_);
lean_dec(v___x_2085_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2211_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v___x_2209_; 
if (v_isShared_2207_ == 0)
{
v___x_2209_ = v___x_2206_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_a_2204_);
v___x_2209_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
return v___x_2209_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mbtc___boxed(lean_object* v_ctx_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_){
_start:
{
lean_object* v_res_2224_; 
v_res_2224_ = l_Lean_Meta_Grind_mbtc(v_ctx_2212_, v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
lean_dec(v_a_2222_);
lean_dec_ref(v_a_2221_);
lean_dec(v_a_2220_);
lean_dec_ref(v_a_2219_);
lean_dec(v_a_2218_);
lean_dec_ref(v_a_2217_);
lean_dec(v_a_2216_);
lean_dec_ref(v_a_2215_);
lean_dec(v_a_2214_);
lean_dec(v_a_2213_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(lean_object* v_cls_2225_, lean_object* v_msg_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_){
_start:
{
lean_object* v___x_2238_; 
v___x_2238_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___redArg(v_cls_2225_, v_msg_2226_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_);
return v___x_2238_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0___boxed(lean_object* v_cls_2239_, lean_object* v_msg_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v_res_2252_; 
v_res_2252_ = l_Lean_addTrace___at___00Lean_Meta_Grind_mbtc_spec__0(v_cls_2239_, v_msg_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_);
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
lean_dec_ref(v___y_2243_);
lean_dec(v___y_2242_);
lean_dec(v___y_2241_);
return v_res_2252_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1(lean_object* v_00_u03b2_2253_, lean_object* v_m_2254_, lean_object* v_a_2255_, lean_object* v_b_2256_){
_start:
{
lean_object* v___x_2257_; 
v___x_2257_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1___redArg(v_m_2254_, v_a_2255_, v_b_2256_);
return v___x_2257_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(lean_object* v_00_u03b2_2258_, lean_object* v_m_2259_, lean_object* v_a_2260_){
_start:
{
lean_object* v___x_2261_; 
v___x_2261_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___redArg(v_m_2259_, v_a_2260_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2___boxed(lean_object* v_00_u03b2_2262_, lean_object* v_m_2263_, lean_object* v_a_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2(v_00_u03b2_2262_, v_m_2263_, v_a_2264_);
lean_dec_ref(v_a_2264_);
lean_dec_ref(v_m_2263_);
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(lean_object* v_ctx_2266_, lean_object* v_val_2267_, lean_object* v___x_2268_, lean_object* v___x_2269_, lean_object* v_as_2270_, lean_object* v_as_x27_2271_, lean_object* v_b_2272_, lean_object* v_a_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_){
_start:
{
lean_object* v___x_2285_; 
v___x_2285_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___redArg(v_ctx_2266_, v_val_2267_, v___x_2268_, v___x_2269_, v_as_x27_2271_, v_b_2272_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4___boxed(lean_object** _args){
lean_object* v_ctx_2286_ = _args[0];
lean_object* v_val_2287_ = _args[1];
lean_object* v___x_2288_ = _args[2];
lean_object* v___x_2289_ = _args[3];
lean_object* v_as_2290_ = _args[4];
lean_object* v_as_x27_2291_ = _args[5];
lean_object* v_b_2292_ = _args[6];
lean_object* v_a_2293_ = _args[7];
lean_object* v___y_2294_ = _args[8];
lean_object* v___y_2295_ = _args[9];
lean_object* v___y_2296_ = _args[10];
lean_object* v___y_2297_ = _args[11];
lean_object* v___y_2298_ = _args[12];
lean_object* v___y_2299_ = _args[13];
lean_object* v___y_2300_ = _args[14];
lean_object* v___y_2301_ = _args[15];
lean_object* v___y_2302_ = _args[16];
lean_object* v___y_2303_ = _args[17];
lean_object* v___y_2304_ = _args[18];
_start:
{
lean_object* v_res_2305_; 
v_res_2305_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_mbtc_spec__4(v_ctx_2286_, v_val_2287_, v___x_2288_, v___x_2289_, v_as_2290_, v_as_x27_2291_, v_b_2292_, v_a_2293_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
lean_dec(v___y_2301_);
lean_dec_ref(v___y_2300_);
lean_dec(v___y_2299_);
lean_dec_ref(v___y_2298_);
lean_dec(v___y_2297_);
lean_dec_ref(v___y_2296_);
lean_dec(v___y_2295_);
lean_dec(v___y_2294_);
lean_dec(v_as_x27_2291_);
lean_dec(v_as_2290_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5(lean_object* v_00_u03b2_2306_, lean_object* v_m_2307_, lean_object* v_a_2308_, lean_object* v_b_2309_){
_start:
{
lean_object* v___x_2310_; 
v___x_2310_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5___redArg(v_m_2307_, v_a_2308_, v_b_2309_);
return v___x_2310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10(lean_object* v_n_2311_, lean_object* v_as_2312_, lean_object* v_lo_2313_, lean_object* v_hi_2314_, lean_object* v_w_2315_, lean_object* v_hlo_2316_, lean_object* v_hhi_2317_){
_start:
{
lean_object* v___x_2318_; 
v___x_2318_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___redArg(v_n_2311_, v_as_2312_, v_lo_2313_, v_hi_2314_);
return v___x_2318_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10___boxed(lean_object* v_n_2319_, lean_object* v_as_2320_, lean_object* v_lo_2321_, lean_object* v_hi_2322_, lean_object* v_w_2323_, lean_object* v_hlo_2324_, lean_object* v_hhi_2325_){
_start:
{
lean_object* v_res_2326_; 
v_res_2326_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10(v_n_2319_, v_as_2320_, v_lo_2321_, v_hi_2322_, v_w_2323_, v_hlo_2324_, v_hhi_2325_);
lean_dec(v_hi_2322_);
lean_dec(v_n_2319_);
return v_res_2326_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(lean_object* v_00_u03b2_2327_, lean_object* v_a_2328_, lean_object* v_x_2329_){
_start:
{
uint8_t v___x_2330_; 
v___x_2330_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___redArg(v_a_2328_, v_x_2329_);
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2331_, lean_object* v_a_2332_, lean_object* v_x_2333_){
_start:
{
uint8_t v_res_2334_; lean_object* v_r_2335_; 
v_res_2334_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__2(v_00_u03b2_2331_, v_a_2332_, v_x_2333_);
lean_dec(v_x_2333_);
lean_dec_ref(v_a_2332_);
v_r_2335_ = lean_box(v_res_2334_);
return v_r_2335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3(lean_object* v_00_u03b2_2336_, lean_object* v_data_2337_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3___redArg(v_data_2337_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(lean_object* v_00_u03b2_2339_, lean_object* v_a_2340_, lean_object* v_x_2341_){
_start:
{
lean_object* v___x_2342_; 
v___x_2342_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___redArg(v_a_2340_, v_x_2341_);
return v___x_2342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2343_, lean_object* v_a_2344_, lean_object* v_x_2345_){
_start:
{
lean_object* v_res_2346_; 
v_res_2346_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_mbtc_spec__2_spec__5(v_00_u03b2_2343_, v_a_2344_, v_x_2345_);
lean_dec(v_x_2345_);
lean_dec_ref(v_a_2344_);
return v_res_2346_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(lean_object* v_00_u03b2_2347_, lean_object* v_a_2348_, lean_object* v_x_2349_){
_start:
{
uint8_t v___x_2350_; 
v___x_2350_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___redArg(v_a_2348_, v_x_2349_);
return v___x_2350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2351_, lean_object* v_a_2352_, lean_object* v_x_2353_){
_start:
{
uint8_t v_res_2354_; lean_object* v_r_2355_; 
v_res_2354_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__9(v_00_u03b2_2351_, v_a_2352_, v_x_2353_);
lean_dec(v_x_2353_);
lean_dec_ref(v_a_2352_);
v_r_2355_ = lean_box(v_res_2354_);
return v_r_2355_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10(lean_object* v_00_u03b2_2356_, lean_object* v_data_2357_){
_start:
{
lean_object* v___x_2358_; 
v___x_2358_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10___redArg(v_data_2357_);
return v___x_2358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11(lean_object* v_00_u03b2_2359_, lean_object* v_a_2360_, lean_object* v_b_2361_, lean_object* v_x_2362_){
_start:
{
lean_object* v___x_2363_; 
v___x_2363_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__11___redArg(v_a_2360_, v_b_2361_, v_x_2362_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20(lean_object* v_n_2364_, lean_object* v_lo_2365_, lean_object* v_hi_2366_, lean_object* v_hhi_2367_, lean_object* v_pivot_2368_, lean_object* v_as_2369_, lean_object* v_i_2370_, lean_object* v_k_2371_, lean_object* v_ilo_2372_, lean_object* v_ik_2373_, lean_object* v_w_2374_){
_start:
{
lean_object* v___x_2375_; 
v___x_2375_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___redArg(v_hi_2366_, v_pivot_2368_, v_as_2369_, v_i_2370_, v_k_2371_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20___boxed(lean_object* v_n_2376_, lean_object* v_lo_2377_, lean_object* v_hi_2378_, lean_object* v_hhi_2379_, lean_object* v_pivot_2380_, lean_object* v_as_2381_, lean_object* v_i_2382_, lean_object* v_k_2383_, lean_object* v_ilo_2384_, lean_object* v_ik_2385_, lean_object* v_w_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Grind_mbtc_spec__10_spec__20(v_n_2376_, v_lo_2377_, v_hi_2378_, v_hhi_2379_, v_pivot_2380_, v_as_2381_, v_i_2382_, v_k_2383_, v_ilo_2384_, v_ik_2385_, v_w_2386_);
lean_dec_ref(v_pivot_2380_);
lean_dec(v_hi_2378_);
lean_dec(v_lo_2377_);
lean_dec(v_n_2376_);
return v_res_2387_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2388_, lean_object* v_i_2389_, lean_object* v_source_2390_, lean_object* v_target_2391_){
_start:
{
lean_object* v___x_2392_; 
v___x_2392_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4___redArg(v_i_2389_, v_source_2390_, v_target_2391_);
return v___x_2392_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12(lean_object* v_00_u03b2_2393_, lean_object* v_i_2394_, lean_object* v_source_2395_, lean_object* v_target_2396_){
_start:
{
lean_object* v___x_2397_; 
v___x_2397_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12___redArg(v_i_2394_, v_source_2395_, v_target_2396_);
return v___x_2397_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16(lean_object* v_00_u03b2_2398_, lean_object* v_x_2399_, lean_object* v_x_2400_){
_start:
{
lean_object* v___x_2401_; 
v___x_2401_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Grind_mbtc_spec__1_spec__3_spec__4_spec__16___redArg(v_x_2399_, v_x_2400_);
return v___x_2401_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21(lean_object* v_00_u03b2_2402_, lean_object* v_x_2403_, lean_object* v_x_2404_){
_start:
{
lean_object* v___x_2405_; 
v___x_2405_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_mbtc_spec__5_spec__10_spec__12_spec__21___redArg(v_x_2403_, v_x_2404_);
return v___x_2405_;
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
