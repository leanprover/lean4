// Lean compiler output
// Module: Lean.Compiler.LCNF.ExtractClosed
// Imports: public import Lean.Compiler.ClosedTermCache public import Lean.Compiler.NeverExtractAttr public import Lean.Compiler.LCNF.Internalize public import Lean.Compiler.LCNF.ToExpr import Lean.Compiler.LCNF.ElimDead import Lean.Compiler.LCNF.DependsOn meta import Init.Data.FloatArray.Basic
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_dependsOn(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getMonoDecl_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_getArity___redArg(lean_object*);
uint8_t l_Lean_hasNeverExtractAttribute(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_isForall(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_CodeDecl_fvarId(lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_toExpr(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_getClosedTermName_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_cacheClosedTermName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_saveMono___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadVars(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_ExtractClosed_extractLetValue_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_extractLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_extractFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_extractArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_extractArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_ExtractClosed_extractLetValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_extractFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_extractLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ExtractClosed_isIrrelevantArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_isIrrelevantArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__2(uint8_t, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "push"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "FloatArray"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mkEmpty"};
static const lean_object* l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "emptyWithCapacity"};
static const lean_object* l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__0(size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__1;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__3;
static const lean_array_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__4_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_closed"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__5_value),LEAN_SCALAR_PTR_LITERAL(29, 126, 0, 54, 34, 229, 13, 211)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp"};
static const lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__3;
static const lean_array_object l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_visitCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_ExtractClosed_visitDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_ExtractClosed_visitCode___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ExtractClosed_visitDecl___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_visitDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Decl_extractClosed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_extractClosed___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_extractClosed___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_extractClosed___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_extractClosed___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_extractClosed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_extractClosed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_extractClosed_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_extractClosed_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_extractClosed___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_extractClosed___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_extractClosed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_extractClosed___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_extractClosed___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_extractClosed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "extractClosed"};
static const lean_object* l_Lean_Compiler_LCNF_extractClosed___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_extractClosed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(16, 21, 66, 200, 64, 129, 192, 37)}};
static const lean_object* l_Lean_Compiler_LCNF_extractClosed___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_extractClosed___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_extractClosed___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_extractClosed = (const lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_extractClosed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 14, 140, 205, 207, 60, 147, 42)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ExtractClosed"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(10, 145, 126, 90, 151, 26, 34, 9)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(139, 235, 184, 174, 76, 101, 161, 215)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(246, 112, 10, 236, 225, 168, 165, 247)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(212, 156, 124, 16, 61, 103, 21, 1)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(21, 117, 23, 217, 176, 101, 65, 172)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(60, 123, 29, 205, 113, 82, 167, 38)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(53, 54, 59, 99, 42, 73, 109, 59)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(160, 32, 233, 137, 255, 41, 188, 205)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(58, 56, 82, 205, 141, 229, 9, 9)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(155, 148, 208, 83, 164, 82, 56, 215)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(248, 36, 227, 28, 19, 166, 37, 247)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)(((size_t)(998081055) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(114, 224, 201, 26, 129, 73, 142, 133)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 11, 234, 77, 173, 247, 226, 232)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(93, 133, 36, 146, 26, 150, 84, 2)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(48, 58, 6, 47, 207, 210, 115, 225)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_ExtractClosed_extractLetValue_spec__0(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_, lean_object* v_b_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
uint8_t v___x_11_; 
v___x_11_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_11_ == 0)
{
lean_object* v___x_12_; lean_object* v___y_13_; uint8_t v___y_14_; 
v___x_12_ = lean_array_uget_borrowed(v_as_1_, v_i_2_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_extractArg(v___x_12_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
v___y_13_ = _res.v0;
v___y_14_ = _res.v1;
}
if (v___y_14_ == 0)
{
size_t v___x_15_; size_t v___x_16_; 
v___x_15_ = ((size_t)1ULL);
v___x_16_ = lean_usize_add(v_i_2_, v___x_15_);
v_i_2_ = v___x_16_;
v_b_4_ = v___y_13_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_13_, v___y_14_};
return _res;
}
}
else
{
uint8_t v_tag_19_; 
v_tag_19_ = 0;
struct lean_results_1 _res = {v_b_4_, v_tag_19_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_extractLetValue(lean_object* v_v_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
switch(lean_obj_tag(v_v_20_))
{
case 2:
{
lean_object* v_struct_27_; 
v_struct_27_ = lean_ctor_get(v_v_20_, 2);
return l_Lean_Compiler_LCNF_ExtractClosed_extractFVar(v_struct_27_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_);
}
case 3:
{
lean_object* v_args_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v___x_34_; 
v_args_30_ = lean_ctor_get(v_v_20_, 2);
v___x_31_ = lean_unsigned_to_nat(0u);
v___x_32_ = lean_array_get_size(v_args_30_);
v___x_33_ = lean_box(0);
v___x_34_ = lean_nat_dec_lt(v___x_31_, v___x_32_);
if (v___x_34_ == 0)
{
uint8_t v_tag_35_; 
v_tag_35_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_35_};
return _res;
}
else
{
size_t v___x_36_; size_t v___x_37_; 
v___x_36_ = ((size_t)0ULL);
v___x_37_ = lean_usize_of_nat(v___x_32_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_ExtractClosed_extractLetValue_spec__0(v_args_30_, v___x_36_, v___x_37_, v___x_33_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_);
}
}
case 4:
{
lean_object* v_fvarId_40_; lean_object* v_args_41_; lean_object* v___y_42_; uint8_t v___y_43_; 
v_fvarId_40_ = lean_ctor_get(v_v_20_, 0);
v_args_41_ = lean_ctor_get(v_v_20_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_extractFVar(v_fvarId_40_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_);
v___y_42_ = _res.v0;
v___y_43_ = _res.v1;
}
if (v___y_43_ == 0)
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; uint8_t v___x_47_; 
lean_dec(v___y_42_);
v___x_44_ = lean_unsigned_to_nat(0u);
v___x_45_ = lean_array_get_size(v_args_41_);
v___x_46_ = lean_box(0);
v___x_47_ = lean_nat_dec_lt(v___x_44_, v___x_45_);
if (v___x_47_ == 0)
{
uint8_t v_tag_48_; 
v_tag_48_ = 0;
struct lean_results_1 _res = {v___x_46_, v_tag_48_};
return _res;
}
else
{
size_t v___x_49_; size_t v___x_50_; 
v___x_49_ = ((size_t)0ULL);
v___x_50_ = lean_usize_of_nat(v___x_45_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_ExtractClosed_extractLetValue_spec__0(v_args_41_, v___x_49_, v___x_50_, v___x_46_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_);
}
}
else
{
struct lean_results_1 _res = {v___y_42_, v___y_43_};
return _res;
}
}
default: 
{
lean_object* v___x_53_; uint8_t v_tag_54_; 
v___x_53_ = lean_box(0);
v_tag_54_ = 0;
struct lean_results_1 _res = {v___x_53_, v_tag_54_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_extractFVar(lean_object* v_fvarId_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
uint8_t v___x_62_; lean_object* v___y_63_; uint8_t v___y_64_; 
v___x_62_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_62_, v_fvarId_55_, v_a_58_);
v___y_63_ = _res.v0;
v___y_64_ = _res.v1;
}
if (v___y_64_ == 0)
{
if (lean_obj_tag(v___y_63_) == 1)
{
lean_object* v_val_65_; lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_78_; 
v_val_65_ = lean_ctor_get(v___y_63_, 0);
v_isSharedCheck_78_ = !lean_is_exclusive(v___y_63_);
if (v_isSharedCheck_78_ == 0)
{
v___x_67_ = v___y_63_;
v_isShared_68_ = v_isSharedCheck_78_;
goto v_resetjp_66_;
}
else
{
lean_inc(v_val_65_);
lean_dec(v___y_63_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_78_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
lean_object* v___x_69_; lean_object* v___x_71_; 
v___x_69_ = lean_st_ref_take(v_a_56_);
lean_inc(v_val_65_);
if (v_isShared_68_ == 0)
{
lean_ctor_set_tag(v___x_67_, 0);
v___x_71_ = v___x_67_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_val_65_);
v___x_71_ = v_reuseFailAlloc_77_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v_value_74_; lean_object* v___y_75_; uint8_t v___y_76_; 
v___x_72_ = lean_array_push(v___x_69_, v___x_71_);
v___x_73_ = lean_st_ref_put(v_a_56_, v___x_72_);
v_value_74_ = lean_ctor_get(v_val_65_, 3);
lean_inc(v_value_74_);
lean_dec(v_val_65_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_extractLetValue(v_value_74_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
v___y_75_ = _res.v0;
v___y_76_ = _res.v1;
}
lean_dec(v_value_74_);
struct lean_results_1 _res = {v___y_75_, v___y_76_};
return _res;
}
}
}
else
{
lean_object* v___x_79_; uint8_t v_tag_80_; 
lean_dec(v___y_63_);
v___x_79_ = lean_box(0);
v_tag_80_ = 0;
struct lean_results_1 _res = {v___x_79_, v_tag_80_};
return _res;
}
}
else
{
uint8_t v_tag_81_; 
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_63_, v_tag_81_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_extractArg(lean_object* v_arg_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
if (lean_obj_tag(v_arg_82_) == 1)
{
lean_object* v_fvarId_89_; 
v_fvarId_89_ = lean_ctor_get(v_arg_82_, 0);
return l_Lean_Compiler_LCNF_ExtractClosed_extractFVar(v_fvarId_89_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_);
}
else
{
lean_object* v___x_92_; uint8_t v_tag_93_; 
v___x_92_ = lean_box(0);
v_tag_93_ = 0;
struct lean_results_1 _res = {v___x_92_, v_tag_93_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_extractArg___boxed(lean_object* v_arg_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_extractArg(v_arg_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec(v_a_95_);
lean_dec(v_arg_94_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_ExtractClosed_extractLetValue_spec__0___boxed(lean_object* v_as_102_, lean_object* v_i_103_, lean_object* v_stop_104_, lean_object* v_b_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
size_t v_i_boxed_112_; size_t v_stop_boxed_113_; lean_object* v_res_114_; 
v_i_boxed_112_ = lean_unbox_usize(v_i_103_);
lean_dec(v_i_103_);
v_stop_boxed_113_ = lean_unbox_usize(v_stop_104_);
lean_dec(v_stop_104_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_ExtractClosed_extractLetValue_spec__0(v_as_102_, v_i_boxed_112_, v_stop_boxed_113_, v_b_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v_as_102_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_extractFVar___boxed(lean_object* v_fvarId_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_extractFVar(v_fvarId_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v_a_120_);
lean_dec_ref(v_a_119_);
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec(v_fvarId_115_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_extractLetValue___boxed(lean_object* v_v_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_extractLetValue(v_v_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
lean_dec(v_a_124_);
lean_dec(v_v_123_);
return v_res_130_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ExtractClosed_isIrrelevantArg(lean_object* v_arg_131_){
_start:
{
if (lean_obj_tag(v_arg_131_) == 1)
{
uint8_t v___x_132_; 
v___x_132_ = 0;
return v___x_132_;
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 1;
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_isIrrelevantArg___boxed(lean_object* v_arg_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Lean_Compiler_LCNF_ExtractClosed_isIrrelevantArg(v_arg_134_);
lean_dec(v_arg_134_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0(uint8_t v_____do__lift_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_){
_start:
{
if (v_____do__lift_137_ == 0)
{
uint8_t v___x_145_; uint8_t v_tag_146_; lean_object* v___x_147_; 
v___x_145_ = 1;
v_tag_146_ = 0;
v___x_147_ = lean_box(v___x_145_);
struct lean_results_1 _res = {v___x_147_, v_tag_146_};
return _res;
}
else
{
uint8_t v___x_148_; uint8_t v_tag_149_; lean_object* v___x_150_; 
v___x_148_ = 0;
v_tag_149_ = 0;
v___x_150_ = lean_box(v___x_148_);
struct lean_results_1 _res = {v___x_150_, v_tag_149_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0___boxed(lean_object* v_____do__lift_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
uint8_t v_____do__lift_11831__boxed_159_; lean_object* v_res_160_; 
v_____do__lift_11831__boxed_159_ = lean_unbox(v_____do__lift_151_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0(v_____do__lift_11831__boxed_159_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___redArg(lean_object* v_a_161_, lean_object* v_x_162_){
_start:
{
if (!lean_is_scalar(v_x_162_))
{
lean_object* v_key_164_; lean_object* v_value_165_; lean_object* v_tail_166_; uint8_t v___x_167_; 
v_key_164_ = lean_ctor_get(v_x_162_, 0);
v_value_165_ = lean_ctor_get(v_x_162_, 1);
v_tail_166_ = lean_ctor_get(v_x_162_, 2);
v___x_167_ = l_Lean_instBEqFVarId_beq(v_key_164_, v_a_161_);
if (v___x_167_ == 0)
{
v_x_162_ = v_tail_166_;
goto _start;
}
else
{
lean_object* v___x_169_; 
lean_inc(v_value_165_);
v___x_169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_169_, 0, v_value_165_);
return v___x_169_;
}
}
else
{
lean_object* v___x_163_; 
v___x_163_ = lean_box(0);
return v___x_163_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___redArg___boxed(lean_object* v_a_170_, lean_object* v_x_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___redArg(v_a_170_, v_x_171_);
lean_dec(v_x_171_);
lean_dec(v_a_170_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___redArg(lean_object* v_m_173_, lean_object* v_a_174_){
_start:
{
lean_object* v_buckets_175_; lean_object* v___x_176_; uint64_t v___x_177_; uint64_t v___x_178_; uint64_t v___x_179_; uint64_t v_fold_180_; uint64_t v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; size_t v___x_184_; size_t v___x_185_; size_t v___x_186_; size_t v___x_187_; size_t v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v_buckets_175_ = lean_ctor_get(v_m_173_, 1);
v___x_176_ = lean_array_get_size(v_buckets_175_);
v___x_177_ = l_Lean_instHashableFVarId_hash(v_a_174_);
v___x_178_ = 32ULL;
v___x_179_ = lean_uint64_shift_right(v___x_177_, v___x_178_);
v_fold_180_ = lean_uint64_xor(v___x_177_, v___x_179_);
v___x_181_ = 16ULL;
v___x_182_ = lean_uint64_shift_right(v_fold_180_, v___x_181_);
v___x_183_ = lean_uint64_xor(v_fold_180_, v___x_182_);
v___x_184_ = lean_uint64_to_usize(v___x_183_);
v___x_185_ = lean_usize_of_nat(v___x_176_);
v___x_186_ = ((size_t)1ULL);
v___x_187_ = lean_usize_sub(v___x_185_, v___x_186_);
v___x_188_ = lean_usize_land(v___x_184_, v___x_187_);
v___x_189_ = lean_array_uget_borrowed(v_buckets_175_, v___x_188_);
v___x_190_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___redArg(v_a_174_, v___x_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___redArg___boxed(lean_object* v_m_191_, lean_object* v_a_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___redArg(v_m_191_, v_a_192_);
lean_dec(v_a_192_);
lean_dec_ref(v_m_191_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11_spec__12___redArg(lean_object* v_x_194_, lean_object* v_x_195_){
_start:
{
if (!lean_is_scalar(v_x_195_))
{
lean_object* v_key_196_; lean_object* v_value_197_; lean_object* v_tail_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_221_; 
v_key_196_ = lean_ctor_get(v_x_195_, 0);
v_value_197_ = lean_ctor_get(v_x_195_, 1);
v_tail_198_ = lean_ctor_get(v_x_195_, 2);
v_isSharedCheck_221_ = !lean_is_exclusive(v_x_195_);
if (v_isSharedCheck_221_ == 0)
{
v___x_200_ = v_x_195_;
v_isShared_201_ = v_isSharedCheck_221_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_tail_198_);
lean_inc(v_value_197_);
lean_inc(v_key_196_);
lean_dec(v_x_195_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_221_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_202_; uint64_t v___x_203_; uint64_t v___x_204_; uint64_t v___x_205_; uint64_t v_fold_206_; uint64_t v___x_207_; uint64_t v___x_208_; uint64_t v___x_209_; size_t v___x_210_; size_t v___x_211_; size_t v___x_212_; size_t v___x_213_; size_t v___x_214_; lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_202_ = lean_array_get_size(v_x_194_);
v___x_203_ = l_Lean_instHashableFVarId_hash(v_key_196_);
v___x_204_ = 32ULL;
v___x_205_ = lean_uint64_shift_right(v___x_203_, v___x_204_);
v_fold_206_ = lean_uint64_xor(v___x_203_, v___x_205_);
v___x_207_ = 16ULL;
v___x_208_ = lean_uint64_shift_right(v_fold_206_, v___x_207_);
v___x_209_ = lean_uint64_xor(v_fold_206_, v___x_208_);
v___x_210_ = lean_uint64_to_usize(v___x_209_);
v___x_211_ = lean_usize_of_nat(v___x_202_);
v___x_212_ = ((size_t)1ULL);
v___x_213_ = lean_usize_sub(v___x_211_, v___x_212_);
v___x_214_ = lean_usize_land(v___x_210_, v___x_213_);
v___x_215_ = lean_array_uget_borrowed(v_x_194_, v___x_214_);
lean_inc(v___x_215_);
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 2, v___x_215_);
v___x_217_ = v___x_200_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_key_196_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_value_197_);
lean_ctor_set(v_reuseFailAlloc_220_, 2, v___x_215_);
v___x_217_ = v_reuseFailAlloc_220_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; 
v___x_218_ = lean_array_uset(v_x_194_, v___x_214_, v___x_217_);
v_x_194_ = v___x_218_;
v_x_195_ = v_tail_198_;
goto _start;
}
}
}
else
{
return v_x_194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11___redArg(lean_object* v_i_222_, lean_object* v_source_223_, lean_object* v_target_224_){
_start:
{
lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_225_ = lean_array_get_size(v_source_223_);
v___x_226_ = lean_nat_dec_lt(v_i_222_, v___x_225_);
if (v___x_226_ == 0)
{
lean_dec_ref(v_source_223_);
lean_dec(v_i_222_);
return v_target_224_;
}
else
{
lean_object* v_xs_227_; lean_object* v_es_228_; lean_object* v___x_229_; lean_object* v_source_230_; lean_object* v_target_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v_xs_227_ = lean_ensure_exclusive_array(v_source_223_);
v_es_228_ = lean_array_fget_borrowed(v_xs_227_, v_i_222_);
v___x_229_ = lean_box(0);
v_source_230_ = lean_array_fset_exclusive_no_dec(v_xs_227_, v_i_222_, v___x_229_);
v_target_231_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11_spec__12___redArg(v_target_224_, v_es_228_);
v___x_232_ = lean_unsigned_to_nat(1u);
v___x_233_ = lean_nat_add(v_i_222_, v___x_232_);
lean_dec(v_i_222_);
v_i_222_ = v___x_233_;
v_source_223_ = v_source_230_;
v_target_224_ = v_target_231_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10___redArg(lean_object* v_data_235_){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v_nbuckets_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_236_ = lean_array_get_size(v_data_235_);
v___x_237_ = lean_unsigned_to_nat(2u);
v_nbuckets_238_ = lean_nat_mul(v___x_236_, v___x_237_);
v___x_239_ = lean_unsigned_to_nat(0u);
v___x_240_ = lean_box(0);
v___x_241_ = lean_mk_array(v_nbuckets_238_, v___x_240_);
v___x_242_ = lean_array_propagate_mark(v_data_235_, v___x_241_);
v___x_243_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11___redArg(v___x_239_, v_data_235_, v___x_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__11___redArg(lean_object* v_a_244_, lean_object* v_b_245_, lean_object* v_x_246_){
_start:
{
if (!lean_is_scalar(v_x_246_))
{
lean_object* v_key_247_; lean_object* v_value_248_; lean_object* v_tail_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_261_; 
v_key_247_ = lean_ctor_get(v_x_246_, 0);
v_value_248_ = lean_ctor_get(v_x_246_, 1);
v_tail_249_ = lean_ctor_get(v_x_246_, 2);
v_isSharedCheck_261_ = !lean_is_exclusive(v_x_246_);
if (v_isSharedCheck_261_ == 0)
{
v___x_251_ = v_x_246_;
v_isShared_252_ = v_isSharedCheck_261_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_tail_249_);
lean_inc(v_value_248_);
lean_inc(v_key_247_);
lean_dec(v_x_246_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_261_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
uint8_t v___x_253_; 
v___x_253_ = l_Lean_instBEqFVarId_beq(v_key_247_, v_a_244_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; lean_object* v___x_256_; 
v___x_254_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__11___redArg(v_a_244_, v_b_245_, v_tail_249_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 2, v___x_254_);
v___x_256_ = v___x_251_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_key_247_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_value_248_);
lean_ctor_set(v_reuseFailAlloc_257_, 2, v___x_254_);
v___x_256_ = v_reuseFailAlloc_257_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
return v___x_256_;
}
}
else
{
lean_object* v___x_259_; 
lean_dec(v_value_248_);
lean_dec(v_key_247_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 1, v_b_245_);
lean_ctor_set(v___x_251_, 0, v_a_244_);
v___x_259_ = v___x_251_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_a_244_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_b_245_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_tail_249_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
}
else
{
lean_dec(v_b_245_);
lean_dec(v_a_244_);
return v_x_246_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___redArg(lean_object* v_a_262_, lean_object* v_x_263_){
_start:
{
if (!lean_is_scalar(v_x_263_))
{
lean_object* v_key_265_; lean_object* v_tail_266_; uint8_t v___x_267_; 
v_key_265_ = lean_ctor_get(v_x_263_, 0);
v_tail_266_ = lean_ctor_get(v_x_263_, 2);
v___x_267_ = l_Lean_instBEqFVarId_beq(v_key_265_, v_a_262_);
if (v___x_267_ == 0)
{
v_x_263_ = v_tail_266_;
goto _start;
}
else
{
return v___x_267_;
}
}
else
{
uint8_t v___x_264_; 
v___x_264_ = 0;
return v___x_264_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___redArg___boxed(lean_object* v_a_269_, lean_object* v_x_270_){
_start:
{
uint8_t v_res_271_; lean_object* v_r_272_; 
v_res_271_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___redArg(v_a_269_, v_x_270_);
lean_dec(v_x_270_);
lean_dec(v_a_269_);
v_r_272_ = lean_box(v_res_271_);
return v_r_272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7___redArg(lean_object* v_m_273_, lean_object* v_a_274_, lean_object* v_b_275_){
_start:
{
lean_object* v_size_276_; lean_object* v_buckets_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_320_; 
v_size_276_ = lean_ctor_get(v_m_273_, 0);
v_buckets_277_ = lean_ctor_get(v_m_273_, 1);
v_isSharedCheck_320_ = !lean_is_exclusive(v_m_273_);
if (v_isSharedCheck_320_ == 0)
{
v___x_279_ = v_m_273_;
v_isShared_280_ = v_isSharedCheck_320_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_buckets_277_);
lean_inc(v_size_276_);
lean_dec(v_m_273_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_320_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; uint64_t v___x_282_; uint64_t v___x_283_; uint64_t v___x_284_; uint64_t v_fold_285_; uint64_t v___x_286_; uint64_t v___x_287_; uint64_t v___x_288_; size_t v___x_289_; size_t v___x_290_; size_t v___x_291_; size_t v___x_292_; size_t v___x_293_; lean_object* v_bkt_294_; uint8_t v___x_295_; 
v___x_281_ = lean_array_get_size(v_buckets_277_);
v___x_282_ = l_Lean_instHashableFVarId_hash(v_a_274_);
v___x_283_ = 32ULL;
v___x_284_ = lean_uint64_shift_right(v___x_282_, v___x_283_);
v_fold_285_ = lean_uint64_xor(v___x_282_, v___x_284_);
v___x_286_ = 16ULL;
v___x_287_ = lean_uint64_shift_right(v_fold_285_, v___x_286_);
v___x_288_ = lean_uint64_xor(v_fold_285_, v___x_287_);
v___x_289_ = lean_uint64_to_usize(v___x_288_);
v___x_290_ = lean_usize_of_nat(v___x_281_);
v___x_291_ = ((size_t)1ULL);
v___x_292_ = lean_usize_sub(v___x_290_, v___x_291_);
v___x_293_ = lean_usize_land(v___x_289_, v___x_292_);
v_bkt_294_ = lean_array_uget_borrowed(v_buckets_277_, v___x_293_);
v___x_295_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___redArg(v_a_274_, v_bkt_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v_size_x27_297_; lean_object* v___x_298_; lean_object* v_buckets_x27_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_296_ = lean_unsigned_to_nat(1u);
v_size_x27_297_ = lean_nat_add(v_size_276_, v___x_296_);
lean_dec(v_size_276_);
lean_inc(v_bkt_294_);
v___x_298_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_298_, 0, v_a_274_);
lean_ctor_set(v___x_298_, 1, v_b_275_);
lean_ctor_set(v___x_298_, 2, v_bkt_294_);
v_buckets_x27_299_ = lean_array_uset(v_buckets_277_, v___x_293_, v___x_298_);
v___x_300_ = lean_unsigned_to_nat(4u);
v___x_301_ = lean_nat_mul(v_size_x27_297_, v___x_300_);
v___x_302_ = lean_unsigned_to_nat(3u);
v___x_303_ = lean_nat_div(v___x_301_, v___x_302_);
lean_dec(v___x_301_);
v___x_304_ = lean_array_get_size(v_buckets_x27_299_);
v___x_305_ = lean_nat_dec_le(v___x_303_, v___x_304_);
lean_dec(v___x_303_);
if (v___x_305_ == 0)
{
lean_object* v_val_306_; lean_object* v___x_308_; 
v_val_306_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10___redArg(v_buckets_x27_299_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v_val_306_);
lean_ctor_set(v___x_279_, 0, v_size_x27_297_);
v___x_308_ = v___x_279_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_size_x27_297_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_val_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
else
{
lean_object* v___x_311_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v_buckets_x27_299_);
lean_ctor_set(v___x_279_, 0, v_size_x27_297_);
v___x_311_ = v___x_279_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v_size_x27_297_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_buckets_x27_299_);
v___x_311_ = v_reuseFailAlloc_312_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
return v___x_311_;
}
}
}
else
{
lean_object* v___x_313_; lean_object* v_buckets_x27_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
lean_inc(v_bkt_294_);
v___x_313_ = lean_box(0);
v_buckets_x27_314_ = lean_array_uset(v_buckets_277_, v___x_293_, v___x_313_);
v___x_315_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__11___redArg(v_a_274_, v_b_275_, v_bkt_294_);
v___x_316_ = lean_array_uset(v_buckets_x27_314_, v___x_293_, v___x_315_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v___x_316_);
v___x_318_ = v___x_279_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_size_276_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v___x_316_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__3(lean_object* v_declName_321_, lean_object* v_as_322_, size_t v_i_323_, size_t v_stop_324_){
_start:
{
uint8_t v___x_325_; 
v___x_325_ = lean_usize_dec_eq(v_i_323_, v_stop_324_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v_toSignature_327_; lean_object* v_name_328_; uint8_t v___x_329_; 
v___x_326_ = lean_array_uget_borrowed(v_as_322_, v_i_323_);
v_toSignature_327_ = lean_ctor_get(v___x_326_, 0);
v_name_328_ = lean_ctor_get(v_toSignature_327_, 0);
v___x_329_ = lean_name_eq(v_name_328_, v_declName_321_);
if (v___x_329_ == 0)
{
size_t v___x_330_; size_t v___x_331_; 
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_add(v_i_323_, v___x_330_);
v_i_323_ = v___x_331_;
goto _start;
}
else
{
return v___x_329_;
}
}
else
{
uint8_t v___x_333_; 
v___x_333_ = 0;
return v___x_333_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__3___boxed(lean_object* v_declName_334_, lean_object* v_as_335_, lean_object* v_i_336_, lean_object* v_stop_337_){
_start:
{
size_t v_i_boxed_338_; size_t v_stop_boxed_339_; uint8_t v_res_340_; lean_object* v_r_341_; 
v_i_boxed_338_ = lean_unbox_usize(v_i_336_);
lean_dec(v_i_336_);
v_stop_boxed_339_ = lean_unbox_usize(v_stop_337_);
lean_dec(v_stop_337_);
v_res_340_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__3(v_declName_334_, v_as_335_, v_i_boxed_338_, v_stop_boxed_339_);
lean_dec_ref(v_as_335_);
lean_dec(v_declName_334_);
v_r_341_ = lean_box(v_res_340_);
return v_r_341_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__2(uint8_t v_isRoot_342_, uint8_t v___x_343_, lean_object* v_as_344_, size_t v_i_345_, size_t v_stop_346_){
_start:
{
uint8_t v___x_347_; 
v___x_347_ = lean_usize_dec_eq(v_i_345_, v_stop_346_);
if (v___x_347_ == 0)
{
uint8_t v___x_348_; uint8_t v___y_350_; lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_348_ = 1;
v___x_354_ = lean_array_uget_borrowed(v_as_344_, v_i_345_);
v___x_355_ = l_Lean_Compiler_LCNF_ExtractClosed_isIrrelevantArg(v___x_354_);
if (v___x_355_ == 0)
{
v___y_350_ = v_isRoot_342_;
goto v___jp_349_;
}
else
{
v___y_350_ = v___x_343_;
goto v___jp_349_;
}
v___jp_349_:
{
if (v___y_350_ == 0)
{
size_t v___x_351_; size_t v___x_352_; 
v___x_351_ = ((size_t)1ULL);
v___x_352_ = lean_usize_add(v_i_345_, v___x_351_);
v_i_345_ = v___x_352_;
goto _start;
}
else
{
return v___x_348_;
}
}
}
else
{
uint8_t v___x_356_; 
v___x_356_ = 0;
return v___x_356_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__2___boxed(lean_object* v_isRoot_357_, lean_object* v___x_358_, lean_object* v_as_359_, lean_object* v_i_360_, lean_object* v_stop_361_){
_start:
{
uint8_t v_isRoot_boxed_362_; uint8_t v___x_12140__boxed_363_; size_t v_i_boxed_364_; size_t v_stop_boxed_365_; uint8_t v_res_366_; lean_object* v_r_367_; 
v_isRoot_boxed_362_ = lean_unbox(v_isRoot_357_);
v___x_12140__boxed_363_ = lean_unbox(v___x_358_);
v_i_boxed_364_ = lean_unbox_usize(v_i_360_);
lean_dec(v_i_360_);
v_stop_boxed_365_ = lean_unbox_usize(v_stop_361_);
lean_dec(v_stop_361_);
v_res_366_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__2(v_isRoot_boxed_362_, v___x_12140__boxed_363_, v_as_359_, v_i_boxed_364_, v_stop_boxed_365_);
lean_dec_ref(v_as_359_);
v_r_367_ = lean_box(v_res_366_);
return v_r_367_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___closed__0(void){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lean_uint64_to_nat(9223372036854775808ULL);
return v___x_368_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__1(uint8_t v___x_369_, lean_object* v_as_370_, size_t v_i_371_, size_t v_stop_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
uint8_t v___x_380_; 
v___x_380_ = lean_usize_dec_eq(v_i_371_, v_stop_372_);
if (v___x_380_ == 0)
{
uint8_t v___x_381_; lean_object* v___x_382_; lean_object* v___y_383_; uint8_t v___y_384_; 
v___x_381_ = 1;
v___x_382_ = lean_array_uget_borrowed(v_as_370_, v_i_371_);
lean_inc(v___x_382_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg(v___x_382_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
v___y_383_ = _res.v0;
v___y_384_ = _res.v1;
}
if (v___y_384_ == 0)
{
uint8_t v___x_385_; 
v___x_385_ = lean_unbox(v___y_383_);
lean_dec(v___y_383_);
if (v___x_385_ == 0)
{
uint8_t v_tag_386_; lean_object* v___x_387_; 
v_tag_386_ = 0;
v___x_387_ = lean_box(v___x_381_);
struct lean_results_1 _res = {v___x_387_, v_tag_386_};
return _res;
}
else
{
if (v___x_369_ == 0)
{
size_t v___x_388_; size_t v___x_389_; 
v___x_388_ = ((size_t)1ULL);
v___x_389_ = lean_usize_add(v_i_371_, v___x_388_);
v_i_371_ = v___x_389_;
goto _start;
}
else
{
uint8_t v_tag_392_; lean_object* v___x_393_; 
v_tag_392_ = 0;
v___x_393_ = lean_box(v___x_381_);
struct lean_results_1 _res = {v___x_393_, v_tag_392_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_383_, v___y_384_};
return _res;
}
}
else
{
uint8_t v___x_394_; uint8_t v_tag_395_; lean_object* v___x_396_; 
v___x_394_ = 0;
v_tag_395_ = 0;
v___x_396_ = lean_box(v___x_394_);
struct lean_results_1 _res = {v___x_396_, v_tag_395_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__4(lean_object* v_as_397_, size_t v_i_398_, size_t v_stop_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
uint8_t v___x_407_; 
v___x_407_ = lean_usize_dec_eq(v_i_398_, v_stop_399_);
if (v___x_407_ == 0)
{
uint8_t v___x_408_; lean_object* v___x_409_; lean_object* v___y_410_; uint8_t v___y_411_; 
v___x_408_ = 1;
v___x_409_ = lean_array_uget_borrowed(v_as_397_, v_i_398_);
lean_inc(v___x_409_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg(v___x_409_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v___y_410_ = _res.v0;
v___y_411_ = _res.v1;
}
if (v___y_411_ == 0)
{
uint8_t v___x_412_; 
v___x_412_ = lean_unbox(v___y_410_);
lean_dec(v___y_410_);
if (v___x_412_ == 0)
{
uint8_t v_tag_413_; lean_object* v___x_414_; 
v_tag_413_ = 0;
v___x_414_ = lean_box(v___x_408_);
struct lean_results_1 _res = {v___x_414_, v_tag_413_};
return _res;
}
else
{
size_t v___x_415_; size_t v___x_416_; 
v___x_415_ = ((size_t)1ULL);
v___x_416_ = lean_usize_add(v_i_398_, v___x_415_);
v_i_398_ = v___x_416_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_410_, v___y_411_};
return _res;
}
}
else
{
uint8_t v___x_419_; uint8_t v_tag_420_; lean_object* v___x_421_; 
v___x_419_ = 0;
v_tag_420_ = 0;
v___x_421_ = lean_box(v___x_419_);
struct lean_results_1 _res = {v___x_421_, v_tag_420_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue(uint8_t v_isRoot_422_, lean_object* v_v_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_){
_start:
{
switch(lean_obj_tag(v_v_423_))
{
case 0:
{
lean_object* v_value_435_; 
v_value_435_ = lean_ctor_get(v_v_423_, 0);
lean_inc_ref(v_value_435_);
lean_dec_ref_known(v_v_423_, 1);
switch(lean_ptr_tag(v_value_435_))
{
case 1:
{
uint8_t v___x_436_; uint8_t v_tag_437_; lean_object* v___x_438_; 
lean_dec_ref_known(v_value_435_, 1);
v___x_436_ = 1;
v_tag_437_ = 0;
v___x_438_ = lean_box(v___x_436_);
struct lean_results_1 _res = {v___x_438_, v_tag_437_};
return _res;
}
case 7:
{
uint8_t v___x_439_; uint8_t v_tag_440_; lean_object* v___x_441_; 
lean_dec_ref_known(v_value_435_, 1);
v___x_439_ = 1;
v_tag_440_ = 0;
v___x_441_ = lean_box(v___x_439_);
struct lean_results_1 _res = {v___x_441_, v_tag_440_};
return _res;
}
case 0:
{
if (v_isRoot_422_ == 0)
{
uint8_t v___x_442_; uint8_t v_tag_443_; lean_object* v___x_444_; 
lean_dec_ref_known(v_value_435_, 1);
v___x_442_ = 1;
v_tag_443_ = 0;
v___x_444_ = lean_box(v___x_442_);
struct lean_results_1 _res = {v___x_444_, v_tag_443_};
return _res;
}
else
{
lean_object* v_val_445_; lean_object* v___x_446_; uint8_t v___x_447_; uint8_t v_tag_448_; lean_object* v___x_449_; 
v_val_445_ = lean_ctor_get(v_value_435_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v_value_435_, 1);
v___x_446_ = lean_obj_once(&l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___closed__0, &l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___closed__0_once, _init_l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___closed__0);
v___x_447_ = lean_nat_dec_le(v___x_446_, v_val_445_);
lean_dec(v_val_445_);
v_tag_448_ = 0;
v___x_449_ = lean_box(v___x_447_);
struct lean_results_1 _res = {v___x_449_, v_tag_448_};
return _res;
}
}
default: 
{
lean_dec_ref(v_value_435_);
if (v_isRoot_422_ == 0)
{
uint8_t v___x_450_; uint8_t v_tag_451_; lean_object* v___x_452_; 
v___x_450_ = 1;
v_tag_451_ = 0;
v___x_452_ = lean_box(v___x_450_);
struct lean_results_1 _res = {v___x_452_, v_tag_451_};
return _res;
}
else
{
uint8_t v___x_453_; uint8_t v_tag_454_; lean_object* v___x_455_; 
v___x_453_ = 0;
v_tag_454_ = 0;
v___x_455_ = lean_box(v___x_453_);
struct lean_results_1 _res = {v___x_455_, v_tag_454_};
return _res;
}
}
}
}
case 1:
{
if (v_isRoot_422_ == 0)
{
uint8_t v___x_456_; uint8_t v_tag_457_; lean_object* v___x_458_; 
v___x_456_ = 1;
v_tag_457_ = 0;
v___x_458_ = lean_box(v___x_456_);
struct lean_results_1 _res = {v___x_458_, v_tag_457_};
return _res;
}
else
{
uint8_t v___x_459_; uint8_t v_tag_460_; lean_object* v___x_461_; 
v___x_459_ = 0;
v_tag_460_ = 0;
v___x_461_ = lean_box(v___x_459_);
struct lean_results_1 _res = {v___x_461_, v_tag_460_};
return _res;
}
}
case 2:
{
lean_object* v_struct_462_; 
v_struct_462_ = lean_ctor_get(v_v_423_, 2);
lean_inc(v_struct_462_);
lean_dec_ref_known(v_v_423_, 3);
return l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar(v_struct_462_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
}
case 3:
{
lean_object* v_declName_465_; lean_object* v_args_466_; lean_object* v_sccDecls_467_; lean_object* v___x_468_; uint8_t v___y_470_; lean_object* v___y_471_; lean_object* v___y_472_; lean_object* v___y_473_; lean_object* v___y_474_; lean_object* v___y_475_; lean_object* v___y_476_; uint8_t v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_493_; uint8_t v___y_503_; lean_object* v___x_530_; uint8_t v___x_531_; 
v_declName_465_ = lean_ctor_get(v_v_423_, 0);
lean_inc(v_declName_465_);
v_args_466_ = lean_ctor_get(v_v_423_, 2);
lean_inc_ref(v_args_466_);
lean_dec_ref_known(v_v_423_, 3);
v_sccDecls_467_ = lean_ctor_get(v_a_424_, 1);
v___x_468_ = lean_unsigned_to_nat(0u);
v___x_530_ = lean_array_get_size(v_sccDecls_467_);
v___x_531_ = lean_nat_dec_lt(v___x_468_, v___x_530_);
if (v___x_531_ == 0)
{
v___y_503_ = v___x_531_;
goto v___jp_502_;
}
else
{
if (v___x_531_ == 0)
{
v___y_503_ = v___x_531_;
goto v___jp_502_;
}
else
{
size_t v___x_532_; size_t v___x_533_; uint8_t v___x_534_; 
v___x_532_ = ((size_t)0ULL);
v___x_533_ = lean_usize_of_nat(v___x_530_);
v___x_534_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__3(v_declName_465_, v_sccDecls_467_, v___x_532_, v___x_533_);
if (v___x_534_ == 0)
{
v___y_503_ = v___x_534_;
goto v___jp_502_;
}
else
{
uint8_t v___x_535_; uint8_t v_tag_536_; lean_object* v___x_537_; 
lean_dec_ref(v_args_466_);
lean_dec(v_declName_465_);
v___x_535_ = 0;
v_tag_536_ = 0;
v___x_537_ = lean_box(v___x_535_);
struct lean_results_1 _res = {v___x_537_, v_tag_536_};
return _res;
}
}
}
v___jp_469_:
{
lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_477_ = lean_array_get_size(v_args_466_);
v___x_478_ = lean_nat_dec_lt(v___x_468_, v___x_477_);
if (v___x_478_ == 0)
{
lean_dec_ref(v_args_466_);
goto v___jp_431_;
}
else
{
if (v___x_478_ == 0)
{
lean_dec_ref(v_args_466_);
goto v___jp_431_;
}
else
{
size_t v___x_479_; size_t v___x_480_; lean_object* v___y_481_; uint8_t v___y_482_; 
v___x_479_ = ((size_t)0ULL);
v___x_480_ = lean_usize_of_nat(v___x_477_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__1(v___y_470_, v_args_466_, v___x_479_, v___x_480_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_);
v___y_481_ = _res.v0;
v___y_482_ = _res.v1;
}
lean_dec_ref(v_args_466_);
if (v___y_482_ == 0)
{
uint8_t v___x_483_; 
v___x_483_ = lean_unbox(v___y_481_);
lean_dec(v___y_481_);
if (v___x_483_ == 0)
{
goto v___jp_431_;
}
else
{
uint8_t v_tag_484_; lean_object* v___x_485_; 
v_tag_484_ = 0;
v___x_485_ = lean_box(v___y_470_);
struct lean_results_1 _res = {v___x_485_, v_tag_484_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_481_, v___y_482_};
return _res;
}
}
}
}
v___jp_486_:
{
lean_object* v___y_494_; uint8_t v___y_495_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getMonoDecl_x3f___redArg(v_declName_465_, v___y_493_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
if (lean_obj_tag(v___y_494_) == 1)
{
lean_object* v_val_496_; lean_object* v___x_497_; uint8_t v___x_498_; 
v_val_496_ = lean_ctor_get(v___y_494_, 0);
lean_inc(v_val_496_);
lean_dec_ref_known(v___y_494_, 1);
v___x_497_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_496_);
lean_dec(v_val_496_);
v___x_498_ = lean_nat_dec_eq(v___x_497_, v___x_468_);
lean_dec(v___x_497_);
if (v___x_498_ == 0)
{
v___y_470_ = v___y_487_;
v___y_471_ = v___y_488_;
v___y_472_ = v___y_489_;
v___y_473_ = v___y_490_;
v___y_474_ = v___y_491_;
v___y_475_ = v___y_492_;
v___y_476_ = v___y_493_;
goto v___jp_469_;
}
else
{
uint8_t v_tag_499_; lean_object* v___x_500_; 
lean_dec_ref(v_args_466_);
v_tag_499_ = 0;
v___x_500_ = lean_box(v___y_487_);
struct lean_results_1 _res = {v___x_500_, v_tag_499_};
return _res;
}
}
else
{
lean_dec(v___y_494_);
v___y_470_ = v___y_487_;
v___y_471_ = v___y_488_;
v___y_472_ = v___y_489_;
v___y_473_ = v___y_490_;
v___y_474_ = v___y_491_;
v___y_475_ = v___y_492_;
v___y_476_ = v___y_493_;
goto v___jp_469_;
}
}
else
{
uint8_t v_tag_501_; 
lean_dec_ref(v_args_466_);
v_tag_501_ = 1;
struct lean_results_1 _res = {v___y_494_, v_tag_501_};
return _res;
}
}
v___jp_502_:
{
lean_object* v___x_504_; lean_object* v_env_505_; uint8_t v___x_506_; 
v___x_504_ = lean_st_ref_get(v_a_429_);
v_env_505_ = lean_ctor_get(v___x_504_, 0);
lean_inc_ref(v_env_505_);
lean_dec(v___x_504_);
lean_inc(v_declName_465_);
v___x_506_ = l_Lean_hasNeverExtractAttribute(v_env_505_, v_declName_465_);
lean_dec_ref(v_env_505_);
if (v___x_506_ == 0)
{
if (v_isRoot_422_ == 0)
{
lean_dec(v_declName_465_);
v___y_470_ = v___x_506_;
v___y_471_ = v_a_424_;
v___y_472_ = v_a_425_;
v___y_473_ = v_a_426_;
v___y_474_ = v_a_427_;
v___y_475_ = v_a_428_;
v___y_476_ = v_a_429_;
goto v___jp_469_;
}
else
{
lean_object* v___x_507_; lean_object* v_env_508_; lean_object* v___x_509_; 
v___x_507_ = lean_st_ref_get(v_a_429_);
v_env_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc_ref(v_env_508_);
lean_dec(v___x_507_);
v___x_509_ = l_Lean_Environment_find_x3f(v_env_508_, v_declName_465_, v___x_506_);
lean_dec_ref(v_env_508_);
if (lean_obj_tag(v___x_509_) == 1)
{
lean_object* v_val_510_; 
v_val_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_val_510_);
lean_dec_ref_known(v___x_509_, 1);
switch(lean_obj_tag(v_val_510_))
{
case 1:
{
lean_object* v_val_511_; lean_object* v_toConstantVal_512_; lean_object* v_type_513_; uint8_t v___x_514_; 
v_val_511_ = lean_ctor_get(v_val_510_, 0);
lean_inc_ref(v_val_511_);
lean_dec_ref_known(v_val_510_, 1);
v_toConstantVal_512_ = lean_ctor_get(v_val_511_, 0);
lean_inc_ref(v_toConstantVal_512_);
lean_dec_ref(v_val_511_);
v_type_513_ = lean_ctor_get(v_toConstantVal_512_, 2);
lean_inc_ref(v_type_513_);
lean_dec_ref(v_toConstantVal_512_);
v___x_514_ = l_Lean_Expr_isForall(v_type_513_);
lean_dec_ref(v_type_513_);
if (v___x_514_ == 0)
{
uint8_t v_tag_515_; lean_object* v___x_516_; 
lean_dec_ref(v_args_466_);
lean_dec(v_declName_465_);
v_tag_515_ = 0;
v___x_516_ = lean_box(v___x_506_);
struct lean_results_1 _res = {v___x_516_, v_tag_515_};
return _res;
}
else
{
v___y_487_ = v___x_506_;
v___y_488_ = v_a_424_;
v___y_489_ = v_a_425_;
v___y_490_ = v_a_426_;
v___y_491_ = v_a_427_;
v___y_492_ = v_a_428_;
v___y_493_ = v_a_429_;
goto v___jp_486_;
}
}
case 6:
{
lean_object* v___x_517_; uint8_t v___x_518_; 
lean_dec_ref_known(v_val_510_, 1);
v___x_517_ = lean_array_get_size(v_args_466_);
v___x_518_ = lean_nat_dec_lt(v___x_468_, v___x_517_);
if (v___x_518_ == 0)
{
uint8_t v_tag_519_; lean_object* v___x_520_; 
lean_dec_ref(v_args_466_);
lean_dec(v_declName_465_);
v_tag_519_ = 0;
v___x_520_ = lean_box(v___x_506_);
struct lean_results_1 _res = {v___x_520_, v_tag_519_};
return _res;
}
else
{
if (v___x_518_ == 0)
{
uint8_t v_tag_521_; lean_object* v___x_522_; 
lean_dec_ref(v_args_466_);
lean_dec(v_declName_465_);
v_tag_521_ = 0;
v___x_522_ = lean_box(v___x_506_);
struct lean_results_1 _res = {v___x_522_, v_tag_521_};
return _res;
}
else
{
size_t v___x_523_; size_t v___x_524_; uint8_t v___x_525_; 
v___x_523_ = ((size_t)0ULL);
v___x_524_ = lean_usize_of_nat(v___x_517_);
v___x_525_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__2(v_isRoot_422_, v___x_506_, v_args_466_, v___x_523_, v___x_524_);
if (v___x_525_ == 0)
{
uint8_t v_tag_526_; lean_object* v___x_527_; 
lean_dec_ref(v_args_466_);
lean_dec(v_declName_465_);
v_tag_526_ = 0;
v___x_527_ = lean_box(v___x_506_);
struct lean_results_1 _res = {v___x_527_, v_tag_526_};
return _res;
}
else
{
v___y_487_ = v___x_506_;
v___y_488_ = v_a_424_;
v___y_489_ = v_a_425_;
v___y_490_ = v_a_426_;
v___y_491_ = v_a_427_;
v___y_492_ = v_a_428_;
v___y_493_ = v_a_429_;
goto v___jp_486_;
}
}
}
}
default: 
{
lean_dec(v_val_510_);
v___y_487_ = v___x_506_;
v___y_488_ = v_a_424_;
v___y_489_ = v_a_425_;
v___y_490_ = v_a_426_;
v___y_491_ = v_a_427_;
v___y_492_ = v_a_428_;
v___y_493_ = v_a_429_;
goto v___jp_486_;
}
}
}
else
{
lean_dec(v___x_509_);
v___y_487_ = v___x_506_;
v___y_488_ = v_a_424_;
v___y_489_ = v_a_425_;
v___y_490_ = v_a_426_;
v___y_491_ = v_a_427_;
v___y_492_ = v_a_428_;
v___y_493_ = v_a_429_;
goto v___jp_486_;
}
}
}
else
{
uint8_t v_tag_528_; lean_object* v___x_529_; 
lean_dec_ref(v_args_466_);
lean_dec(v_declName_465_);
v_tag_528_ = 0;
v___x_529_ = lean_box(v___y_503_);
struct lean_results_1 _res = {v___x_529_, v_tag_528_};
return _res;
}
}
}
case 4:
{
lean_object* v_fvarId_538_; lean_object* v_args_539_; lean_object* v___y_540_; uint8_t v___y_541_; 
v_fvarId_538_ = lean_ctor_get(v_v_423_, 0);
lean_inc(v_fvarId_538_);
v_args_539_ = lean_ctor_get(v_v_423_, 1);
lean_inc_ref(v_args_539_);
lean_dec_ref_known(v_v_423_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar(v_fvarId_538_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
v___y_540_ = _res.v0;
v___y_541_ = _res.v1;
}
if (v___y_541_ == 0)
{
lean_object* v___y_543_; lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v___x_546_ = lean_unsigned_to_nat(0u);
v___x_547_ = lean_array_get_size(v_args_539_);
v___x_548_ = lean_nat_dec_lt(v___x_546_, v___x_547_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; 
lean_dec_ref(v_args_539_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0(v___x_548_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
v___x_549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_549_, 0, _res.v0);
}
v___y_543_ = v___x_549_;
goto v___jp_542_;
}
else
{
if (v___x_548_ == 0)
{
lean_object* v___x_550_; 
lean_dec_ref(v_args_539_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0(v___x_548_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
v___x_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_550_, 0, _res.v0);
}
v___y_543_ = v___x_550_;
goto v___jp_542_;
}
else
{
size_t v___x_551_; size_t v___x_552_; lean_object* v___y_553_; uint8_t v___y_554_; 
v___x_551_ = ((size_t)0ULL);
v___x_552_ = lean_usize_of_nat(v___x_547_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__4(v_args_539_, v___x_551_, v___x_552_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
v___y_553_ = _res.v0;
v___y_554_ = _res.v1;
}
lean_dec_ref(v_args_539_);
if (v___y_554_ == 0)
{
uint8_t v___x_555_; lean_object* v___x_556_; 
v___x_555_ = lean_unbox(v___y_553_);
lean_dec(v___y_553_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___lam__0(v___x_555_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
v___x_556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_556_, 0, _res.v0);
}
v___y_543_ = v___x_556_;
goto v___jp_542_;
}
else
{
lean_dec(v___y_540_);
struct lean_results_1 _res = {v___y_553_, v___y_554_};
return _res;
}
}
}
v___jp_542_:
{
if (lean_ptr_tag(v___y_543_) == 0)
{
uint8_t v___x_544_; 
v___x_544_ = lean_unbox(v___y_540_);
if (v___x_544_ == 0)
{
uint8_t v_tag_545_; 
lean_dec_ref_known(v___y_543_, 1);
v_tag_545_ = 0;
struct lean_results_1 _res = {v___y_540_, v_tag_545_};
return _res;
}
else
{
lean_dec(v___y_540_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_543_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_543_);
lean_dec_ref(v___y_543_);
return _res;
}
}
else
{
lean_dec(v___y_540_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_543_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_543_);
lean_dec_ref(v___y_543_);
return _res;
}
}
}
else
{
lean_dec_ref(v_args_539_);
struct lean_results_1 _res = {v___y_540_, v___y_541_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_431_:
{
uint8_t v___x_432_; uint8_t v_tag_433_; lean_object* v___x_434_; 
v___x_432_ = 1;
v_tag_433_ = 0;
v___x_434_ = lean_box(v___x_432_);
struct lean_results_1 _res = {v___x_434_, v_tag_433_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_go(lean_object* v_fvarId_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
uint8_t v___x_565_; lean_object* v___y_566_; uint8_t v___y_567_; 
v___x_565_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_565_, v_fvarId_557_, v_a_561_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
if (v___y_567_ == 0)
{
if (lean_obj_tag(v___y_566_) == 1)
{
lean_object* v_val_568_; lean_object* v_value_569_; uint8_t v___x_570_; 
v_val_568_ = lean_ctor_get(v___y_566_, 0);
lean_inc(v_val_568_);
lean_dec_ref_known(v___y_566_, 1);
v_value_569_ = lean_ctor_get(v_val_568_, 3);
lean_inc(v_value_569_);
lean_dec(v_val_568_);
v___x_570_ = 0;
return l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue(v___x_570_, v_value_569_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
}
else
{
uint8_t v___x_573_; uint8_t v_tag_574_; lean_object* v___x_575_; 
lean_dec(v___y_566_);
v___x_573_ = 0;
v_tag_574_ = 0;
v___x_575_ = lean_box(v___x_573_);
struct lean_results_1 _res = {v___x_575_, v_tag_574_};
return _res;
}
}
else
{
uint8_t v_tag_576_; 
v_tag_576_ = 1;
struct lean_results_1 _res = {v___y_566_, v_tag_576_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar(lean_object* v_fvarId_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v___x_585_; lean_object* v_fvarDecisionCache_586_; lean_object* v___x_587_; 
v___x_585_ = lean_st_ref_get(v_a_579_);
v_fvarDecisionCache_586_ = lean_ctor_get(v___x_585_, 1);
lean_inc_ref(v_fvarDecisionCache_586_);
lean_dec(v___x_585_);
v___x_587_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___redArg(v_fvarDecisionCache_586_, v_fvarId_577_);
lean_dec_ref(v_fvarDecisionCache_586_);
if (lean_obj_tag(v___x_587_) == 1)
{
lean_object* v_val_588_; uint8_t v_tag_589_; 
lean_dec(v_fvarId_577_);
v_val_588_ = lean_ctor_get(v___x_587_, 0);
lean_inc(v_val_588_);
lean_dec_ref_known(v___x_587_, 1);
v_tag_589_ = 0;
struct lean_results_1 _res = {v_val_588_, v_tag_589_};
return _res;
}
else
{
lean_object* v___y_590_; uint8_t v___y_591_; 
lean_dec(v___x_587_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_go(v_fvarId_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
lean_object* v___x_592_; lean_object* v_decls_593_; lean_object* v_fvarDecisionCache_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_604_; 
v___x_592_ = lean_st_ref_take(v_a_579_);
v_decls_593_ = lean_ctor_get(v___x_592_, 0);
v_fvarDecisionCache_594_ = lean_ctor_get(v___x_592_, 1);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_592_);
if (v_isSharedCheck_604_ == 0)
{
v___x_596_ = v___x_592_;
v_isShared_597_ = v_isSharedCheck_604_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_fvarDecisionCache_594_);
lean_inc(v_decls_593_);
lean_dec(v___x_592_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_604_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_600_; 
lean_inc(v___y_590_);
v___x_598_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7___redArg(v_fvarDecisionCache_594_, v_fvarId_577_, v___y_590_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v___x_598_);
v___x_600_ = v___x_596_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_decls_593_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v___x_598_);
v___x_600_ = v_reuseFailAlloc_603_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
lean_object* v___x_601_; uint8_t v_tag_602_; 
v___x_601_ = lean_st_ref_put(v_a_579_, v___x_600_);
v_tag_602_ = 0;
struct lean_results_1 _res = {v___y_590_, v_tag_602_};
return _res;
}
}
}
else
{
lean_dec(v_fvarId_577_);
struct lean_results_1 _res = {v___y_590_, v___y_591_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg(lean_object* v_arg_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_){
_start:
{
if (lean_obj_tag(v_arg_605_) == 1)
{
lean_object* v_fvarId_613_; 
v_fvarId_613_ = lean_ctor_get(v_arg_605_, 0);
lean_inc(v_fvarId_613_);
lean_dec_ref_known(v_arg_605_, 1);
return l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar(v_fvarId_613_, v_a_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
}
else
{
uint8_t v___x_616_; uint8_t v_tag_617_; lean_object* v___x_618_; 
lean_dec(v_arg_605_);
v___x_616_ = 1;
v_tag_617_ = 0;
v___x_618_ = lean_box(v___x_616_);
struct lean_results_1 _res = {v___x_618_, v_tag_617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg___boxed(lean_object* v_arg_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_){
_start:
{
lean_object* v_res_627_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg(v_arg_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_);
v_res_627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_627_, 0, _res.v0);
}
lean_dec(v_a_625_);
lean_dec_ref(v_a_624_);
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_go___boxed(lean_object* v_fvarId_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_go(v_fvarId_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v_a_634_);
lean_dec_ref(v_a_633_);
lean_dec(v_a_632_);
lean_dec_ref(v_a_631_);
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_fvarId_628_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__4___boxed(lean_object* v_as_637_, lean_object* v_i_638_, lean_object* v_stop_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_){
_start:
{
size_t v_i_boxed_647_; size_t v_stop_boxed_648_; lean_object* v_res_649_; 
v_i_boxed_647_ = lean_unbox_usize(v_i_638_);
lean_dec(v_i_638_);
v_stop_boxed_648_ = lean_unbox_usize(v_stop_639_);
lean_dec(v_stop_639_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__4(v_as_637_, v_i_boxed_647_, v_stop_boxed_648_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
v_res_649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_649_, 0, _res.v0);
}
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec_ref(v_as_637_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__1___boxed(lean_object* v___x_650_, lean_object* v_as_651_, lean_object* v_i_652_, lean_object* v_stop_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
uint8_t v___x_12255__boxed_661_; size_t v_i_boxed_662_; size_t v_stop_boxed_663_; lean_object* v_res_664_; 
v___x_12255__boxed_661_ = lean_unbox(v___x_650_);
v_i_boxed_662_ = lean_unbox_usize(v_i_652_);
lean_dec(v_i_652_);
v_stop_boxed_663_ = lean_unbox_usize(v_stop_653_);
lean_dec(v_stop_653_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue_spec__1(v___x_12255__boxed_661_, v_as_651_, v_i_boxed_662_, v_stop_boxed_663_, v___y_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_);
v_res_664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_664_, 0, _res.v0);
}
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec_ref(v_as_651_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar___boxed(lean_object* v_fvarId_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_res_673_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar(v_fvarId_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec(v_a_671_);
lean_dec_ref(v_a_670_);
lean_dec(v_a_669_);
lean_dec_ref(v_a_668_);
lean_dec(v_a_667_);
lean_dec_ref(v_a_666_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue___boxed(lean_object* v_isRoot_674_, lean_object* v_v_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_){
_start:
{
uint8_t v_isRoot_boxed_683_; lean_object* v_res_684_; 
v_isRoot_boxed_683_ = lean_unbox(v_isRoot_674_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue(v_isRoot_boxed_683_, v_v_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v_a_681_);
lean_dec_ref(v_a_680_);
lean_dec(v_a_679_);
lean_dec_ref(v_a_678_);
lean_dec(v_a_677_);
lean_dec_ref(v_a_676_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6(lean_object* v_00_u03b2_685_, lean_object* v_m_686_, lean_object* v_a_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___redArg(v_m_686_, v_a_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6___boxed(lean_object* v_00_u03b2_689_, lean_object* v_m_690_, lean_object* v_a_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6(v_00_u03b2_689_, v_m_690_, v_a_691_);
lean_dec(v_a_691_);
lean_dec_ref(v_m_690_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7(lean_object* v_00_u03b2_693_, lean_object* v_m_694_, lean_object* v_a_695_, lean_object* v_b_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7___redArg(v_m_694_, v_a_695_, v_b_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7(lean_object* v_00_u03b2_698_, lean_object* v_a_699_, lean_object* v_x_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___redArg(v_a_699_, v_x_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7___boxed(lean_object* v_00_u03b2_702_, lean_object* v_a_703_, lean_object* v_x_704_){
_start:
{
lean_object* v_res_705_; 
v_res_705_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__6_spec__7(v_00_u03b2_702_, v_a_703_, v_x_704_);
lean_dec(v_x_704_);
lean_dec(v_a_703_);
return v_res_705_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9(lean_object* v_00_u03b2_706_, lean_object* v_a_707_, lean_object* v_x_708_){
_start:
{
uint8_t v___x_709_; 
v___x_709_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___redArg(v_a_707_, v_x_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9___boxed(lean_object* v_00_u03b2_710_, lean_object* v_a_711_, lean_object* v_x_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__9(v_00_u03b2_710_, v_a_711_, v_x_712_);
lean_dec(v_x_712_);
lean_dec(v_a_711_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10(lean_object* v_00_u03b2_715_, lean_object* v_data_716_){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10___redArg(v_data_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__11(lean_object* v_00_u03b2_718_, lean_object* v_a_719_, lean_object* v_b_720_, lean_object* v_x_721_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__11___redArg(v_a_719_, v_b_720_, v_x_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11(lean_object* v_00_u03b2_723_, lean_object* v_i_724_, lean_object* v_source_725_, lean_object* v_target_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11___redArg(v_i_724_, v_source_725_, v_target_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_728_, lean_object* v_x_729_, lean_object* v_x_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_ExtractClosed_shouldExtractFVar_spec__7_spec__10_spec__11_spec__12___redArg(v_x_729_, v_x_730_);
return v___x_731_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain(lean_object* v_prevArrayId_737_, lean_object* v_decl_738_, lean_object* v_k_739_, lean_object* v_illegalSet_740_, lean_object* v_size_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_){
_start:
{
lean_object* v_decl_753_; lean_object* v_k_754_; lean_object* v_illegalSet_755_; lean_object* v_zero_763_; uint8_t v_isZero_764_; 
v_zero_763_ = lean_unsigned_to_nat(0u);
v_isZero_764_ = lean_nat_dec_eq(v_size_741_, v_zero_763_);
if (v_isZero_764_ == 1)
{
lean_object* v___x_765_; uint8_t v_tag_766_; 
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
v___x_765_ = lean_box(0);
v_tag_766_ = 0;
struct lean_results_1 _res = {v___x_765_, v_tag_766_};
return _res;
}
else
{
lean_object* v_value_767_; 
v_value_767_ = lean_ctor_get(v_decl_738_, 3);
if (lean_obj_tag(v_value_767_) == 3)
{
lean_object* v_declName_768_; 
v_declName_768_ = lean_ctor_get(v_value_767_, 0);
if (lean_obj_tag(v_declName_768_) == 1)
{
lean_object* v_pre_769_; 
v_pre_769_ = lean_ctor_get(v_declName_768_, 0);
if (lean_obj_tag(v_pre_769_) == 1)
{
lean_object* v_pre_770_; 
v_pre_770_ = lean_ctor_get(v_pre_769_, 0);
if (lean_obj_tag(v_pre_770_) == 0)
{
lean_object* v_fvarId_771_; lean_object* v_args_772_; lean_object* v_str_773_; lean_object* v_str_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v_fvarId_771_ = lean_ctor_get(v_decl_738_, 0);
v_args_772_ = lean_ctor_get(v_value_767_, 2);
v_str_773_ = lean_ctor_get(v_declName_768_, 1);
v_str_774_ = lean_ctor_get(v_pre_769_, 1);
v___x_775_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__0));
v___x_776_ = lean_string_dec_eq(v_str_774_, v___x_775_);
if (v___x_776_ == 0)
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
else
{
lean_object* v___x_777_; uint8_t v___x_778_; 
v___x_777_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__1));
v___x_778_ = lean_string_dec_eq(v_str_773_, v___x_777_);
if (v___x_778_ == 0)
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_779_ = lean_array_get_size(v_args_772_);
v___x_780_ = lean_unsigned_to_nat(3u);
v___x_781_ = lean_nat_dec_eq(v___x_779_, v___x_780_);
if (v___x_781_ == 0)
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
else
{
lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_782_ = lean_unsigned_to_nat(1u);
v___x_783_ = lean_array_fget_borrowed(v_args_772_, v___x_782_);
if (lean_obj_tag(v___x_783_) == 1)
{
lean_object* v_fvarId_784_; uint8_t v___x_785_; 
v_fvarId_784_ = lean_ctor_get(v___x_783_, 0);
v___x_785_ = l_Lean_instBEqFVarId_beq(v_fvarId_784_, v_prevArrayId_737_);
lean_dec(v_prevArrayId_737_);
if (v___x_785_ == 0)
{
lean_object* v___x_786_; uint8_t v_tag_787_; 
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
v___x_786_ = lean_box(0);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_786_, v_tag_787_};
return _res;
}
else
{
lean_object* v_n_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___y_791_; uint8_t v___y_792_; 
v_n_788_ = lean_nat_sub(v_size_741_, v___x_782_);
lean_dec(v_size_741_);
v___x_789_ = lean_unsigned_to_nat(2u);
v___x_790_ = lean_array_fget_borrowed(v_args_772_, v___x_789_);
lean_inc(v___x_790_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractArg(v___x_790_, v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
if (v___y_792_ == 0)
{
uint8_t v___x_793_; 
v___x_793_ = lean_unbox(v___y_791_);
lean_dec(v___y_791_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; uint8_t v_tag_795_; 
lean_dec(v_n_788_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
v___x_794_ = lean_box(0);
v_tag_795_ = 0;
struct lean_results_1 _res = {v___x_794_, v_tag_795_};
return _res;
}
else
{
uint8_t v___x_796_; 
v___x_796_ = lean_nat_dec_eq(v_n_788_, v_zero_763_);
if (v___x_796_ == 0)
{
lean_inc(v_fvarId_771_);
lean_dec_ref(v_decl_738_);
if (lean_ptr_tag(v_k_739_) == 0)
{
lean_object* v_decl_797_; lean_object* v_k_798_; lean_object* v___x_799_; 
v_decl_797_ = lean_ctor_get(v_k_739_, 0);
lean_inc_ref(v_decl_797_);
v_k_798_ = lean_ctor_get(v_k_739_, 1);
lean_inc_ref(v_k_798_);
lean_dec_ref_known(v_k_739_, 2);
lean_inc(v_fvarId_771_);
v___x_799_ = l_Lean_FVarIdSet_insert(v_illegalSet_740_, v_fvarId_771_);
v_prevArrayId_737_ = v_fvarId_771_;
v_decl_738_ = v_decl_797_;
v_k_739_ = v_k_798_;
v_illegalSet_740_ = v___x_799_;
v_size_741_ = v_n_788_;
goto _start;
}
else
{
lean_object* v___x_802_; uint8_t v_tag_803_; 
lean_dec(v_n_788_);
lean_dec(v_fvarId_771_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
v___x_802_ = lean_box(0);
v_tag_803_ = 0;
struct lean_results_1 _res = {v___x_802_, v_tag_803_};
return _res;
}
}
else
{
lean_dec(v_n_788_);
if (lean_ptr_tag(v_k_739_) == 0)
{
lean_object* v_decl_804_; lean_object* v_value_805_; 
v_decl_804_ = lean_ctor_get(v_k_739_, 0);
lean_inc_ref(v_decl_804_);
v_value_805_ = lean_ctor_get(v_decl_804_, 3);
lean_inc(v_value_805_);
if (lean_obj_tag(v_value_805_) == 3)
{
lean_object* v_declName_806_; 
v_declName_806_ = lean_ctor_get(v_value_805_, 0);
lean_inc(v_declName_806_);
if (lean_obj_tag(v_declName_806_) == 1)
{
lean_object* v_pre_807_; 
v_pre_807_ = lean_ctor_get(v_declName_806_, 0);
lean_inc(v_pre_807_);
if (lean_obj_tag(v_pre_807_) == 1)
{
lean_object* v_pre_808_; 
v_pre_808_ = lean_ctor_get(v_pre_807_, 0);
lean_inc(v_pre_808_);
if (lean_obj_tag(v_pre_808_) == 0)
{
lean_object* v_k_809_; lean_object* v_fvarId_810_; lean_object* v_binderName_811_; lean_object* v_type_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_879_; 
v_k_809_ = lean_ctor_get(v_k_739_, 1);
v_fvarId_810_ = lean_ctor_get(v_decl_804_, 0);
v_binderName_811_ = lean_ctor_get(v_decl_804_, 1);
v_type_812_ = lean_ctor_get(v_decl_804_, 2);
v_isSharedCheck_879_ = !lean_is_exclusive(v_decl_804_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; 
v_unused_880_ = lean_ctor_get(v_decl_804_, 3);
lean_dec(v_unused_880_);
v___x_814_ = v_decl_804_;
v_isShared_815_ = v_isSharedCheck_879_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_type_812_);
lean_inc(v_binderName_811_);
lean_inc(v_fvarId_810_);
lean_dec(v_decl_804_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_879_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v_us_816_; lean_object* v_args_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_877_; 
v_us_816_ = lean_ctor_get(v_value_805_, 1);
v_args_817_ = lean_ctor_get(v_value_805_, 2);
v_isSharedCheck_877_ = !lean_is_exclusive(v_value_805_);
if (v_isSharedCheck_877_ == 0)
{
lean_object* v_unused_878_; 
v_unused_878_ = lean_ctor_get(v_value_805_, 0);
lean_dec(v_unused_878_);
v___x_819_ = v_value_805_;
v_isShared_820_ = v_isSharedCheck_877_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_args_817_);
lean_inc(v_us_816_);
lean_dec(v_value_805_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_877_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v_str_821_; lean_object* v_str_822_; lean_object* v___x_823_; uint8_t v___x_824_; 
v_str_821_ = lean_ctor_get(v_declName_806_, 1);
lean_inc_ref(v_str_821_);
lean_dec_ref_known(v_declName_806_, 2);
v_str_822_ = lean_ctor_get(v_pre_807_, 1);
lean_inc_ref(v_str_822_);
lean_dec_ref_known(v_pre_807_, 2);
v___x_823_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__2));
v___x_824_ = lean_string_dec_eq(v_str_822_, v___x_823_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_825_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__3));
v___x_826_ = lean_string_dec_eq(v_str_822_, v___x_825_);
lean_dec_ref(v_str_822_);
if (v___x_826_ == 0)
{
lean_dec_ref(v_str_821_);
lean_del_object(v___x_819_);
lean_dec_ref(v_args_817_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
else
{
lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_827_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__4));
v___x_828_ = lean_string_dec_eq(v_str_821_, v___x_827_);
lean_dec_ref(v_str_821_);
if (v___x_828_ == 0)
{
lean_del_object(v___x_819_);
lean_dec_ref(v_args_817_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
else
{
lean_object* v___x_829_; uint8_t v___x_830_; 
v___x_829_ = lean_array_get_size(v_args_817_);
v___x_830_ = lean_nat_dec_eq(v___x_829_, v___x_782_);
if (v___x_830_ == 0)
{
lean_del_object(v___x_819_);
lean_dec_ref(v_args_817_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_array_fget(v_args_817_, v_zero_763_);
lean_dec_ref(v_args_817_);
if (lean_obj_tag(v___x_831_) == 1)
{
lean_object* v_fvarId_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_851_; 
v_fvarId_832_ = lean_ctor_get(v___x_831_, 0);
v_isSharedCheck_851_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_851_ == 0)
{
v___x_834_ = v___x_831_;
v_isShared_835_ = v_isSharedCheck_851_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_fvarId_832_);
lean_dec(v___x_831_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_851_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
uint8_t v___x_836_; 
v___x_836_ = l_Lean_instBEqFVarId_beq(v_fvarId_832_, v_fvarId_771_);
if (v___x_836_ == 0)
{
lean_del_object(v___x_834_);
lean_dec(v_fvarId_832_);
lean_del_object(v___x_819_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
else
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_840_; 
lean_inc_ref(v_k_809_);
lean_inc(v_fvarId_771_);
lean_dec_ref_known(v_k_739_, 2);
lean_dec_ref(v_decl_738_);
v___x_837_ = l_Lean_Name_str___override(v_pre_808_, v___x_825_);
v___x_838_ = l_Lean_Name_str___override(v___x_837_, v___x_827_);
if (v_isShared_835_ == 0)
{
v___x_840_ = v___x_834_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_fvarId_832_);
v___x_840_ = v_reuseFailAlloc_850_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_841_ = lean_mk_empty_array_with_capacity(v___x_782_);
v___x_842_ = lean_array_push(v___x_841_, v___x_840_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 2, v___x_842_);
lean_ctor_set(v___x_819_, 0, v___x_838_);
v___x_844_ = v___x_819_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_838_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_us_816_);
lean_ctor_set(v_reuseFailAlloc_849_, 2, v___x_842_);
v___x_844_ = v_reuseFailAlloc_849_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
lean_object* v___x_846_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 3, v___x_844_);
v___x_846_ = v___x_814_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_fvarId_810_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_binderName_811_);
lean_ctor_set(v_reuseFailAlloc_848_, 2, v_type_812_);
lean_ctor_set(v_reuseFailAlloc_848_, 3, v___x_844_);
v___x_846_ = v_reuseFailAlloc_848_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_847_; 
v___x_847_ = l_Lean_FVarIdSet_insert(v_illegalSet_740_, v_fvarId_771_);
v_decl_753_ = v___x_846_;
v_k_754_ = v_k_809_;
v_illegalSet_755_ = v___x_847_;
goto v___jp_752_;
}
}
}
}
}
}
else
{
lean_dec(v___x_831_);
lean_del_object(v___x_819_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
}
}
}
}
else
{
lean_object* v___x_852_; uint8_t v___x_853_; 
lean_dec_ref(v_str_822_);
v___x_852_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__4));
v___x_853_ = lean_string_dec_eq(v_str_821_, v___x_852_);
lean_dec_ref(v_str_821_);
if (v___x_853_ == 0)
{
lean_del_object(v___x_819_);
lean_dec_ref(v_args_817_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
else
{
lean_object* v___x_854_; uint8_t v___x_855_; 
v___x_854_ = lean_array_get_size(v_args_817_);
v___x_855_ = lean_nat_dec_eq(v___x_854_, v___x_782_);
if (v___x_855_ == 0)
{
lean_del_object(v___x_819_);
lean_dec_ref(v_args_817_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
else
{
lean_object* v___x_856_; 
v___x_856_ = lean_array_fget(v_args_817_, v_zero_763_);
lean_dec_ref(v_args_817_);
if (lean_obj_tag(v___x_856_) == 1)
{
lean_object* v_fvarId_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_876_; 
v_fvarId_857_ = lean_ctor_get(v___x_856_, 0);
v_isSharedCheck_876_ = !lean_is_exclusive(v___x_856_);
if (v_isSharedCheck_876_ == 0)
{
v___x_859_ = v___x_856_;
v_isShared_860_ = v_isSharedCheck_876_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_fvarId_857_);
lean_dec(v___x_856_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_876_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
uint8_t v___x_861_; 
v___x_861_ = l_Lean_instBEqFVarId_beq(v_fvarId_857_, v_fvarId_771_);
if (v___x_861_ == 0)
{
lean_del_object(v___x_859_);
lean_dec(v_fvarId_857_);
lean_del_object(v___x_819_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
else
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_865_; 
lean_inc_ref(v_k_809_);
lean_inc(v_fvarId_771_);
lean_dec_ref_known(v_k_739_, 2);
lean_dec_ref(v_decl_738_);
v___x_862_ = l_Lean_Name_str___override(v_pre_808_, v___x_823_);
v___x_863_ = l_Lean_Name_str___override(v___x_862_, v___x_852_);
if (v_isShared_860_ == 0)
{
v___x_865_ = v___x_859_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_fvarId_857_);
v___x_865_ = v_reuseFailAlloc_875_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_869_; 
v___x_866_ = lean_mk_empty_array_with_capacity(v___x_782_);
v___x_867_ = lean_array_push(v___x_866_, v___x_865_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 2, v___x_867_);
lean_ctor_set(v___x_819_, 0, v___x_863_);
v___x_869_ = v___x_819_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v___x_863_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_us_816_);
lean_ctor_set(v_reuseFailAlloc_874_, 2, v___x_867_);
v___x_869_ = v_reuseFailAlloc_874_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
lean_object* v___x_871_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 3, v___x_869_);
v___x_871_ = v___x_814_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v_fvarId_810_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v_binderName_811_);
lean_ctor_set(v_reuseFailAlloc_873_, 2, v_type_812_);
lean_ctor_set(v_reuseFailAlloc_873_, 3, v___x_869_);
v___x_871_ = v_reuseFailAlloc_873_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
lean_object* v___x_872_; 
v___x_872_ = l_Lean_FVarIdSet_insert(v_illegalSet_740_, v_fvarId_771_);
v_decl_753_ = v___x_871_;
v_k_754_ = v_k_809_;
v_illegalSet_755_ = v___x_872_;
goto v___jp_752_;
}
}
}
}
}
}
else
{
lean_dec(v___x_856_);
lean_del_object(v___x_819_);
lean_dec(v_us_816_);
lean_del_object(v___x_814_);
lean_dec_ref(v_type_812_);
lean_dec(v_binderName_811_);
lean_dec(v_fvarId_810_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_807_, 2);
lean_dec(v_pre_808_);
lean_dec_ref_known(v_declName_806_, 2);
lean_dec_ref_known(v_value_805_, 3);
lean_dec_ref(v_decl_804_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
}
else
{
lean_dec(v_pre_807_);
lean_dec_ref_known(v_declName_806_, 2);
lean_dec_ref_known(v_value_805_, 3);
lean_dec_ref(v_decl_804_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
}
else
{
lean_dec(v_declName_806_);
lean_dec_ref_known(v_value_805_, 3);
lean_dec_ref(v_decl_804_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
}
else
{
lean_dec(v_value_805_);
lean_dec_ref(v_decl_804_);
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
}
else
{
v_decl_753_ = v_decl_738_;
v_k_754_ = v_k_739_;
v_illegalSet_755_ = v_illegalSet_740_;
goto v___jp_752_;
}
}
}
}
else
{
uint8_t v_tag_881_; 
lean_dec(v_n_788_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
v_tag_881_ = 1;
struct lean_results_1 _res = {v___y_791_, v_tag_881_};
return _res;
}
}
}
else
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
}
}
}
}
else
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
}
else
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
}
else
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
}
else
{
lean_dec(v_size_741_);
lean_dec(v_illegalSet_740_);
lean_dec_ref(v_k_739_);
lean_dec_ref(v_decl_738_);
lean_dec(v_prevArrayId_737_);
goto v___jp_749_;
}
}
v___jp_749_:
{
lean_object* v___x_750_; uint8_t v_tag_751_; 
v___x_750_ = lean_box(0);
v_tag_751_ = 0;
struct lean_results_1 _res = {v___x_750_, v_tag_751_};
return _res;
}
v___jp_752_:
{
uint8_t v___x_756_; uint8_t v___x_757_; 
v___x_756_ = 0;
v___x_757_ = l_Lean_Compiler_LCNF_Code_dependsOn(v___x_756_, v_k_754_, v_illegalSet_755_);
lean_dec(v_illegalSet_755_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; lean_object* v___x_759_; uint8_t v_tag_760_; 
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v_decl_753_);
lean_ctor_set(v___x_758_, 1, v_k_754_);
v___x_759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_759_, 0, v___x_758_);
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
else
{
lean_object* v___x_761_; uint8_t v_tag_762_; 
lean_dec_ref(v_k_754_);
lean_dec_ref(v_decl_753_);
v___x_761_ = lean_box(0);
v_tag_762_ = 0;
struct lean_results_1 _res = {v___x_761_, v_tag_762_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___boxed(lean_object* v_prevArrayId_882_, lean_object* v_decl_883_, lean_object* v_k_884_, lean_object* v_illegalSet_885_, lean_object* v_size_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_){
_start:
{
lean_object* v_res_894_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain(v_prevArrayId_882_, v_decl_883_, v_k_884_, v_illegalSet_885_, v_size_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_);
v_res_894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_894_, 0, _res.v0);
}
lean_dec(v_a_892_);
lean_dec_ref(v_a_891_);
lean_dec(v_a_890_);
lean_dec_ref(v_a_889_);
lean_dec(v_a_888_);
lean_dec_ref(v_a_887_);
return v_res_894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral(lean_object* v_decl_897_, lean_object* v_k_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_value_915_; 
v_value_915_ = lean_ctor_get(v_decl_897_, 3);
if (lean_obj_tag(v_value_915_) == 3)
{
lean_object* v_declName_916_; 
v_declName_916_ = lean_ctor_get(v_value_915_, 0);
if (lean_obj_tag(v_declName_916_) == 1)
{
lean_object* v_pre_917_; 
v_pre_917_ = lean_ctor_get(v_declName_916_, 0);
if (lean_obj_tag(v_pre_917_) == 1)
{
lean_object* v_pre_918_; 
v_pre_918_ = lean_ctor_get(v_pre_917_, 0);
if (lean_obj_tag(v_pre_918_) == 0)
{
lean_object* v_args_919_; lean_object* v_str_920_; lean_object* v_str_921_; lean_object* v___x_922_; uint8_t v___x_923_; 
v_args_919_ = lean_ctor_get(v_value_915_, 2);
v_str_920_ = lean_ctor_get(v_declName_916_, 1);
v_str_921_ = lean_ctor_get(v_pre_917_, 1);
v___x_922_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__0));
v___x_923_ = lean_string_dec_eq(v_str_921_, v___x_922_);
if (v___x_923_ == 0)
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
else
{
lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_924_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__1));
v___x_925_ = lean_string_dec_eq(v_str_920_, v___x_924_);
if (v___x_925_ == 0)
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
else
{
lean_object* v___x_926_; lean_object* v___x_927_; uint8_t v___x_928_; 
v___x_926_ = lean_array_get_size(v_args_919_);
v___x_927_ = lean_unsigned_to_nat(3u);
v___x_928_ = lean_nat_dec_eq(v___x_926_, v___x_927_);
if (v___x_928_ == 0)
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
else
{
lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_929_ = lean_unsigned_to_nat(1u);
v___x_930_ = lean_array_fget_borrowed(v_args_919_, v___x_929_);
if (lean_obj_tag(v___x_930_) == 1)
{
lean_object* v_fvarId_931_; lean_object* v___x_932_; uint8_t v___x_933_; lean_object* v___y_934_; uint8_t v___y_935_; 
v_fvarId_931_ = lean_ctor_get(v___x_930_, 0);
v___x_932_ = lean_box(1);
v___x_933_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_933_, v_fvarId_931_, v_a_902_);
v___y_934_ = _res.v0;
v___y_935_ = _res.v1;
}
if (v___y_935_ == 0)
{
if (lean_obj_tag(v___y_934_) == 1)
{
lean_object* v_val_936_; lean_object* v_fvarId_937_; lean_object* v_value_938_; lean_object* v_sizeFVar_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; 
v_val_936_ = lean_ctor_get(v___y_934_, 0);
lean_inc(v_val_936_);
lean_dec_ref_known(v___y_934_, 1);
v_fvarId_937_ = lean_ctor_get(v_val_936_, 0);
lean_inc(v_fvarId_937_);
v_value_938_ = lean_ctor_get(v_val_936_, 3);
lean_inc(v_value_938_);
lean_dec(v_val_936_);
if (lean_obj_tag(v_value_938_) == 3)
{
lean_object* v_declName_955_; 
v_declName_955_ = lean_ctor_get(v_value_938_, 0);
lean_inc(v_declName_955_);
if (lean_obj_tag(v_declName_955_) == 1)
{
lean_object* v_pre_956_; 
v_pre_956_ = lean_ctor_get(v_declName_955_, 0);
lean_inc(v_pre_956_);
if (lean_obj_tag(v_pre_956_) == 1)
{
lean_object* v_pre_957_; 
v_pre_957_ = lean_ctor_get(v_pre_956_, 0);
if (lean_obj_tag(v_pre_957_) == 0)
{
lean_object* v_args_958_; lean_object* v_str_959_; lean_object* v_str_960_; uint8_t v___x_961_; 
v_args_958_ = lean_ctor_get(v_value_938_, 2);
lean_inc_ref(v_args_958_);
lean_dec_ref_known(v_value_938_, 3);
v_str_959_ = lean_ctor_get(v_declName_955_, 1);
lean_inc_ref(v_str_959_);
lean_dec_ref_known(v_declName_955_, 2);
v_str_960_ = lean_ctor_get(v_pre_956_, 1);
lean_inc_ref(v_str_960_);
lean_dec_ref_known(v_pre_956_, 2);
v___x_961_ = lean_string_dec_eq(v_str_960_, v___x_922_);
lean_dec_ref(v_str_960_);
if (v___x_961_ == 0)
{
lean_dec_ref(v_str_959_);
lean_dec_ref(v_args_958_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
else
{
lean_object* v___x_962_; uint8_t v___x_963_; 
v___x_962_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__0));
v___x_963_ = lean_string_dec_eq(v_str_959_, v___x_962_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_964_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__1));
v___x_965_ = lean_string_dec_eq(v_str_959_, v___x_964_);
lean_dec_ref(v_str_959_);
if (v___x_965_ == 0)
{
lean_dec_ref(v_args_958_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
else
{
lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v___x_968_; 
v___x_966_ = lean_array_get_size(v_args_958_);
v___x_967_ = lean_unsigned_to_nat(2u);
v___x_968_ = lean_nat_dec_eq(v___x_966_, v___x_967_);
if (v___x_968_ == 0)
{
lean_dec_ref(v_args_958_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
else
{
lean_object* v___x_969_; 
v___x_969_ = lean_array_fget(v_args_958_, v___x_929_);
lean_dec_ref(v_args_958_);
if (lean_obj_tag(v___x_969_) == 1)
{
lean_object* v_fvarId_970_; 
v_fvarId_970_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_fvarId_970_);
lean_dec_ref_known(v___x_969_, 1);
v_sizeFVar_940_ = v_fvarId_970_;
v___y_941_ = v_a_899_;
v___y_942_ = v_a_900_;
v___y_943_ = v_a_901_;
v___y_944_ = v_a_902_;
v___y_945_ = v_a_903_;
v___y_946_ = v_a_904_;
goto v___jp_939_;
}
else
{
lean_dec(v___x_969_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
}
}
}
else
{
lean_object* v___x_971_; lean_object* v___x_972_; uint8_t v___x_973_; 
lean_dec_ref(v_str_959_);
v___x_971_ = lean_array_get_size(v_args_958_);
v___x_972_ = lean_unsigned_to_nat(2u);
v___x_973_ = lean_nat_dec_eq(v___x_971_, v___x_972_);
if (v___x_973_ == 0)
{
lean_dec_ref(v_args_958_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
else
{
lean_object* v___x_974_; 
v___x_974_ = lean_array_fget(v_args_958_, v___x_929_);
lean_dec_ref(v_args_958_);
if (lean_obj_tag(v___x_974_) == 1)
{
lean_object* v_fvarId_975_; 
v_fvarId_975_ = lean_ctor_get(v___x_974_, 0);
lean_inc(v_fvarId_975_);
lean_dec_ref_known(v___x_974_, 1);
v_sizeFVar_940_ = v_fvarId_975_;
v___y_941_ = v_a_899_;
v___y_942_ = v_a_900_;
v___y_943_ = v_a_901_;
v___y_944_ = v_a_902_;
v___y_945_ = v_a_903_;
v___y_946_ = v_a_904_;
goto v___jp_939_;
}
else
{
lean_dec(v___x_974_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_956_, 2);
lean_dec_ref_known(v_declName_955_, 2);
lean_dec_ref_known(v_value_938_, 3);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
}
else
{
lean_dec(v_pre_956_);
lean_dec_ref_known(v_declName_955_, 2);
lean_dec_ref_known(v_value_938_, 3);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
}
else
{
lean_dec_ref_known(v_value_938_, 3);
lean_dec(v_declName_955_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
}
else
{
lean_dec(v_value_938_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_909_;
}
v___jp_939_:
{
lean_object* v___y_947_; uint8_t v___y_948_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_933_, v_sizeFVar_940_, v___y_944_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
lean_dec(v_sizeFVar_940_);
if (v___y_948_ == 0)
{
if (lean_obj_tag(v___y_947_) == 1)
{
lean_object* v_val_949_; 
v_val_949_ = lean_ctor_get(v___y_947_, 0);
lean_inc(v_val_949_);
lean_dec_ref_known(v___y_947_, 1);
if (lean_obj_tag(v_val_949_) == 0)
{
lean_object* v_value_950_; 
v_value_950_ = lean_ctor_get(v_val_949_, 0);
lean_inc_ref(v_value_950_);
lean_dec_ref_known(v_val_949_, 1);
if (lean_ptr_tag(v_value_950_) == 0)
{
lean_object* v_val_951_; 
v_val_951_ = lean_ctor_get(v_value_950_, 0);
lean_inc(v_val_951_);
lean_dec_ref_known(v_value_950_, 1);
return l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain(v_fvarId_937_, v_decl_897_, v_k_898_, v___x_932_, v_val_951_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
}
else
{
lean_dec_ref(v_value_950_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_906_;
}
}
else
{
lean_dec(v_val_949_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_906_;
}
}
else
{
lean_dec(v___y_947_);
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_906_;
}
}
else
{
uint8_t v_tag_954_; 
lean_dec(v_fvarId_937_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
v_tag_954_ = 1;
struct lean_results_1 _res = {v___y_947_, v_tag_954_};
return _res;
}
}
}
else
{
lean_object* v___x_976_; uint8_t v_tag_977_; 
lean_dec(v___y_934_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
v___x_976_ = lean_box(0);
v_tag_977_ = 0;
struct lean_results_1 _res = {v___x_976_, v_tag_977_};
return _res;
}
}
else
{
uint8_t v_tag_978_; 
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
v_tag_978_ = 1;
struct lean_results_1 _res = {v___y_934_, v_tag_978_};
return _res;
}
}
else
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
}
}
}
}
else
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
}
else
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
}
else
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
}
else
{
lean_dec_ref(v_k_898_);
lean_dec_ref(v_decl_897_);
goto v___jp_912_;
}
v___jp_906_:
{
lean_object* v___x_907_; uint8_t v_tag_908_; 
v___x_907_ = lean_box(0);
v_tag_908_ = 0;
struct lean_results_1 _res = {v___x_907_, v_tag_908_};
return _res;
}
v___jp_909_:
{
lean_object* v___x_910_; uint8_t v_tag_911_; 
v___x_910_ = lean_box(0);
v_tag_911_ = 0;
struct lean_results_1 _res = {v___x_910_, v_tag_911_};
return _res;
}
v___jp_912_:
{
lean_object* v___x_913_; uint8_t v_tag_914_; 
v___x_913_ = lean_box(0);
v_tag_914_ = 0;
struct lean_results_1 _res = {v___x_913_, v_tag_914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___boxed(lean_object* v_decl_979_, lean_object* v_k_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_){
_start:
{
lean_object* v_res_988_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral(v_decl_979_, v_k_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_);
v_res_988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_988_, 0, _res.v0);
}
lean_dec(v_a_986_);
lean_dec_ref(v_a_985_);
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
return v_res_988_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_989_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_990_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__0, &l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__0_once, _init_l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__0);
v___x_991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_991_, 0, v___x_990_);
return v___x_991_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_992_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__1, &l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__1_once, _init_l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__1);
v___x_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
lean_ctor_set(v___x_993_, 1, v___x_992_);
return v___x_993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg(lean_object* v_env_994_, lean_object* v___y_995_){
_start:
{
lean_object* v___x_997_; lean_object* v_nextMacroScope_998_; lean_object* v_ngen_999_; lean_object* v_auxDeclNGen_1000_; lean_object* v_traceState_1001_; lean_object* v_recordedDeps_1002_; lean_object* v_messages_1003_; lean_object* v_infoState_1004_; lean_object* v_snapshotTasks_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1016_; 
v___x_997_ = lean_st_ref_take(v___y_995_);
v_nextMacroScope_998_ = lean_ctor_get(v___x_997_, 1);
v_ngen_999_ = lean_ctor_get(v___x_997_, 2);
v_auxDeclNGen_1000_ = lean_ctor_get(v___x_997_, 3);
v_traceState_1001_ = lean_ctor_get(v___x_997_, 4);
v_recordedDeps_1002_ = lean_ctor_get(v___x_997_, 6);
v_messages_1003_ = lean_ctor_get(v___x_997_, 7);
v_infoState_1004_ = lean_ctor_get(v___x_997_, 8);
v_snapshotTasks_1005_ = lean_ctor_get(v___x_997_, 9);
v_isSharedCheck_1016_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1016_ == 0)
{
lean_object* v_unused_1017_; lean_object* v_unused_1018_; 
v_unused_1017_ = lean_ctor_get(v___x_997_, 5);
lean_dec(v_unused_1017_);
v_unused_1018_ = lean_ctor_get(v___x_997_, 0);
lean_dec(v_unused_1018_);
v___x_1007_ = v___x_997_;
v_isShared_1008_ = v_isSharedCheck_1016_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_snapshotTasks_1005_);
lean_inc(v_infoState_1004_);
lean_inc(v_messages_1003_);
lean_inc(v_recordedDeps_1002_);
lean_inc(v_traceState_1001_);
lean_inc(v_auxDeclNGen_1000_);
lean_inc(v_ngen_999_);
lean_inc(v_nextMacroScope_998_);
lean_dec(v___x_997_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1016_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1012_; 
v___x_1009_ = lean_box(0);
v___x_1010_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__2, &l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__2_once, _init_l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___closed__2);
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 5, v___x_1010_);
lean_ctor_set(v___x_1007_, 0, v_env_994_);
v___x_1012_ = v___x_1007_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_env_994_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v_nextMacroScope_998_);
lean_ctor_set(v_reuseFailAlloc_1015_, 2, v_ngen_999_);
lean_ctor_set(v_reuseFailAlloc_1015_, 3, v_auxDeclNGen_1000_);
lean_ctor_set(v_reuseFailAlloc_1015_, 4, v_traceState_1001_);
lean_ctor_set(v_reuseFailAlloc_1015_, 5, v___x_1010_);
lean_ctor_set(v_reuseFailAlloc_1015_, 6, v_recordedDeps_1002_);
lean_ctor_set(v_reuseFailAlloc_1015_, 7, v_messages_1003_);
lean_ctor_set(v_reuseFailAlloc_1015_, 8, v_infoState_1004_);
lean_ctor_set(v_reuseFailAlloc_1015_, 9, v_snapshotTasks_1005_);
v___x_1012_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
lean_object* v___x_1013_; uint8_t v_tag_1014_; 
v___x_1013_ = lean_st_ref_put(v___y_995_, v___x_1012_);
v_tag_1014_ = 0;
struct lean_results_1 _res = {v___x_1009_, v_tag_1014_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg___boxed(lean_object* v_env_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg(v_env_1019_, v___y_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v___y_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1(lean_object* v_env_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
return l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg(v_env_1023_, v___y_1029_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___boxed(lean_object* v_env_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1(v_env_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__0(size_t v_sz_1042_, size_t v_i_1043_, lean_object* v_bs_1044_, uint8_t v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
uint8_t v___x_1052_; 
v___x_1052_ = lean_usize_dec_lt(v_i_1043_, v_sz_1042_);
if (v___x_1052_ == 0)
{
uint8_t v_tag_1053_; 
v_tag_1053_ = 0;
struct lean_results_1 _res = {v_bs_1044_, v_tag_1053_};
return _res;
}
else
{
uint8_t v___x_1054_; lean_object* v_v_1055_; lean_object* v___x_1056_; lean_object* v_bs_x27_1057_; lean_object* v___y_1058_; uint8_t v___y_1059_; 
v___x_1054_ = 0;
v_v_1055_ = lean_array_uget(v_bs_1044_, v_i_1043_);
v___x_1056_ = lean_unsigned_to_nat(0u);
v_bs_x27_1057_ = lean_array_uset(v_bs_1044_, v_i_1043_, v___x_1056_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl(v___x_1054_, v_v_1055_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
v___y_1058_ = _res.v0;
v___y_1059_ = _res.v1;
}
if (v___y_1059_ == 0)
{
size_t v___x_1060_; size_t v___x_1061_; lean_object* v___x_1062_; 
v___x_1060_ = ((size_t)1ULL);
v___x_1061_ = lean_usize_add(v_i_1043_, v___x_1060_);
v___x_1062_ = lean_array_uset(v_bs_x27_1057_, v_i_1043_, v___y_1058_);
v_i_1043_ = v___x_1061_;
v_bs_1044_ = v___x_1062_;
goto _start;
}
else
{
uint8_t v_tag_1065_; 
lean_dec_ref(v_bs_x27_1057_);
v_tag_1065_ = 1;
struct lean_results_1 _res = {v___y_1058_, v_tag_1065_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__0___boxed(lean_object* v_sz_1066_, lean_object* v_i_1067_, lean_object* v_bs_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
size_t v_sz_boxed_1076_; size_t v_i_boxed_1077_; uint8_t v___y_7533__boxed_1078_; lean_object* v_res_1079_; 
v_sz_boxed_1076_ = lean_unbox_usize(v_sz_1066_);
lean_dec(v_sz_1066_);
v_i_boxed_1077_ = lean_unbox_usize(v_i_1067_);
lean_dec(v_i_1067_);
v___y_7533__boxed_1078_ = lean_unbox(v___y_1069_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__0(v_sz_boxed_1076_, v_i_boxed_1077_, v_bs_1068_, v___y_7533__boxed_1078_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
return v_res_1079_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__1(void){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1082_ = lean_box(0);
v___x_1083_ = lean_unsigned_to_nat(16u);
v___x_1084_ = lean_mk_array(v___x_1083_, v___x_1082_);
return v___x_1084_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1085_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__1, &l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__1);
v___x_1086_ = lean_unsigned_to_nat(0u);
v___x_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1086_);
lean_ctor_set(v___x_1087_, 1, v___x_1085_);
return v___x_1087_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__3(void){
_start:
{
lean_object* v___x_1088_; 
v___x_1088_ = l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
return v___x_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(lean_object* v_decl_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_){
_start:
{
lean_object* v_type_1105_; lean_object* v_value_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___y_1109_; uint8_t v___y_1110_; 
v_type_1105_ = lean_ctor_get(v_decl_1097_, 2);
lean_inc_ref(v_type_1105_);
v_value_1106_ = lean_ctor_get(v_decl_1097_, 3);
v___x_1107_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__0));
v___x_1108_ = lean_st_mk_ref(v___x_1107_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_extractLetValue(v_value_1106_, v___x_1108_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
if (v___y_1110_ == 0)
{
lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; uint8_t v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; size_t v_sz_1120_; size_t v___x_1121_; lean_object* v___y_1122_; uint8_t v___y_1123_; 
lean_dec(v___y_1109_);
v___x_1111_ = lean_st_ref_get(v___x_1108_);
lean_dec(v___x_1108_);
v___x_1112_ = l_Array_reverse___redArg(v___x_1111_);
v___x_1113_ = 0;
v___x_1114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1114_, 0, v_decl_1097_);
v___x_1115_ = lean_array_push(v___x_1112_, v___x_1114_);
v___x_1116_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2, &l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2);
v___x_1117_ = 0;
v___x_1118_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__3, &l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__3);
v___x_1119_ = lean_st_mk_ref(v___x_1116_);
v_sz_1120_ = lean_array_size(v___x_1115_);
v___x_1121_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__0(v_sz_1120_, v___x_1121_, v___x_1115_, v___x_1117_, v___x_1119_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v_env_1135_; lean_object* v___x_1136_; 
v___x_1124_ = lean_st_ref_get(v___x_1119_);
lean_dec(v___x_1119_);
lean_dec(v___x_1124_);
v___x_1125_ = lean_array_get_size(v___y_1122_);
v___x_1126_ = lean_unsigned_to_nat(1u);
v___x_1127_ = lean_nat_sub(v___x_1125_, v___x_1126_);
v___x_1128_ = lean_array_get_borrowed(v___x_1118_, v___y_1122_, v___x_1127_);
lean_dec(v___x_1127_);
v___x_1129_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v___x_1128_);
v___x_1130_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
v___x_1131_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_1122_, v___x_1130_);
lean_dec(v___y_1122_);
v___x_1132_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__4));
lean_inc_ref(v___x_1131_);
v___x_1133_ = l_Lean_Compiler_LCNF_Code_toExpr(v___x_1113_, v___x_1131_, v___x_1132_);
v___x_1134_ = lean_st_ref_get(v_a_1103_);
v_env_1135_ = lean_ctor_get(v___x_1134_, 0);
lean_inc_ref(v_env_1135_);
lean_dec(v___x_1134_);
v___x_1136_ = l_Lean_getClosedTermName_x3f(v_env_1135_, v___x_1133_);
if (lean_obj_tag(v___x_1136_) == 1)
{
lean_object* v_val_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
lean_dec_ref(v_env_1135_);
lean_dec_ref(v___x_1133_);
lean_dec_ref(v_type_1105_);
v_val_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc(v_val_1137_);
lean_dec_ref_known(v___x_1136_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_1113_, v___x_1131_, v_a_1101_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
lean_dec_ref(v___x_1131_);
if (v___y_1139_ == 0)
{
uint8_t v_tag_1140_; 
lean_dec(v___y_1138_);
v_tag_1140_ = 0;
struct lean_results_1 _res = {v_val_1137_, v_tag_1140_};
return _res;
}
else
{
uint8_t v_tag_1141_; 
lean_dec(v_val_1137_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1141_};
return _res;
}
}
else
{
lean_object* v___x_1142_; lean_object* v_baseName_1143_; lean_object* v_decls_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___y_1150_; uint8_t v___y_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; 
lean_dec(v___x_1136_);
v___x_1142_ = lean_st_ref_get(v_a_1099_);
v_baseName_1143_ = lean_ctor_get(v_a_1098_, 0);
v_decls_1144_ = lean_ctor_get(v___x_1142_, 0);
lean_inc_ref(v_decls_1144_);
lean_dec(v___x_1142_);
v___x_1145_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__6));
v___x_1146_ = lean_array_get_size(v_decls_1144_);
lean_dec_ref(v_decls_1144_);
v___x_1147_ = lean_name_append_index_after(v___x_1145_, v___x_1146_);
lean_inc(v_baseName_1143_);
v___x_1148_ = l_Lean_Name_append(v_baseName_1143_, v___x_1147_);
lean_inc_n(v___x_1148_, 2);
v___x_1149_ = l_Lean_cacheClosedTermName(v_env_1135_, v___x_1133_, v___x_1148_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction_spec__1___redArg(v___x_1149_, v_a_1103_);
v___y_1150_ = _res.v0;
v___y_1151_ = _res.v1;
}
lean_dec(v___y_1150_);
v___x_1152_ = lean_box(0);
v___x_1153_ = 1;
v___x_1154_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1154_, 0, v___x_1148_);
lean_ctor_set(v___x_1154_, 1, v___x_1152_);
lean_ctor_set(v___x_1154_, 2, v_type_1105_);
lean_ctor_set(v___x_1154_, 3, v___x_1132_);
lean_ctor_set_uint8(v___x_1154_, sizeof(void*)*4, v___x_1153_);
v___x_1155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1131_);
v___x_1156_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__7));
v___x_1157_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1157_, 0, v___x_1154_);
lean_ctor_set(v___x_1157_, 1, v___x_1155_);
lean_ctor_set(v___x_1157_, 2, v___x_1156_);
lean_ctor_set_uint8(v___x_1157_, sizeof(void*)*3, v___x_1117_);
lean_inc_ref(v___x_1157_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveMono___redArg(v___x_1157_, v_a_1103_);
v___y_1158_ = _res.v0;
v___y_1159_ = _res.v1;
}
if (v___y_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v_decls_1161_; lean_object* v_fvarDecisionCache_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1172_; 
lean_dec(v___y_1158_);
v___x_1160_ = lean_st_ref_take(v_a_1099_);
v_decls_1161_ = lean_ctor_get(v___x_1160_, 0);
v_fvarDecisionCache_1162_ = lean_ctor_get(v___x_1160_, 1);
v_isSharedCheck_1172_ = !lean_is_exclusive(v___x_1160_);
if (v_isSharedCheck_1172_ == 0)
{
v___x_1164_ = v___x_1160_;
v_isShared_1165_ = v_isSharedCheck_1172_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_fvarDecisionCache_1162_);
lean_inc(v_decls_1161_);
lean_dec(v___x_1160_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1172_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v___x_1166_; lean_object* v___x_1168_; 
v___x_1166_ = lean_array_push(v_decls_1161_, v___x_1157_);
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 0, v___x_1166_);
v___x_1168_ = v___x_1164_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1171_, 1, v_fvarDecisionCache_1162_);
v___x_1168_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
lean_object* v___x_1169_; uint8_t v_tag_1170_; 
v___x_1169_ = lean_st_ref_put(v_a_1099_, v___x_1168_);
v_tag_1170_ = 0;
struct lean_results_1 _res = {v___x_1148_, v_tag_1170_};
return _res;
}
}
}
else
{
uint8_t v_tag_1173_; 
lean_dec_ref_known(v___x_1157_, 3);
lean_dec(v___x_1148_);
v_tag_1173_ = 1;
struct lean_results_1 _res = {v___y_1158_, v_tag_1173_};
return _res;
}
}
}
else
{
uint8_t v_tag_1174_; 
lean_dec(v___x_1119_);
lean_dec_ref(v_type_1105_);
v_tag_1174_ = 1;
struct lean_results_1 _res = {v___y_1122_, v_tag_1174_};
return _res;
}
}
else
{
uint8_t v_tag_1175_; 
lean_dec(v___x_1108_);
lean_dec_ref(v_type_1105_);
lean_dec_ref(v_decl_1097_);
v_tag_1175_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1175_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___boxed(lean_object* v_decl_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_){
_start:
{
lean_object* v_res_1184_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(v_decl_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_);
v_res_1184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1184_, 0, _res.v0);
}
lean_dec(v_a_1182_);
lean_dec_ref(v_a_1181_);
lean_dec(v_a_1180_);
lean_dec_ref(v_a_1179_);
lean_dec(v_a_1178_);
lean_dec_ref(v_a_1177_);
return v_res_1184_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0(lean_object* v_msg_1186_){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0___closed__0, &l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0___closed__0);
v___x_1188_ = lean_panic_fn_borrowed(v___x_1187_, v_msg_1186_);
return v___x_1188_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__3(void){
_start:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1192_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__2));
v___x_1193_ = lean_unsigned_to_nat(9u);
v___x_1194_ = lean_unsigned_to_nat(675u);
v___x_1195_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__1));
v___x_1196_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__0));
v___x_1197_ = l_mkPanicMessageWithDecl(v___x_1196_, v___x_1195_, v___x_1194_, v___x_1193_, v___x_1192_);
return v___x_1197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_visitCode(lean_object* v_code_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_){
_start:
{
lean_object* v_decl_1209_; lean_object* v_k_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; 
switch(lean_ptr_tag(v_code_1200_))
{
case 0:
{
lean_object* v_decl_1289_; lean_object* v_k_1290_; lean_object* v_value_1291_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1298_; 
v_decl_1289_ = lean_ctor_get(v_code_1200_, 0);
v_k_1290_ = lean_ctor_get(v_code_1200_, 1);
v_value_1291_ = lean_ctor_get(v_decl_1289_, 3);
lean_inc(v_value_1291_);
if (lean_obj_tag(v_value_1291_) == 3)
{
lean_object* v_declName_1417_; 
v_declName_1417_ = lean_ctor_get(v_value_1291_, 0);
if (lean_obj_tag(v_declName_1417_) == 1)
{
lean_object* v_pre_1418_; 
v_pre_1418_ = lean_ctor_get(v_declName_1417_, 0);
if (lean_obj_tag(v_pre_1418_) == 1)
{
lean_object* v_pre_1419_; 
v_pre_1419_ = lean_ctor_get(v_pre_1418_, 0);
if (lean_obj_tag(v_pre_1419_) == 0)
{
lean_object* v_args_1420_; lean_object* v_str_1421_; lean_object* v_str_1422_; lean_object* v___x_1423_; uint8_t v___x_1424_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v___y_1431_; lean_object* v_sizeId_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; 
v_args_1420_ = lean_ctor_get(v_value_1291_, 2);
v_str_1421_ = lean_ctor_get(v_declName_1417_, 1);
v_str_1422_ = lean_ctor_get(v_pre_1418_, 1);
v___x_1423_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral_identifyChain___closed__0));
v___x_1424_ = lean_string_dec_eq(v_str_1422_, v___x_1423_);
if (v___x_1424_ == 0)
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
else
{
lean_object* v___x_1651_; uint8_t v___x_1652_; 
v___x_1651_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__0));
v___x_1652_ = lean_string_dec_eq(v_str_1421_, v___x_1651_);
if (v___x_1652_ == 0)
{
lean_object* v___x_1653_; uint8_t v___x_1654_; 
v___x_1653_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral___closed__1));
v___x_1654_ = lean_string_dec_eq(v_str_1421_, v___x_1653_);
if (v___x_1654_ == 0)
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
else
{
lean_object* v___x_1655_; lean_object* v___x_1656_; uint8_t v___x_1657_; 
v___x_1655_ = lean_array_get_size(v_args_1420_);
v___x_1656_ = lean_unsigned_to_nat(2u);
v___x_1657_ = lean_nat_dec_eq(v___x_1655_, v___x_1656_);
if (v___x_1657_ == 0)
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
else
{
lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1658_ = lean_unsigned_to_nat(1u);
v___x_1659_ = lean_array_fget_borrowed(v_args_1420_, v___x_1658_);
if (lean_obj_tag(v___x_1659_) == 1)
{
lean_object* v_fvarId_1660_; 
v_fvarId_1660_ = lean_ctor_get(v___x_1659_, 0);
lean_inc(v_fvarId_1660_);
v_sizeId_1559_ = v_fvarId_1660_;
v___y_1560_ = v_a_1201_;
v___y_1561_ = v_a_1202_;
v___y_1562_ = v_a_1203_;
v___y_1563_ = v_a_1204_;
v___y_1564_ = v_a_1205_;
v___y_1565_ = v_a_1206_;
goto v___jp_1558_;
}
else
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
}
}
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1662_; uint8_t v___x_1663_; 
v___x_1661_ = lean_array_get_size(v_args_1420_);
v___x_1662_ = lean_unsigned_to_nat(2u);
v___x_1663_ = lean_nat_dec_eq(v___x_1661_, v___x_1662_);
if (v___x_1663_ == 0)
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
else
{
lean_object* v___x_1664_; lean_object* v___x_1665_; 
v___x_1664_ = lean_unsigned_to_nat(1u);
v___x_1665_ = lean_array_fget_borrowed(v_args_1420_, v___x_1664_);
if (lean_obj_tag(v___x_1665_) == 1)
{
lean_object* v_fvarId_1666_; 
v_fvarId_1666_ = lean_ctor_get(v___x_1665_, 0);
lean_inc(v_fvarId_1666_);
v_sizeId_1559_ = v_fvarId_1666_;
v___y_1560_ = v_a_1201_;
v___y_1561_ = v_a_1202_;
v___y_1562_ = v_a_1203_;
v___y_1563_ = v_a_1204_;
v___y_1564_ = v_a_1205_;
v___y_1565_ = v_a_1206_;
goto v___jp_1558_;
}
else
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
}
}
}
v___jp_1425_:
{
lean_object* v___y_1432_; uint8_t v___y_1433_; 
lean_inc_ref(v_k_1290_);
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral(v_decl_1289_, v_k_1290_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1432_ = _res.v0;
v___y_1433_ = _res.v1;
}
if (v___y_1433_ == 0)
{
if (lean_obj_tag(v___y_1432_) == 1)
{
lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1481_; 
v_isSharedCheck_1481_ = !lean_is_exclusive(v_value_1291_);
if (v_isSharedCheck_1481_ == 0)
{
lean_object* v_unused_1482_; lean_object* v_unused_1483_; lean_object* v_unused_1484_; 
v_unused_1482_ = lean_ctor_get(v_value_1291_, 2);
lean_dec(v_unused_1482_);
v_unused_1483_ = lean_ctor_get(v_value_1291_, 1);
lean_dec(v_unused_1483_);
v_unused_1484_ = lean_ctor_get(v_value_1291_, 0);
lean_dec(v_unused_1484_);
v___x_1435_ = v_value_1291_;
v_isShared_1436_ = v_isSharedCheck_1481_;
goto v_resetjp_1434_;
}
else
{
lean_dec(v_value_1291_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1481_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v_val_1437_; lean_object* v_fst_1438_; lean_object* v_snd_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; 
v_val_1437_ = lean_ctor_get(v___y_1432_, 0);
lean_inc(v_val_1437_);
lean_dec_ref_known(v___y_1432_, 1);
v_fst_1438_ = lean_ctor_get(v_val_1437_, 0);
lean_inc_n(v_fst_1438_, 2);
v_snd_1439_ = lean_ctor_get(v_val_1437_, 1);
lean_inc(v_snd_1439_);
lean_dec(v_val_1437_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(v_fst_1438_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
if (v___y_1441_ == 0)
{
uint8_t v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1446_; 
v___x_1442_ = 0;
v___x_1443_ = lean_box(0);
v___x_1444_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4));
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 2, v___x_1444_);
lean_ctor_set(v___x_1435_, 1, v___x_1443_);
lean_ctor_set(v___x_1435_, 0, v___y_1440_);
v___x_1446_ = v___x_1435_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___y_1440_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v___x_1443_);
lean_ctor_set(v_reuseFailAlloc_1479_, 2, v___x_1444_);
v___x_1446_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
lean_object* v___y_1447_; uint8_t v___y_1448_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1442_, v_fst_1438_, v___x_1446_, v___y_1429_);
v___y_1447_ = _res.v0;
v___y_1448_ = _res.v1;
}
if (v___y_1448_ == 0)
{
lean_object* v___y_1449_; uint8_t v___y_1450_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_snd_1439_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1449_ = _res.v0;
v___y_1450_ = _res.v1;
}
if (v___y_1450_ == 0)
{
size_t v___x_1451_; size_t v___x_1452_; uint8_t v___x_1453_; 
v___x_1451_ = lean_ptr_addr(v_k_1290_);
v___x_1452_ = lean_ptr_addr(v___y_1449_);
v___x_1453_ = lean_usize_dec_eq(v___x_1451_, v___x_1452_);
if (v___x_1453_ == 0)
{
lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1461_; 
v_isSharedCheck_1461_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1461_ == 0)
{
lean_object* v_unused_1462_; lean_object* v_unused_1463_; 
v_unused_1462_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1462_);
v_unused_1463_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1463_);
v___x_1455_ = v_code_1200_;
v_isShared_1456_ = v_isSharedCheck_1461_;
goto v_resetjp_1454_;
}
else
{
lean_dec(v_code_1200_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1461_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v___x_1458_; 
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 1, v___y_1449_);
lean_ctor_set(v___x_1455_, 0, v___y_1447_);
v___x_1458_ = v___x_1455_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v___y_1447_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v___y_1449_);
v___x_1458_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
uint8_t v_tag_1459_; 
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1459_};
return _res;
}
}
}
else
{
size_t v___x_1464_; size_t v___x_1465_; uint8_t v___x_1466_; 
v___x_1464_ = lean_ptr_addr(v_decl_1289_);
v___x_1465_ = lean_ptr_addr(v___y_1447_);
v___x_1466_ = lean_usize_dec_eq(v___x_1464_, v___x_1465_);
if (v___x_1466_ == 0)
{
lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1474_; 
v_isSharedCheck_1474_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1474_ == 0)
{
lean_object* v_unused_1475_; lean_object* v_unused_1476_; 
v_unused_1475_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1475_);
v_unused_1476_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1476_);
v___x_1468_ = v_code_1200_;
v_isShared_1469_ = v_isSharedCheck_1474_;
goto v_resetjp_1467_;
}
else
{
lean_dec(v_code_1200_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1474_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1471_; 
if (v_isShared_1469_ == 0)
{
lean_ctor_set(v___x_1468_, 1, v___y_1449_);
lean_ctor_set(v___x_1468_, 0, v___y_1447_);
v___x_1471_ = v___x_1468_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v___y_1447_);
lean_ctor_set(v_reuseFailAlloc_1473_, 1, v___y_1449_);
v___x_1471_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
uint8_t v_tag_1472_; 
v_tag_1472_ = 0;
struct lean_results_1 _res = {v___x_1471_, v_tag_1472_};
return _res;
}
}
}
else
{
uint8_t v_tag_1477_; 
lean_dec(v___y_1449_);
lean_dec(v___y_1447_);
v_tag_1477_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1477_};
return _res;
}
}
}
else
{
lean_dec(v___y_1447_);
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1449_, v___y_1450_};
return _res;
}
}
else
{
uint8_t v_tag_1478_; 
lean_dec(v_snd_1439_);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1478_ = 1;
struct lean_results_1 _res = {v___y_1447_, v_tag_1478_};
return _res;
}
}
}
else
{
uint8_t v_tag_1480_; 
lean_dec(v_snd_1439_);
lean_dec(v_fst_1438_);
lean_del_object(v___x_1435_);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1480_ = 1;
struct lean_results_1 _res = {v___y_1440_, v_tag_1480_};
return _res;
}
}
}
else
{
lean_object* v___y_1485_; uint8_t v___y_1486_; 
lean_dec(v___y_1432_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue(v___x_1424_, v_value_1291_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
uint8_t v___x_1487_; 
v___x_1487_ = lean_unbox(v___y_1485_);
lean_dec(v___y_1485_);
if (v___x_1487_ == 0)
{
lean_object* v___y_1488_; uint8_t v___y_1489_; 
lean_inc_ref(v_k_1290_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_k_1290_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
if (v___y_1489_ == 0)
{
size_t v___x_1490_; size_t v___x_1491_; uint8_t v___x_1492_; 
v___x_1490_ = lean_ptr_addr(v_k_1290_);
v___x_1491_ = lean_ptr_addr(v___y_1488_);
v___x_1492_ = lean_usize_dec_eq(v___x_1490_, v___x_1491_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1500_; 
lean_inc_ref(v_decl_1289_);
v_isSharedCheck_1500_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1500_ == 0)
{
lean_object* v_unused_1501_; lean_object* v_unused_1502_; 
v_unused_1501_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1501_);
v_unused_1502_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1502_);
v___x_1494_ = v_code_1200_;
v_isShared_1495_ = v_isSharedCheck_1500_;
goto v_resetjp_1493_;
}
else
{
lean_dec(v_code_1200_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1500_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1497_; 
if (v_isShared_1495_ == 0)
{
lean_ctor_set(v___x_1494_, 1, v___y_1488_);
v___x_1497_ = v___x_1494_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_decl_1289_);
lean_ctor_set(v_reuseFailAlloc_1499_, 1, v___y_1488_);
v___x_1497_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
uint8_t v_tag_1498_; 
v_tag_1498_ = 0;
struct lean_results_1 _res = {v___x_1497_, v_tag_1498_};
return _res;
}
}
}
else
{
size_t v___x_1503_; size_t v___x_1504_; uint8_t v___x_1505_; 
v___x_1503_ = lean_ptr_addr(v_decl_1289_);
v___x_1504_ = lean_ptr_addr(v_decl_1289_);
v___x_1505_ = lean_usize_dec_eq(v___x_1503_, v___x_1504_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1513_; 
lean_inc_ref(v_decl_1289_);
v_isSharedCheck_1513_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1513_ == 0)
{
lean_object* v_unused_1514_; lean_object* v_unused_1515_; 
v_unused_1514_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1514_);
v_unused_1515_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1515_);
v___x_1507_ = v_code_1200_;
v_isShared_1508_ = v_isSharedCheck_1513_;
goto v_resetjp_1506_;
}
else
{
lean_dec(v_code_1200_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1513_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v___x_1510_; 
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 1, v___y_1488_);
v___x_1510_ = v___x_1507_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1512_; 
v_reuseFailAlloc_1512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1512_, 0, v_decl_1289_);
lean_ctor_set(v_reuseFailAlloc_1512_, 1, v___y_1488_);
v___x_1510_ = v_reuseFailAlloc_1512_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
uint8_t v_tag_1511_; 
v_tag_1511_ = 0;
struct lean_results_1 _res = {v___x_1510_, v_tag_1511_};
return _res;
}
}
}
else
{
uint8_t v_tag_1516_; 
lean_dec(v___y_1488_);
v_tag_1516_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1516_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1488_, v___y_1489_};
return _res;
}
}
else
{
lean_object* v___y_1517_; uint8_t v___y_1518_; 
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(v_decl_1289_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
uint8_t v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___y_1523_; uint8_t v___y_1524_; 
v___x_1519_ = 0;
v___x_1520_ = lean_box(0);
v___x_1521_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4));
v___x_1522_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1522_, 0, v___y_1517_);
lean_ctor_set(v___x_1522_, 1, v___x_1520_);
lean_ctor_set(v___x_1522_, 2, v___x_1521_);
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1519_, v_decl_1289_, v___x_1522_, v___y_1429_);
v___y_1523_ = _res.v0;
v___y_1524_ = _res.v1;
}
if (v___y_1524_ == 0)
{
lean_object* v___y_1525_; uint8_t v___y_1526_; 
lean_inc_ref(v_k_1290_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_k_1290_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1525_ = _res.v0;
v___y_1526_ = _res.v1;
}
if (v___y_1526_ == 0)
{
size_t v___x_1527_; size_t v___x_1528_; uint8_t v___x_1529_; 
v___x_1527_ = lean_ptr_addr(v_k_1290_);
v___x_1528_ = lean_ptr_addr(v___y_1525_);
v___x_1529_ = lean_usize_dec_eq(v___x_1527_, v___x_1528_);
if (v___x_1529_ == 0)
{
lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1537_; 
v_isSharedCheck_1537_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1537_ == 0)
{
lean_object* v_unused_1538_; lean_object* v_unused_1539_; 
v_unused_1538_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1538_);
v_unused_1539_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1539_);
v___x_1531_ = v_code_1200_;
v_isShared_1532_ = v_isSharedCheck_1537_;
goto v_resetjp_1530_;
}
else
{
lean_dec(v_code_1200_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1537_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1534_; 
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 1, v___y_1525_);
lean_ctor_set(v___x_1531_, 0, v___y_1523_);
v___x_1534_ = v___x_1531_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v___y_1523_);
lean_ctor_set(v_reuseFailAlloc_1536_, 1, v___y_1525_);
v___x_1534_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
uint8_t v_tag_1535_; 
v_tag_1535_ = 0;
struct lean_results_1 _res = {v___x_1534_, v_tag_1535_};
return _res;
}
}
}
else
{
size_t v___x_1540_; size_t v___x_1541_; uint8_t v___x_1542_; 
v___x_1540_ = lean_ptr_addr(v_decl_1289_);
v___x_1541_ = lean_ptr_addr(v___y_1523_);
v___x_1542_ = lean_usize_dec_eq(v___x_1540_, v___x_1541_);
if (v___x_1542_ == 0)
{
lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1550_; 
v_isSharedCheck_1550_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1550_ == 0)
{
lean_object* v_unused_1551_; lean_object* v_unused_1552_; 
v_unused_1551_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1551_);
v_unused_1552_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1552_);
v___x_1544_ = v_code_1200_;
v_isShared_1545_ = v_isSharedCheck_1550_;
goto v_resetjp_1543_;
}
else
{
lean_dec(v_code_1200_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1550_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1547_; 
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 1, v___y_1525_);
lean_ctor_set(v___x_1544_, 0, v___y_1523_);
v___x_1547_ = v___x_1544_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___y_1523_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v___y_1525_);
v___x_1547_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
uint8_t v_tag_1548_; 
v_tag_1548_ = 0;
struct lean_results_1 _res = {v___x_1547_, v_tag_1548_};
return _res;
}
}
}
else
{
uint8_t v_tag_1553_; 
lean_dec(v___y_1525_);
lean_dec(v___y_1523_);
v_tag_1553_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1553_};
return _res;
}
}
}
else
{
lean_dec(v___y_1523_);
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1525_, v___y_1526_};
return _res;
}
}
else
{
uint8_t v_tag_1554_; 
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1554_ = 1;
struct lean_results_1 _res = {v___y_1523_, v_tag_1554_};
return _res;
}
}
else
{
uint8_t v_tag_1555_; 
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1555_ = 1;
struct lean_results_1 _res = {v___y_1517_, v_tag_1555_};
return _res;
}
}
}
else
{
uint8_t v_tag_1556_; 
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1556_ = 1;
struct lean_results_1 _res = {v___y_1485_, v_tag_1556_};
return _res;
}
}
}
else
{
uint8_t v_tag_1557_; 
lean_dec_ref_known(v_value_1291_, 3);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1557_ = 1;
struct lean_results_1 _res = {v___y_1432_, v_tag_1557_};
return _res;
}
}
v___jp_1558_:
{
uint8_t v___x_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; 
v___x_1566_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_1566_, v_sizeId_1559_, v___y_1563_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
lean_dec(v_sizeId_1559_);
if (v___y_1568_ == 0)
{
if (lean_obj_tag(v___y_1567_) == 1)
{
lean_object* v_val_1569_; 
v_val_1569_ = lean_ctor_get(v___y_1567_, 0);
lean_inc(v_val_1569_);
lean_dec_ref_known(v___y_1567_, 1);
if (lean_obj_tag(v_val_1569_) == 0)
{
lean_object* v_value_1570_; 
v_value_1570_ = lean_ctor_get(v_val_1569_, 0);
lean_inc_ref(v_value_1570_);
lean_dec_ref_known(v_val_1569_, 1);
if (lean_ptr_tag(v_value_1570_) == 0)
{
lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1646_; 
v_isSharedCheck_1646_ = !lean_is_exclusive(v_value_1291_);
if (v_isSharedCheck_1646_ == 0)
{
lean_object* v_unused_1647_; lean_object* v_unused_1648_; lean_object* v_unused_1649_; 
v_unused_1647_ = lean_ctor_get(v_value_1291_, 2);
lean_dec(v_unused_1647_);
v_unused_1648_ = lean_ctor_get(v_value_1291_, 1);
lean_dec(v_unused_1648_);
v_unused_1649_ = lean_ctor_get(v_value_1291_, 0);
lean_dec(v_unused_1649_);
v___x_1572_ = v_value_1291_;
v_isShared_1573_ = v_isSharedCheck_1646_;
goto v_resetjp_1571_;
}
else
{
lean_dec(v_value_1291_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1646_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v_val_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v_val_1574_ = lean_ctor_get(v_value_1570_, 0);
lean_inc(v_val_1574_);
lean_dec_ref_known(v_value_1570_, 1);
v___x_1575_ = lean_unsigned_to_nat(0u);
v___x_1576_ = lean_nat_dec_eq(v_val_1574_, v___x_1575_);
lean_dec(v_val_1574_);
if (v___x_1576_ == 0)
{
lean_object* v___y_1577_; uint8_t v___y_1578_; 
lean_del_object(v___x_1572_);
lean_inc_ref(v_k_1290_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_k_1290_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1577_ = _res.v0;
v___y_1578_ = _res.v1;
}
if (v___y_1578_ == 0)
{
size_t v___x_1579_; size_t v___x_1580_; uint8_t v___x_1581_; 
v___x_1579_ = lean_ptr_addr(v_k_1290_);
v___x_1580_ = lean_ptr_addr(v___y_1577_);
v___x_1581_ = lean_usize_dec_eq(v___x_1579_, v___x_1580_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1589_; 
lean_inc_ref(v_decl_1289_);
v_isSharedCheck_1589_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1589_ == 0)
{
lean_object* v_unused_1590_; lean_object* v_unused_1591_; 
v_unused_1590_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1590_);
v_unused_1591_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1591_);
v___x_1583_ = v_code_1200_;
v_isShared_1584_ = v_isSharedCheck_1589_;
goto v_resetjp_1582_;
}
else
{
lean_dec(v_code_1200_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1589_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v___x_1586_; 
if (v_isShared_1584_ == 0)
{
lean_ctor_set(v___x_1583_, 1, v___y_1577_);
v___x_1586_ = v___x_1583_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v_decl_1289_);
lean_ctor_set(v_reuseFailAlloc_1588_, 1, v___y_1577_);
v___x_1586_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
uint8_t v_tag_1587_; 
v_tag_1587_ = 0;
struct lean_results_1 _res = {v___x_1586_, v_tag_1587_};
return _res;
}
}
}
else
{
size_t v___x_1592_; size_t v___x_1593_; uint8_t v___x_1594_; 
v___x_1592_ = lean_ptr_addr(v_decl_1289_);
v___x_1593_ = lean_ptr_addr(v_decl_1289_);
v___x_1594_ = lean_usize_dec_eq(v___x_1592_, v___x_1593_);
if (v___x_1594_ == 0)
{
lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1602_; 
lean_inc_ref(v_decl_1289_);
v_isSharedCheck_1602_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1602_ == 0)
{
lean_object* v_unused_1603_; lean_object* v_unused_1604_; 
v_unused_1603_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1603_);
v_unused_1604_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1604_);
v___x_1596_ = v_code_1200_;
v_isShared_1597_ = v_isSharedCheck_1602_;
goto v_resetjp_1595_;
}
else
{
lean_dec(v_code_1200_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1602_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1599_; 
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 1, v___y_1577_);
v___x_1599_ = v___x_1596_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_decl_1289_);
lean_ctor_set(v_reuseFailAlloc_1601_, 1, v___y_1577_);
v___x_1599_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
uint8_t v_tag_1600_; 
v_tag_1600_ = 0;
struct lean_results_1 _res = {v___x_1599_, v_tag_1600_};
return _res;
}
}
}
else
{
uint8_t v_tag_1605_; 
lean_dec(v___y_1577_);
v_tag_1605_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1605_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1577_, v___y_1578_};
return _res;
}
}
else
{
lean_object* v___y_1606_; uint8_t v___y_1607_; 
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(v_decl_1289_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1606_ = _res.v0;
v___y_1607_ = _res.v1;
}
if (v___y_1607_ == 0)
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1611_; 
v___x_1608_ = lean_box(0);
v___x_1609_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4));
if (v_isShared_1573_ == 0)
{
lean_ctor_set(v___x_1572_, 2, v___x_1609_);
lean_ctor_set(v___x_1572_, 1, v___x_1608_);
lean_ctor_set(v___x_1572_, 0, v___y_1606_);
v___x_1611_ = v___x_1572_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___y_1606_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v___x_1608_);
lean_ctor_set(v_reuseFailAlloc_1644_, 2, v___x_1609_);
v___x_1611_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
lean_object* v___y_1612_; uint8_t v___y_1613_; 
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1566_, v_decl_1289_, v___x_1611_, v___y_1563_);
v___y_1612_ = _res.v0;
v___y_1613_ = _res.v1;
}
if (v___y_1613_ == 0)
{
lean_object* v___y_1614_; uint8_t v___y_1615_; 
lean_inc_ref(v_k_1290_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_k_1290_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1614_ = _res.v0;
v___y_1615_ = _res.v1;
}
if (v___y_1615_ == 0)
{
size_t v___x_1616_; size_t v___x_1617_; uint8_t v___x_1618_; 
v___x_1616_ = lean_ptr_addr(v_k_1290_);
v___x_1617_ = lean_ptr_addr(v___y_1614_);
v___x_1618_ = lean_usize_dec_eq(v___x_1616_, v___x_1617_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1626_; 
v_isSharedCheck_1626_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1626_ == 0)
{
lean_object* v_unused_1627_; lean_object* v_unused_1628_; 
v_unused_1627_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1627_);
v_unused_1628_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1628_);
v___x_1620_ = v_code_1200_;
v_isShared_1621_ = v_isSharedCheck_1626_;
goto v_resetjp_1619_;
}
else
{
lean_dec(v_code_1200_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1626_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1623_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 1, v___y_1614_);
lean_ctor_set(v___x_1620_, 0, v___y_1612_);
v___x_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___y_1612_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v___y_1614_);
v___x_1623_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
uint8_t v_tag_1624_; 
v_tag_1624_ = 0;
struct lean_results_1 _res = {v___x_1623_, v_tag_1624_};
return _res;
}
}
}
else
{
size_t v___x_1629_; size_t v___x_1630_; uint8_t v___x_1631_; 
v___x_1629_ = lean_ptr_addr(v_decl_1289_);
v___x_1630_ = lean_ptr_addr(v___y_1612_);
v___x_1631_ = lean_usize_dec_eq(v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1639_; 
v_isSharedCheck_1639_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; lean_object* v_unused_1641_; 
v_unused_1640_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1641_);
v___x_1633_ = v_code_1200_;
v_isShared_1634_ = v_isSharedCheck_1639_;
goto v_resetjp_1632_;
}
else
{
lean_dec(v_code_1200_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1639_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 1, v___y_1614_);
lean_ctor_set(v___x_1633_, 0, v___y_1612_);
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v___y_1612_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v___y_1614_);
v___x_1636_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
uint8_t v_tag_1637_; 
v_tag_1637_ = 0;
struct lean_results_1 _res = {v___x_1636_, v_tag_1637_};
return _res;
}
}
}
else
{
uint8_t v_tag_1642_; 
lean_dec(v___y_1614_);
lean_dec(v___y_1612_);
v_tag_1642_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1642_};
return _res;
}
}
}
else
{
lean_dec(v___y_1612_);
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1614_, v___y_1615_};
return _res;
}
}
else
{
uint8_t v_tag_1643_; 
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1643_ = 1;
struct lean_results_1 _res = {v___y_1612_, v_tag_1643_};
return _res;
}
}
}
else
{
uint8_t v_tag_1645_; 
lean_del_object(v___x_1572_);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1645_ = 1;
struct lean_results_1 _res = {v___y_1606_, v_tag_1645_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_value_1570_);
v___y_1426_ = v___y_1560_;
v___y_1427_ = v___y_1561_;
v___y_1428_ = v___y_1562_;
v___y_1429_ = v___y_1563_;
v___y_1430_ = v___y_1564_;
v___y_1431_ = v___y_1565_;
goto v___jp_1425_;
}
}
else
{
lean_dec(v_val_1569_);
v___y_1426_ = v___y_1560_;
v___y_1427_ = v___y_1561_;
v___y_1428_ = v___y_1562_;
v___y_1429_ = v___y_1563_;
v___y_1430_ = v___y_1564_;
v___y_1431_ = v___y_1565_;
goto v___jp_1425_;
}
}
else
{
lean_dec(v___y_1567_);
v___y_1426_ = v___y_1560_;
v___y_1427_ = v___y_1561_;
v___y_1428_ = v___y_1562_;
v___y_1429_ = v___y_1563_;
v___y_1430_ = v___y_1564_;
v___y_1431_ = v___y_1565_;
goto v___jp_1425_;
}
}
else
{
uint8_t v_tag_1650_; 
lean_dec_ref_known(v_value_1291_, 3);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1650_ = 1;
struct lean_results_1 _res = {v___y_1567_, v_tag_1650_};
return _res;
}
}
}
else
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
}
else
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
}
else
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
}
else
{
v___y_1293_ = v_a_1201_;
v___y_1294_ = v_a_1202_;
v___y_1295_ = v_a_1203_;
v___y_1296_ = v_a_1204_;
v___y_1297_ = v_a_1205_;
v___y_1298_ = v_a_1206_;
goto v___jp_1292_;
}
v___jp_1292_:
{
lean_object* v___y_1299_; uint8_t v___y_1300_; 
lean_inc_ref(v_k_1290_);
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_searchArrayLiteral(v_decl_1289_, v_k_1290_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
if (v___y_1300_ == 0)
{
if (lean_obj_tag(v___y_1299_) == 1)
{
lean_object* v_val_1301_; lean_object* v_fst_1302_; lean_object* v_snd_1303_; lean_object* v___y_1304_; uint8_t v___y_1305_; 
lean_dec(v_value_1291_);
v_val_1301_ = lean_ctor_get(v___y_1299_, 0);
lean_inc(v_val_1301_);
lean_dec_ref_known(v___y_1299_, 1);
v_fst_1302_ = lean_ctor_get(v_val_1301_, 0);
lean_inc_n(v_fst_1302_, 2);
v_snd_1303_ = lean_ctor_get(v_val_1301_, 1);
lean_inc(v_snd_1303_);
lean_dec(v_val_1301_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(v_fst_1302_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v___y_1304_ = _res.v0;
v___y_1305_ = _res.v1;
}
if (v___y_1305_ == 0)
{
uint8_t v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
v___x_1306_ = 0;
v___x_1307_ = lean_box(0);
v___x_1308_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4));
v___x_1309_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1309_, 0, v___y_1304_);
lean_ctor_set(v___x_1309_, 1, v___x_1307_);
lean_ctor_set(v___x_1309_, 2, v___x_1308_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1306_, v_fst_1302_, v___x_1309_, v___y_1296_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_object* v___y_1312_; uint8_t v___y_1313_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_snd_1303_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v___y_1312_ = _res.v0;
v___y_1313_ = _res.v1;
}
if (v___y_1313_ == 0)
{
size_t v___x_1314_; size_t v___x_1315_; uint8_t v___x_1316_; 
v___x_1314_ = lean_ptr_addr(v_k_1290_);
v___x_1315_ = lean_ptr_addr(v___y_1312_);
v___x_1316_ = lean_usize_dec_eq(v___x_1314_, v___x_1315_);
if (v___x_1316_ == 0)
{
lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1324_; 
v_isSharedCheck_1324_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1324_ == 0)
{
lean_object* v_unused_1325_; lean_object* v_unused_1326_; 
v_unused_1325_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1325_);
v_unused_1326_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1326_);
v___x_1318_ = v_code_1200_;
v_isShared_1319_ = v_isSharedCheck_1324_;
goto v_resetjp_1317_;
}
else
{
lean_dec(v_code_1200_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1324_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___x_1321_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 1, v___y_1312_);
lean_ctor_set(v___x_1318_, 0, v___y_1310_);
v___x_1321_ = v___x_1318_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___y_1310_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v___y_1312_);
v___x_1321_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
uint8_t v_tag_1322_; 
v_tag_1322_ = 0;
struct lean_results_1 _res = {v___x_1321_, v_tag_1322_};
return _res;
}
}
}
else
{
size_t v___x_1327_; size_t v___x_1328_; uint8_t v___x_1329_; 
v___x_1327_ = lean_ptr_addr(v_decl_1289_);
v___x_1328_ = lean_ptr_addr(v___y_1310_);
v___x_1329_ = lean_usize_dec_eq(v___x_1327_, v___x_1328_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1337_; 
v_isSharedCheck_1337_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1337_ == 0)
{
lean_object* v_unused_1338_; lean_object* v_unused_1339_; 
v_unused_1338_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1338_);
v_unused_1339_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1339_);
v___x_1331_ = v_code_1200_;
v_isShared_1332_ = v_isSharedCheck_1337_;
goto v_resetjp_1330_;
}
else
{
lean_dec(v_code_1200_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1337_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1334_; 
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 1, v___y_1312_);
lean_ctor_set(v___x_1331_, 0, v___y_1310_);
v___x_1334_ = v___x_1331_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___y_1310_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v___y_1312_);
v___x_1334_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
uint8_t v_tag_1335_; 
v_tag_1335_ = 0;
struct lean_results_1 _res = {v___x_1334_, v_tag_1335_};
return _res;
}
}
}
else
{
uint8_t v_tag_1340_; 
lean_dec(v___y_1312_);
lean_dec(v___y_1310_);
v_tag_1340_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1340_};
return _res;
}
}
}
else
{
lean_dec(v___y_1310_);
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1312_, v___y_1313_};
return _res;
}
}
else
{
uint8_t v_tag_1341_; 
lean_dec(v_snd_1303_);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1341_ = 1;
struct lean_results_1 _res = {v___y_1310_, v_tag_1341_};
return _res;
}
}
else
{
uint8_t v_tag_1342_; 
lean_dec(v_snd_1303_);
lean_dec(v_fst_1302_);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1342_ = 1;
struct lean_results_1 _res = {v___y_1304_, v_tag_1342_};
return _res;
}
}
else
{
uint8_t v___x_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; 
lean_dec(v___y_1299_);
v___x_1343_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_shouldExtractLetValue(v___x_1343_, v_value_1291_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
uint8_t v___x_1346_; 
v___x_1346_ = lean_unbox(v___y_1344_);
lean_dec(v___y_1344_);
if (v___x_1346_ == 0)
{
lean_object* v___y_1347_; uint8_t v___y_1348_; 
lean_inc_ref(v_k_1290_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_k_1290_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
if (v___y_1348_ == 0)
{
size_t v___x_1349_; size_t v___x_1350_; uint8_t v___x_1351_; 
v___x_1349_ = lean_ptr_addr(v_k_1290_);
v___x_1350_ = lean_ptr_addr(v___y_1347_);
v___x_1351_ = lean_usize_dec_eq(v___x_1349_, v___x_1350_);
if (v___x_1351_ == 0)
{
lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1359_; 
lean_inc_ref(v_decl_1289_);
v_isSharedCheck_1359_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1359_ == 0)
{
lean_object* v_unused_1360_; lean_object* v_unused_1361_; 
v_unused_1360_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1360_);
v_unused_1361_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1361_);
v___x_1353_ = v_code_1200_;
v_isShared_1354_ = v_isSharedCheck_1359_;
goto v_resetjp_1352_;
}
else
{
lean_dec(v_code_1200_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1359_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1356_; 
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 1, v___y_1347_);
v___x_1356_ = v___x_1353_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v_decl_1289_);
lean_ctor_set(v_reuseFailAlloc_1358_, 1, v___y_1347_);
v___x_1356_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
uint8_t v_tag_1357_; 
v_tag_1357_ = 0;
struct lean_results_1 _res = {v___x_1356_, v_tag_1357_};
return _res;
}
}
}
else
{
size_t v___x_1362_; size_t v___x_1363_; uint8_t v___x_1364_; 
v___x_1362_ = lean_ptr_addr(v_decl_1289_);
v___x_1363_ = lean_ptr_addr(v_decl_1289_);
v___x_1364_ = lean_usize_dec_eq(v___x_1362_, v___x_1363_);
if (v___x_1364_ == 0)
{
lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1372_; 
lean_inc_ref(v_decl_1289_);
v_isSharedCheck_1372_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1372_ == 0)
{
lean_object* v_unused_1373_; lean_object* v_unused_1374_; 
v_unused_1373_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1373_);
v_unused_1374_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1374_);
v___x_1366_ = v_code_1200_;
v_isShared_1367_ = v_isSharedCheck_1372_;
goto v_resetjp_1365_;
}
else
{
lean_dec(v_code_1200_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1372_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
lean_object* v___x_1369_; 
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 1, v___y_1347_);
v___x_1369_ = v___x_1366_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v_decl_1289_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v___y_1347_);
v___x_1369_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
uint8_t v_tag_1370_; 
v_tag_1370_ = 0;
struct lean_results_1 _res = {v___x_1369_, v_tag_1370_};
return _res;
}
}
}
else
{
uint8_t v_tag_1375_; 
lean_dec(v___y_1347_);
v_tag_1375_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1375_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1347_, v___y_1348_};
return _res;
}
}
else
{
lean_object* v___y_1376_; uint8_t v___y_1377_; 
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction(v_decl_1289_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v___y_1376_ = _res.v0;
v___y_1377_ = _res.v1;
}
if (v___y_1377_ == 0)
{
uint8_t v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___y_1382_; uint8_t v___y_1383_; 
v___x_1378_ = 0;
v___x_1379_ = lean_box(0);
v___x_1380_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__4));
v___x_1381_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1381_, 0, v___y_1376_);
lean_ctor_set(v___x_1381_, 1, v___x_1379_);
lean_ctor_set(v___x_1381_, 2, v___x_1380_);
lean_inc_ref(v_decl_1289_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1378_, v_decl_1289_, v___x_1381_, v___y_1296_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
if (v___y_1383_ == 0)
{
lean_object* v___y_1384_; uint8_t v___y_1385_; 
lean_inc_ref(v_k_1290_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_k_1290_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v___y_1384_ = _res.v0;
v___y_1385_ = _res.v1;
}
if (v___y_1385_ == 0)
{
size_t v___x_1386_; size_t v___x_1387_; uint8_t v___x_1388_; 
v___x_1386_ = lean_ptr_addr(v_k_1290_);
v___x_1387_ = lean_ptr_addr(v___y_1384_);
v___x_1388_ = lean_usize_dec_eq(v___x_1386_, v___x_1387_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1396_; 
v_isSharedCheck_1396_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1396_ == 0)
{
lean_object* v_unused_1397_; lean_object* v_unused_1398_; 
v_unused_1397_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1397_);
v_unused_1398_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1398_);
v___x_1390_ = v_code_1200_;
v_isShared_1391_ = v_isSharedCheck_1396_;
goto v_resetjp_1389_;
}
else
{
lean_dec(v_code_1200_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1396_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
if (v_isShared_1391_ == 0)
{
lean_ctor_set(v___x_1390_, 1, v___y_1384_);
lean_ctor_set(v___x_1390_, 0, v___y_1382_);
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v___y_1382_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v___y_1384_);
v___x_1393_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
uint8_t v_tag_1394_; 
v_tag_1394_ = 0;
struct lean_results_1 _res = {v___x_1393_, v_tag_1394_};
return _res;
}
}
}
else
{
size_t v___x_1399_; size_t v___x_1400_; uint8_t v___x_1401_; 
v___x_1399_ = lean_ptr_addr(v_decl_1289_);
v___x_1400_ = lean_ptr_addr(v___y_1382_);
v___x_1401_ = lean_usize_dec_eq(v___x_1399_, v___x_1400_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1409_; 
v_isSharedCheck_1409_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1409_ == 0)
{
lean_object* v_unused_1410_; lean_object* v_unused_1411_; 
v_unused_1410_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1410_);
v_unused_1411_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1411_);
v___x_1403_ = v_code_1200_;
v_isShared_1404_ = v_isSharedCheck_1409_;
goto v_resetjp_1402_;
}
else
{
lean_dec(v_code_1200_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1409_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1406_; 
if (v_isShared_1404_ == 0)
{
lean_ctor_set(v___x_1403_, 1, v___y_1384_);
lean_ctor_set(v___x_1403_, 0, v___y_1382_);
v___x_1406_ = v___x_1403_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___y_1382_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v___y_1384_);
v___x_1406_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
uint8_t v_tag_1407_; 
v_tag_1407_ = 0;
struct lean_results_1 _res = {v___x_1406_, v_tag_1407_};
return _res;
}
}
}
else
{
uint8_t v_tag_1412_; 
lean_dec(v___y_1384_);
lean_dec(v___y_1382_);
v_tag_1412_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1412_};
return _res;
}
}
}
else
{
lean_dec(v___y_1382_);
lean_dec_ref_known(v_code_1200_, 2);
struct lean_results_1 _res = {v___y_1384_, v___y_1385_};
return _res;
}
}
else
{
uint8_t v_tag_1413_; 
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1413_ = 1;
struct lean_results_1 _res = {v___y_1382_, v_tag_1413_};
return _res;
}
}
else
{
uint8_t v_tag_1414_; 
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1414_ = 1;
struct lean_results_1 _res = {v___y_1376_, v_tag_1414_};
return _res;
}
}
}
else
{
uint8_t v_tag_1415_; 
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1415_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1415_};
return _res;
}
}
}
else
{
uint8_t v_tag_1416_; 
lean_dec(v_value_1291_);
lean_dec_ref_known(v_code_1200_, 2);
v_tag_1416_ = 1;
struct lean_results_1 _res = {v___y_1299_, v_tag_1416_};
return _res;
}
}
}
case 1:
{
lean_object* v_decl_1667_; lean_object* v_k_1668_; 
v_decl_1667_ = lean_ctor_get(v_code_1200_, 0);
v_k_1668_ = lean_ctor_get(v_code_1200_, 1);
lean_inc_ref(v_k_1668_);
lean_inc_ref(v_decl_1667_);
v_decl_1209_ = v_decl_1667_;
v_k_1210_ = v_k_1668_;
v___y_1211_ = v_a_1201_;
v___y_1212_ = v_a_1202_;
v___y_1213_ = v_a_1203_;
v___y_1214_ = v_a_1204_;
v___y_1215_ = v_a_1205_;
v___y_1216_ = v_a_1206_;
goto v___jp_1208_;
}
case 2:
{
lean_object* v_decl_1669_; lean_object* v_k_1670_; 
v_decl_1669_ = lean_ctor_get(v_code_1200_, 0);
v_k_1670_ = lean_ctor_get(v_code_1200_, 1);
lean_inc_ref(v_k_1670_);
lean_inc_ref(v_decl_1669_);
v_decl_1209_ = v_decl_1669_;
v_k_1210_ = v_k_1670_;
v___y_1211_ = v_a_1201_;
v___y_1212_ = v_a_1202_;
v___y_1213_ = v_a_1203_;
v___y_1214_ = v_a_1204_;
v___y_1215_ = v_a_1205_;
v___y_1216_ = v_a_1206_;
goto v___jp_1208_;
}
case 4:
{
lean_object* v_cases_1671_; lean_object* v_typeName_1672_; lean_object* v_resultType_1673_; lean_object* v_discr_1674_; lean_object* v_alts_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1699_; 
v_cases_1671_ = lean_ctor_get(v_code_1200_, 0);
lean_inc_ref(v_cases_1671_);
v_typeName_1672_ = lean_ctor_get(v_cases_1671_, 0);
v_resultType_1673_ = lean_ctor_get(v_cases_1671_, 1);
v_discr_1674_ = lean_ctor_get(v_cases_1671_, 2);
v_alts_1675_ = lean_ctor_get(v_cases_1671_, 3);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_cases_1671_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1677_ = v_cases_1671_;
v_isShared_1678_ = v_isSharedCheck_1699_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_alts_1675_);
lean_inc(v_discr_1674_);
lean_inc(v_resultType_1673_);
lean_inc(v_typeName_1672_);
lean_dec(v_cases_1671_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1699_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1679_; lean_object* v___y_1680_; uint8_t v___y_1681_; 
v___x_1679_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1675_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__1(v___x_1679_, v_alts_1675_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
size_t v___x_1682_; size_t v___x_1683_; uint8_t v___x_1684_; 
v___x_1682_ = lean_ptr_addr(v_alts_1675_);
lean_dec_ref(v_alts_1675_);
v___x_1683_ = lean_ptr_addr(v___y_1680_);
v___x_1684_ = lean_usize_dec_eq(v___x_1682_, v___x_1683_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1695_; 
v_isSharedCheck_1695_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1695_ == 0)
{
lean_object* v_unused_1696_; 
v_unused_1696_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1696_);
v___x_1686_ = v_code_1200_;
v_isShared_1687_ = v_isSharedCheck_1695_;
goto v_resetjp_1685_;
}
else
{
lean_dec(v_code_1200_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1695_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v___x_1689_; 
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 3, v___y_1680_);
v___x_1689_ = v___x_1677_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v_typeName_1672_);
lean_ctor_set(v_reuseFailAlloc_1694_, 1, v_resultType_1673_);
lean_ctor_set(v_reuseFailAlloc_1694_, 2, v_discr_1674_);
lean_ctor_set(v_reuseFailAlloc_1694_, 3, v___y_1680_);
v___x_1689_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 0, v___x_1689_);
v___x_1691_ = v___x_1686_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1689_);
v___x_1691_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
uint8_t v_tag_1692_; 
v_tag_1692_ = 0;
struct lean_results_1 _res = {v___x_1691_, v_tag_1692_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1697_; 
lean_dec(v___y_1680_);
lean_del_object(v___x_1677_);
lean_dec(v_discr_1674_);
lean_dec_ref(v_resultType_1673_);
lean_dec(v_typeName_1672_);
v_tag_1697_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1697_};
return _res;
}
}
else
{
uint8_t v_tag_1698_; 
lean_del_object(v___x_1677_);
lean_dec_ref(v_alts_1675_);
lean_dec(v_discr_1674_);
lean_dec_ref(v_resultType_1673_);
lean_dec(v_typeName_1672_);
lean_dec_ref_known(v_code_1200_, 1);
v_tag_1698_ = 1;
struct lean_results_1 _res = {v___y_1680_, v_tag_1698_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_1700_; 
v_tag_1700_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1700_};
return _res;
}
}
v___jp_1208_:
{
lean_object* v_params_1217_; lean_object* v_type_1218_; lean_object* v_value_1219_; uint8_t v___x_1220_; lean_object* v___y_1221_; uint8_t v___y_1222_; 
v_params_1217_ = lean_ctor_get(v_decl_1209_, 2);
lean_inc_ref(v_params_1217_);
v_type_1218_ = lean_ctor_get(v_decl_1209_, 3);
lean_inc_ref(v_type_1218_);
v_value_1219_ = lean_ctor_get(v_decl_1209_, 4);
v___x_1220_ = 0;
lean_inc_ref(v_value_1219_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_value_1219_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1221_ = _res.v0;
v___y_1222_ = _res.v1;
}
if (v___y_1222_ == 0)
{
lean_object* v___y_1223_; uint8_t v___y_1224_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1220_, v_decl_1209_, v_type_1218_, v_params_1217_, v___y_1221_, v___y_1214_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
if (v___y_1224_ == 0)
{
lean_object* v___y_1225_; uint8_t v___y_1226_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_k_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1225_ = _res.v0;
v___y_1226_ = _res.v1;
}
if (v___y_1226_ == 0)
{
switch(lean_ptr_tag(v_code_1200_))
{
case 1:
{
lean_object* v_decl_1227_; lean_object* v_k_1228_; size_t v___x_1229_; size_t v___x_1230_; uint8_t v___x_1231_; 
v_decl_1227_ = lean_ctor_get(v_code_1200_, 0);
v_k_1228_ = lean_ctor_get(v_code_1200_, 1);
v___x_1229_ = lean_ptr_addr(v_k_1228_);
v___x_1230_ = lean_ptr_addr(v___y_1225_);
v___x_1231_ = lean_usize_dec_eq(v___x_1229_, v___x_1230_);
if (v___x_1231_ == 0)
{
lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1239_; 
v_isSharedCheck_1239_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; lean_object* v_unused_1241_; 
v_unused_1240_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1240_);
v_unused_1241_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1241_);
v___x_1233_ = v_code_1200_;
v_isShared_1234_ = v_isSharedCheck_1239_;
goto v_resetjp_1232_;
}
else
{
lean_dec(v_code_1200_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1239_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v___x_1236_; 
if (v_isShared_1234_ == 0)
{
lean_ctor_set(v___x_1233_, 1, v___y_1225_);
lean_ctor_set(v___x_1233_, 0, v___y_1223_);
v___x_1236_ = v___x_1233_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v___y_1223_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v___y_1225_);
v___x_1236_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
uint8_t v_tag_1237_; 
v_tag_1237_ = 0;
struct lean_results_1 _res = {v___x_1236_, v_tag_1237_};
return _res;
}
}
}
else
{
size_t v___x_1242_; size_t v___x_1243_; uint8_t v___x_1244_; 
v___x_1242_ = lean_ptr_addr(v_decl_1227_);
v___x_1243_ = lean_ptr_addr(v___y_1223_);
v___x_1244_ = lean_usize_dec_eq(v___x_1242_, v___x_1243_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1252_; 
v_isSharedCheck_1252_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1252_ == 0)
{
lean_object* v_unused_1253_; lean_object* v_unused_1254_; 
v_unused_1253_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1253_);
v_unused_1254_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1254_);
v___x_1246_ = v_code_1200_;
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
else
{
lean_dec(v_code_1200_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v___y_1225_);
lean_ctor_set(v___x_1246_, 0, v___y_1223_);
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v___y_1223_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v___y_1225_);
v___x_1249_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
uint8_t v_tag_1250_; 
v_tag_1250_ = 0;
struct lean_results_1 _res = {v___x_1249_, v_tag_1250_};
return _res;
}
}
}
else
{
uint8_t v_tag_1255_; 
lean_dec(v___y_1225_);
lean_dec(v___y_1223_);
v_tag_1255_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1255_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_1256_; lean_object* v_k_1257_; size_t v___x_1258_; size_t v___x_1259_; uint8_t v___x_1260_; 
v_decl_1256_ = lean_ctor_get(v_code_1200_, 0);
v_k_1257_ = lean_ctor_get(v_code_1200_, 1);
v___x_1258_ = lean_ptr_addr(v_k_1257_);
v___x_1259_ = lean_ptr_addr(v___y_1225_);
v___x_1260_ = lean_usize_dec_eq(v___x_1258_, v___x_1259_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1268_; 
v_isSharedCheck_1268_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1268_ == 0)
{
lean_object* v_unused_1269_; lean_object* v_unused_1270_; 
v_unused_1269_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1269_);
v_unused_1270_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1270_);
v___x_1262_ = v_code_1200_;
v_isShared_1263_ = v_isSharedCheck_1268_;
goto v_resetjp_1261_;
}
else
{
lean_dec(v_code_1200_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1268_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v___x_1265_; 
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 1, v___y_1225_);
lean_ctor_set(v___x_1262_, 0, v___y_1223_);
v___x_1265_ = v___x_1262_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v___y_1223_);
lean_ctor_set(v_reuseFailAlloc_1267_, 1, v___y_1225_);
v___x_1265_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
uint8_t v_tag_1266_; 
v_tag_1266_ = 0;
struct lean_results_1 _res = {v___x_1265_, v_tag_1266_};
return _res;
}
}
}
else
{
size_t v___x_1271_; size_t v___x_1272_; uint8_t v___x_1273_; 
v___x_1271_ = lean_ptr_addr(v_decl_1256_);
v___x_1272_ = lean_ptr_addr(v___y_1223_);
v___x_1273_ = lean_usize_dec_eq(v___x_1271_, v___x_1272_);
if (v___x_1273_ == 0)
{
lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1281_; 
v_isSharedCheck_1281_ = !lean_is_exclusive(v_code_1200_);
if (v_isSharedCheck_1281_ == 0)
{
lean_object* v_unused_1282_; lean_object* v_unused_1283_; 
v_unused_1282_ = lean_ctor_get(v_code_1200_, 1);
lean_dec(v_unused_1282_);
v_unused_1283_ = lean_ctor_get(v_code_1200_, 0);
lean_dec(v_unused_1283_);
v___x_1275_ = v_code_1200_;
v_isShared_1276_ = v_isSharedCheck_1281_;
goto v_resetjp_1274_;
}
else
{
lean_dec(v_code_1200_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1281_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v___x_1278_; 
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 1, v___y_1225_);
lean_ctor_set(v___x_1275_, 0, v___y_1223_);
v___x_1278_ = v___x_1275_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v___y_1223_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v___y_1225_);
v___x_1278_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
uint8_t v_tag_1279_; 
v_tag_1279_ = 0;
struct lean_results_1 _res = {v___x_1278_, v_tag_1279_};
return _res;
}
}
}
else
{
uint8_t v_tag_1284_; 
lean_dec(v___y_1225_);
lean_dec(v___y_1223_);
v_tag_1284_ = 0;
struct lean_results_1 _res = {v_code_1200_, v_tag_1284_};
return _res;
}
}
}
default: 
{
lean_object* v___x_1285_; lean_object* v___x_1286_; uint8_t v_tag_1287_; 
lean_dec(v___y_1225_);
lean_dec(v___y_1223_);
lean_dec_ref(v_code_1200_);
v___x_1285_ = lean_obj_once(&l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__3, &l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__3_once, _init_l_Lean_Compiler_LCNF_ExtractClosed_visitCode___closed__3);
v___x_1286_ = l_panic___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__0(v___x_1285_);
v_tag_1287_ = 0;
struct lean_results_1 _res = {v___x_1286_, v_tag_1287_};
return _res;
}
}
}
else
{
lean_dec(v___y_1223_);
lean_dec_ref(v_code_1200_);
struct lean_results_1 _res = {v___y_1225_, v___y_1226_};
return _res;
}
}
else
{
uint8_t v_tag_1288_; 
lean_dec_ref(v_k_1210_);
lean_dec_ref(v_code_1200_);
v_tag_1288_ = 1;
struct lean_results_1 _res = {v___y_1223_, v_tag_1288_};
return _res;
}
}
else
{
lean_dec_ref(v_type_1218_);
lean_dec_ref(v_params_1217_);
lean_dec_ref(v_k_1210_);
lean_dec_ref(v_decl_1209_);
lean_dec_ref(v_code_1200_);
struct lean_results_1 _res = {v___y_1221_, v___y_1222_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__1(lean_object* v_i_1701_, lean_object* v_as_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_){
_start:
{
lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1710_ = lean_array_get_size(v_as_1702_);
v___x_1711_ = lean_nat_dec_lt(v_i_1701_, v___x_1710_);
if (v___x_1711_ == 0)
{
uint8_t v_tag_1712_; 
lean_dec(v_i_1701_);
v_tag_1712_ = 0;
struct lean_results_1 _res = {v_as_1702_, v_tag_1712_};
return _res;
}
else
{
lean_object* v_a_1713_; lean_object* v___y_1715_; 
v_a_1713_ = lean_array_fget_borrowed(v_as_1702_, v_i_1701_);
switch(lean_obj_tag(v_a_1713_))
{
case 0:
{
lean_object* v_code_1732_; 
v_code_1732_ = lean_ctor_get(v_a_1713_, 2);
lean_inc_ref(v_code_1732_);
v___y_1715_ = v_code_1732_;
goto v___jp_1714_;
}
case 1:
{
lean_object* v_code_1733_; 
v_code_1733_ = lean_ctor_get(v_a_1713_, 1);
lean_inc_ref(v_code_1733_);
v___y_1715_ = v_code_1733_;
goto v___jp_1714_;
}
case 2:
{
lean_object* v_code_1734_; 
v_code_1734_ = lean_ctor_get(v_a_1713_, 0);
lean_inc_ref(v_code_1734_);
v___y_1715_ = v_code_1734_;
goto v___jp_1714_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1714_:
{
lean_object* v___y_1716_; uint8_t v___y_1717_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v___y_1715_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v___y_1716_ = _res.v0;
v___y_1717_ = _res.v1;
}
if (v___y_1717_ == 0)
{
lean_object* v___x_1718_; size_t v___x_1719_; size_t v___x_1720_; uint8_t v___x_1721_; 
lean_inc(v_a_1713_);
v___x_1718_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1713_, v___y_1716_);
v___x_1719_ = lean_ptr_addr(v_a_1713_);
v___x_1720_ = lean_ptr_addr(v___x_1718_);
v___x_1721_ = lean_usize_dec_eq(v___x_1719_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1722_ = lean_unsigned_to_nat(1u);
v___x_1723_ = lean_nat_add(v_i_1701_, v___x_1722_);
v___x_1724_ = lean_array_fset(v_as_1702_, v_i_1701_, v___x_1718_);
lean_dec(v_i_1701_);
v_i_1701_ = v___x_1723_;
v_as_1702_ = v___x_1724_;
goto _start;
}
else
{
lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_dec_ref(v___x_1718_);
v___x_1727_ = lean_unsigned_to_nat(1u);
v___x_1728_ = lean_nat_add(v_i_1701_, v___x_1727_);
lean_dec(v_i_1701_);
v_i_1701_ = v___x_1728_;
goto _start;
}
}
else
{
uint8_t v_tag_1731_; 
lean_dec_ref(v_as_1702_);
lean_dec(v_i_1701_);
v_tag_1731_ = 1;
struct lean_results_1 _res = {v___y_1716_, v_tag_1731_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__1___boxed(lean_object* v_i_1735_, lean_object* v_as_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ExtractClosed_visitCode_spec__1(v_i_1735_, v_as_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitCode___boxed(lean_object* v_code_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_){
_start:
{
lean_object* v_res_1753_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitCode(v_code_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_);
v_res_1753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1753_, 0, _res.v0);
}
lean_dec(v_a_1751_);
lean_dec_ref(v_a_1750_);
lean_dec(v_a_1749_);
lean_dec_ref(v_a_1748_);
lean_dec(v_a_1747_);
lean_dec_ref(v_a_1746_);
return v_res_1753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___redArg(lean_object* v_f_1754_, lean_object* v_v_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_){
_start:
{
if (lean_ptr_tag(v_v_1755_) == 0)
{
lean_object* v_code_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1775_; 
v_code_1763_ = lean_ctor_get(v_v_1755_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v_v_1755_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1765_ = v_v_1755_;
v_isShared_1766_ = v_isSharedCheck_1775_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_code_1763_);
lean_dec(v_v_1755_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1775_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1767_; 
lean_inc(v___y_1761_);
lean_inc_ref(v___y_1760_);
lean_inc(v___y_1759_);
lean_inc_ref(v___y_1758_);
lean_inc(v___y_1757_);
lean_inc_ref(v___y_1756_);
v___x_1767_ = lean_apply_8(v_f_1754_, v_code_1763_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, lean_box(0));
if (lean_ptr_tag(v___x_1767_) == 0)
{
lean_object* v_a_1768_; lean_object* v___x_1770_; 
v_a_1768_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_a_1768_);
lean_dec_ref_known(v___x_1767_, 1);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 0, v_a_1768_);
v___x_1770_ = v___x_1765_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v_a_1768_);
v___x_1770_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
uint8_t v_tag_1771_; 
v_tag_1771_ = 0;
struct lean_results_1 _res = {v___x_1770_, v_tag_1771_};
return _res;
}
}
else
{
lean_object* v_a_1773_; uint8_t v_tag_1774_; 
lean_del_object(v___x_1765_);
v_a_1773_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_a_1773_);
lean_dec_ref_known(v___x_1767_, 1);
v_tag_1774_ = 1;
struct lean_results_1 _res = {v_a_1773_, v_tag_1774_};
return _res;
}
}
}
else
{
uint8_t v_tag_1776_; 
lean_dec_ref(v_f_1754_);
v_tag_1776_ = 0;
struct lean_results_1 _res = {v_v_1755_, v_tag_1776_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___redArg___boxed(lean_object* v_f_1777_, lean_object* v_v_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v_res_1786_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___redArg(v_f_1777_, v_v_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
v_res_1786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1786_, 0, _res.v0);
}
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
return v_res_1786_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0(uint8_t v_pu_1787_, lean_object* v_f_1788_, lean_object* v_v_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___redArg(v_f_1788_, v_v_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___boxed(lean_object* v_pu_1799_, lean_object* v_f_1800_, lean_object* v_v_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_){
_start:
{
uint8_t v_pu_boxed_1809_; lean_object* v_res_1810_; 
v_pu_boxed_1809_ = lean_unbox(v_pu_1799_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0(v_pu_boxed_1809_, v_f_1800_, v_v_1801_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_);
v_res_1810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1810_, 0, _res.v0);
}
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
return v_res_1810_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ExtractClosed_visitDecl(lean_object* v_decl_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_toSignature_1820_; lean_object* v_value_1821_; uint8_t v_recursive_1822_; lean_object* v_inlineAttr_x3f_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1835_; 
v_toSignature_1820_ = lean_ctor_get(v_decl_1812_, 0);
v_value_1821_ = lean_ctor_get(v_decl_1812_, 1);
v_recursive_1822_ = lean_ctor_get_uint8(v_decl_1812_, sizeof(void*)*3);
v_inlineAttr_x3f_1823_ = lean_ctor_get(v_decl_1812_, 2);
v_isSharedCheck_1835_ = !lean_is_exclusive(v_decl_1812_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1825_ = v_decl_1812_;
v_isShared_1826_ = v_isSharedCheck_1835_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_inlineAttr_x3f_1823_);
lean_inc(v_value_1821_);
lean_inc(v_toSignature_1820_);
lean_dec(v_decl_1812_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1835_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1827_; lean_object* v___y_1828_; uint8_t v___y_1829_; 
v___x_1827_ = ((lean_object*)(l_Lean_Compiler_LCNF_ExtractClosed_visitDecl___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_ExtractClosed_visitDecl_spec__0___redArg(v___x_1827_, v_value_1821_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_);
v___y_1828_ = _res.v0;
v___y_1829_ = _res.v1;
}
if (v___y_1829_ == 0)
{
lean_object* v___x_1831_; 
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 1, v___y_1828_);
v___x_1831_ = v___x_1825_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_toSignature_1820_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v___y_1828_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_inlineAttr_x3f_1823_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*3, v_recursive_1822_);
v___x_1831_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
uint8_t v_tag_1832_; 
v_tag_1832_ = 0;
struct lean_results_1 _res = {v___x_1831_, v_tag_1832_};
return _res;
}
}
else
{
uint8_t v_tag_1834_; 
lean_del_object(v___x_1825_);
lean_dec(v_inlineAttr_x3f_1823_);
lean_dec_ref(v_toSignature_1820_);
v_tag_1834_ = 1;
struct lean_results_1 _res = {v___y_1828_, v_tag_1834_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ExtractClosed_visitDecl___boxed(lean_object* v_decl_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v_res_1844_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitDecl(v_decl_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_);
v_res_1844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1844_, 0, _res.v0);
}
lean_dec(v_a_1842_);
lean_dec_ref(v_a_1841_);
lean_dec(v_a_1840_);
lean_dec_ref(v_a_1839_);
lean_dec(v_a_1838_);
lean_dec_ref(v_a_1837_);
return v_res_1844_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_extractClosed___closed__1(void){
_start:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1847_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2, &l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_ExtractClosed_visitCode_performExtraction___closed__2);
v___x_1848_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_extractClosed___closed__0));
v___x_1849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1848_);
lean_ctor_set(v___x_1849_, 1, v___x_1847_);
return v___x_1849_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_extractClosed(lean_object* v_decl_1850_, lean_object* v_sccDecls_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_){
_start:
{
lean_object* v_toSignature_1857_; lean_object* v_name_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___y_1863_; uint8_t v___y_1864_; 
v_toSignature_1857_ = lean_ctor_get(v_decl_1850_, 0);
v_name_1858_ = lean_ctor_get(v_toSignature_1857_, 0);
lean_inc(v_name_1858_);
v___x_1859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1859_, 0, v_name_1858_);
lean_ctor_set(v___x_1859_, 1, v_sccDecls_1851_);
v___x_1860_ = lean_unsigned_to_nat(0u);
v___x_1861_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_extractClosed___closed__1, &l_Lean_Compiler_LCNF_Decl_extractClosed___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_extractClosed___closed__1);
v___x_1862_ = lean_st_mk_ref(v___x_1861_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ExtractClosed_visitDecl(v_decl_1850_, v___x_1859_, v___x_1862_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_);
v___y_1863_ = _res.v0;
v___y_1864_ = _res.v1;
}
lean_dec_ref_known(v___x_1859_, 2);
if (v___y_1864_ == 0)
{
lean_object* v___x_1865_; lean_object* v_decls_1866_; lean_object* v_decl_1868_; lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1865_ = lean_st_ref_get(v___x_1862_);
lean_dec(v___x_1862_);
v_decls_1866_ = lean_ctor_get(v___x_1865_, 0);
lean_inc_ref(v_decls_1866_);
lean_dec(v___x_1865_);
v___x_1871_ = lean_array_get_size(v_decls_1866_);
v___x_1872_ = lean_nat_dec_eq(v___x_1871_, v___x_1860_);
if (v___x_1872_ == 0)
{
uint8_t v___x_1873_; lean_object* v___y_1874_; uint8_t v___y_1875_; 
v___x_1873_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_elimDeadVars(v___x_1873_, v___y_1863_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_);
v___y_1874_ = _res.v0;
v___y_1875_ = _res.v1;
}
if (v___y_1875_ == 0)
{
v_decl_1868_ = v___y_1874_;
goto v___jp_1867_;
}
else
{
uint8_t v_tag_1876_; 
lean_dec_ref(v_decls_1866_);
v_tag_1876_ = 1;
struct lean_results_1 _res = {v___y_1874_, v_tag_1876_};
return _res;
}
}
else
{
v_decl_1868_ = v___y_1863_;
goto v___jp_1867_;
}
v___jp_1867_:
{
lean_object* v___x_1869_; uint8_t v_tag_1870_; 
v___x_1869_ = lean_array_push(v_decls_1866_, v_decl_1868_);
v_tag_1870_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1870_};
return _res;
}
}
else
{
uint8_t v_tag_1877_; 
lean_dec(v___x_1862_);
v_tag_1877_ = 1;
struct lean_results_1 _res = {v___y_1863_, v_tag_1877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_extractClosed___boxed(lean_object* v_decl_1878_, lean_object* v_sccDecls_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_){
_start:
{
lean_object* v_res_1885_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_extractClosed(v_decl_1878_, v_sccDecls_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_);
v_res_1885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1885_, 0, _res.v0);
}
lean_dec(v_a_1883_);
lean_dec_ref(v_a_1882_);
lean_dec(v_a_1881_);
lean_dec_ref(v_a_1880_);
return v_res_1885_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_extractClosed_spec__0(lean_object* v_decls_1886_, lean_object* v_as_1887_, size_t v_i_1888_, size_t v_stop_1889_, lean_object* v_b_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_){
_start:
{
uint8_t v___x_1896_; 
v___x_1896_ = lean_usize_dec_eq(v_i_1888_, v_stop_1889_);
if (v___x_1896_ == 0)
{
lean_object* v___x_1897_; lean_object* v___y_1898_; uint8_t v___y_1899_; 
v___x_1897_ = lean_array_uget_borrowed(v_as_1887_, v_i_1888_);
lean_inc_ref(v_decls_1886_);
lean_inc(v___x_1897_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_extractClosed(v___x_1897_, v_decls_1886_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_);
v___y_1898_ = _res.v0;
v___y_1899_ = _res.v1;
}
if (v___y_1899_ == 0)
{
lean_object* v___x_1900_; size_t v___x_1901_; size_t v___x_1902_; 
v___x_1900_ = l_Array_append___redArg(v_b_1890_, v___y_1898_);
lean_dec(v___y_1898_);
v___x_1901_ = ((size_t)1ULL);
v___x_1902_ = lean_usize_add(v_i_1888_, v___x_1901_);
v_i_1888_ = v___x_1902_;
v_b_1890_ = v___x_1900_;
goto _start;
}
else
{
lean_dec_ref(v_b_1890_);
lean_dec_ref(v_decls_1886_);
struct lean_results_1 _res = {v___y_1898_, v___y_1899_};
return _res;
}
}
else
{
uint8_t v_tag_1905_; 
lean_dec_ref(v_decls_1886_);
v_tag_1905_ = 0;
struct lean_results_1 _res = {v_b_1890_, v_tag_1905_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_extractClosed_spec__0___boxed(lean_object* v_decls_1906_, lean_object* v_as_1907_, lean_object* v_i_1908_, lean_object* v_stop_1909_, lean_object* v_b_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
size_t v_i_boxed_1916_; size_t v_stop_boxed_1917_; lean_object* v_res_1918_; 
v_i_boxed_1916_ = lean_unbox_usize(v_i_1908_);
lean_dec(v_i_1908_);
v_stop_boxed_1917_ = lean_unbox_usize(v_stop_1909_);
lean_dec(v_stop_1909_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_extractClosed_spec__0(v_decls_1906_, v_as_1907_, v_i_boxed_1916_, v_stop_boxed_1917_, v_b_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_);
v_res_1918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1918_, 0, _res.v0);
}
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
lean_dec_ref(v_as_1907_);
return v_res_1918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_extractClosed___lam__0(lean_object* v___x_1919_, lean_object* v_decls_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v___y_1926_; uint8_t v___y_1927_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v___y_1921_);
v___y_1926_ = _res.v0;
v___y_1927_ = _res.v1;
}
if (v___y_1927_ == 0)
{
uint8_t v_extractClosed_1928_; 
v_extractClosed_1928_ = lean_ctor_get_uint8(v___y_1926_, sizeof(void*)*4 + 1);
lean_dec(v___y_1926_);
if (v_extractClosed_1928_ == 0)
{
uint8_t v_tag_1929_; 
v_tag_1929_ = 0;
struct lean_results_1 _res = {v_decls_1920_, v_tag_1929_};
return _res;
}
else
{
lean_object* v___x_1930_; lean_object* v___x_1931_; uint8_t v___x_1932_; 
v___x_1930_ = lean_mk_empty_array_with_capacity(v___x_1919_);
v___x_1931_ = lean_array_get_size(v_decls_1920_);
v___x_1932_ = lean_nat_dec_lt(v___x_1919_, v___x_1931_);
if (v___x_1932_ == 0)
{
uint8_t v_tag_1933_; 
lean_dec_ref(v_decls_1920_);
v_tag_1933_ = 0;
struct lean_results_1 _res = {v___x_1930_, v_tag_1933_};
return _res;
}
else
{
size_t v___x_1934_; size_t v___x_1935_; lean_object* v___y_1936_; uint8_t v___y_1937_; 
v___x_1934_ = ((size_t)0ULL);
v___x_1935_ = lean_usize_of_nat(v___x_1931_);
lean_inc_ref(v_decls_1920_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_extractClosed_spec__0(v_decls_1920_, v_decls_1920_, v___x_1934_, v___x_1935_, v___x_1930_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_);
v___y_1936_ = _res.v0;
v___y_1937_ = _res.v1;
}
lean_dec_ref(v_decls_1920_);
struct lean_results_1 _res = {v___y_1936_, v___y_1937_};
return _res;
}
}
}
else
{
uint8_t v_tag_1938_; 
lean_dec_ref(v_decls_1920_);
v_tag_1938_ = 1;
struct lean_results_1 _res = {v___y_1926_, v_tag_1938_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_extractClosed___lam__0___boxed(lean_object* v___x_1939_, lean_object* v_decls_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_){
_start:
{
lean_object* v_res_1946_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_extractClosed___lam__0(v___x_1939_, v_decls_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_);
v_res_1946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1946_, 0, _res.v0);
}
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
lean_dec(v___x_1939_);
return v_res_1946_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2029_; uint8_t v___x_2030_; lean_object* v___x_2031_; 
v___x_2029_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_));
v___x_2030_ = 1;
v___x_2031_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_2029_, v___x_2030_, v___x_2031_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2____boxed(lean_object* v_a_2034_){
_start:
{
lean_object* v_res_2035_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2_();
v_res_2035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2035_, 0, _res.v0);
}
return v_res_2035_;
}
}
lean_object* runtime_initialize_Lean_Compiler_ClosedTermCache(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_NeverExtractAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_ToExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ExtractClosed(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_ClosedTermCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NeverExtractAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ExtractClosed_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExtractClosed_998081055____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Data_FloatArray_Basic(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ExtractClosed(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Data_FloatArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_ClosedTermCache(uint8_t builtin);
lean_object* initialize_Lean_Compiler_NeverExtractAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_ToExpr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin);
lean_object* initialize_Init_Data_FloatArray_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ExtractClosed(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_ClosedTermCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_NeverExtractAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_FloatArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ExtractClosed(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ExtractClosed(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ExtractClosed(builtin);
}
#ifdef __cplusplus
}
#endif
