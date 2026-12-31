// Lean compiler output
// Module: LeanExport.Basic
// Imports: public import Lean public import Std.Data.HashMap.Basic public import LeanExport.Scan.Writer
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_LeanExport_Scan_writeNameLine(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
lean_object* lean_get_stdout();
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_NameHashSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_NameHashSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getUsedConstants(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
uint64_t l_Lean_Level_hash(lean_object*);
uint8_t lean_level_eq(lean_object*, lean_object*);
lean_object* l_LeanExport_Scan_writeLevelLine(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint8_t lean_expr_equal(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_LeanExport_Scan_writeExprLine(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_instReprDataValue_repr(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_LeanExport_Scan_writeMdataLine(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_LeanExport_Scan_writeDeclLine(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedConstantInfo_default;
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_inductiveVal_x21(lean_object*);
uint8_t l_Lean_ConstantInfo_isUnsafe(lean_object*);
uint8_t l_Lean_ConstantInfo_isPartial(lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_constants(lean_object*);
extern lean_object* l_Lean_githash;
extern lean_object* l_Lean_versionString;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
lean_object* l_LeanExport_Scan_writeHeaderLine(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_ConstMap_toList(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_hash___boxed(lean_object*);
lean_object* l_Lean_Expr_equal___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_LeanExport_Basic_0__instInhabitedNameRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_LeanExport_Basic_0__instInhabitedNameRec___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__instInhabitedNameRec___closed__0_value;
LEAN_EXPORT const lean_object* l___private_LeanExport_Basic_0__instInhabitedNameRec = (const lean_object*)&l___private_LeanExport_Basic_0__instInhabitedNameRec___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__instInhabitedLevelRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_LeanExport_Basic_0__instInhabitedLevelRec___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__instInhabitedLevelRec___closed__0_value;
LEAN_EXPORT const lean_object* l___private_LeanExport_Basic_0__instInhabitedLevelRec = (const lean_object*)&l___private_LeanExport_Basic_0__instInhabitedLevelRec___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__instInhabitedExprRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_LeanExport_Basic_0__instInhabitedExprRec___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__instInhabitedExprRec___closed__0_value;
LEAN_EXPORT const lean_object* l___private_LeanExport_Basic_0__instInhabitedExprRec = (const lean_object*)&l___private_LeanExport_Basic_0__instInhabitedExprRec___closed__0_value;
LEAN_EXPORT uint8_t l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(uint8_t);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec___boxed(lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__0_value;
static const lean_string_object l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ctor"};
static const lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__1 = (const lean_object*)&l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__1_value;
static const lean_string_object l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__2 = (const lean_object*)&l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__2_value;
static const lean_string_object l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ind"};
static const lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__3 = (const lean_object*)&l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__3_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling(uint8_t);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___boxed(lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unsafe"};
static const lean_object* l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__0_value;
static const lean_string_object l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "safe"};
static const lean_object* l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__1 = (const lean_object*)&l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__1_value;
static const lean_string_object l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "partial"};
static const lean_object* l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__2 = (const lean_object*)&l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__2_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling(uint8_t);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__Lean_KVMap_toJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_KVMap_toJson(lean_object*);
static const lean_closure_object l_LeanExport_instBEqExprKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_equal___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_LeanExport_instBEqExprKey___closed__0 = (const lean_object*)&l_LeanExport_instBEqExprKey___closed__0_value;
LEAN_EXPORT const lean_object* l_LeanExport_instBEqExprKey = (const lean_object*)&l_LeanExport_instBEqExprKey___closed__0_value;
static const lean_closure_object l_LeanExport_instHashableExprKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_LeanExport_instHashableExprKey___closed__0 = (const lean_object*)&l_LeanExport_instHashableExprKey___closed__0_value;
LEAN_EXPORT const lean_object* l_LeanExport_instHashableExprKey = (const lean_object*)&l_LeanExport_instHashableExprKey___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_chunkSize;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_flushOut(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_emit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_emit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__0;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__1;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__2;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__3;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__4;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__5;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__6;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__7;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__8;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__9;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__10;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__11;
static lean_once_cell_t l_LeanExport_M_run___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_M_run___redArg___closed__12;
LEAN_EXPORT struct lean_results_1 l_LeanExport_M_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_LeanExport_M_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_M_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_LeanExport_initState___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_any___at___00LeanExport_initState_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "--ignore-missing"};
static const lean_object* l_List_any___at___00LeanExport_initState_spec__2___closed__0 = (const lean_object*)&l_List_any___at___00LeanExport_initState_spec__2___closed__0_value;
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__2___boxed(lean_object*);
static const lean_string_object l_List_any___at___00LeanExport_initState_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "--export-mdata"};
static const lean_object* l_List_any___at___00LeanExport_initState_spec__0___closed__0 = (const lean_object*)&l_List_any___at___00LeanExport_initState_spec__0___closed__0_value;
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_any___at___00LeanExport_initState_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "--export-unsafe"};
static const lean_object* l_List_any___at___00LeanExport_initState_spec__1___closed__0 = (const lean_object*)&l_List_any___at___00LeanExport_initState_spec__1___closed__0_value;
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__1___boxed(lean_object*);
static const lean_closure_object l_LeanExport_initState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_LeanExport_initState___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_LeanExport_initState___closed__0 = (const lean_object*)&l_LeanExport_initState___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_LeanExport_initState(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_initState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_getIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "LeanExport.Basic"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.LeanExport.Basic.0.LeanExport.dumpName"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__1 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__1_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.LeanExport.Basic.0.LeanExport.dumpLevel"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpLevel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpUparams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpNames(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "_private.LeanExport.Basic.0.LeanExport.removeMData"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__0_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_removeMData(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpExprAux_spec__24(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__5(lean_object*);
static lean_once_cell_t l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "LeanExport.dumpConstant"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 132, .m_capacity = 132, .m_length = 131, .m_data = "assertion violation: ((!recVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1799.0 ).exportUnsafe)\n        "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "expected a `constantinfo.recinfo`."};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__3_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__6_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__7_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 135, .m_capacity = 135, .m_length = 134, .m_data = "assertion violation: ((!ctorVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1558.0 ).exportUnsafe)\n          "};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected a `ConstantInfo.ctorInfo`."};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__1 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__1_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__2 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__2_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__3 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__3_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__2_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__4_value_aux_0),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__3_value),LEAN_SCALAR_PTR_LITERAL(113, 212, 171, 80, 86, 90, 103, 206)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__4 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__4_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__5 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__5_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__1_value),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__5_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__6 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_LeanExport_dumpExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExpr___closed__0;
static lean_once_cell_t l_LeanExport_dumpExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExpr___closed__1;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__2 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__2_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__2_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__5 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__5_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__6 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__6_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofList"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__3 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__3_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__2_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__4_value_aux_0),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__3_value),LEAN_SCALAR_PTR_LITERAL(118, 246, 177, 142, 179, 9, 199, 233)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__4 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__4_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__4_value),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__6_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__7 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__7_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__1_value_aux_0),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__3_value),LEAN_SCALAR_PTR_LITERAL(27, 51, 10, 169, 25, 67, 44, 251)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__1 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__1_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__1_value),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__7_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__8 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_dumpExprAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "LeanExport.dumpExprAux"};
static const lean_object* l_LeanExport_dumpExprAux___closed__0 = (const lean_object*)&l_LeanExport_dumpExprAux___closed__0_value;
static lean_once_cell_t l_LeanExport_dumpExprAux___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExprAux___closed__1;
static const lean_string_object l_LeanExport_dumpExprAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "cannot export free variables or metavariables"};
static const lean_object* l_LeanExport_dumpExprAux___closed__2 = (const lean_object*)&l_LeanExport_dumpExprAux___closed__2_value;
static lean_once_cell_t l_LeanExport_dumpExprAux___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExprAux___closed__3;
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpExprAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_LeanExport_dumpConstant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_LeanExport_dumpConstant___closed__0 = (const lean_object*)&l_LeanExport_dumpConstant___closed__0_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_LeanExport_dumpConstant___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_LeanExport_dumpConstant___closed__1 = (const lean_object*)&l_LeanExport_dumpConstant___closed__1_value;
static const lean_string_object l_LeanExport_dumpConstant___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l_LeanExport_dumpConstant___closed__2 = (const lean_object*)&l_LeanExport_dumpConstant___closed__2_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_LeanExport_dumpConstant___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_LeanExport_dumpConstant___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_LeanExport_dumpConstant___closed__7_value_aux_0),((lean_object*)&l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__3_value),LEAN_SCALAR_PTR_LITERAL(150, 213, 121, 152, 109, 27, 137, 60)}};
static const lean_object* l_LeanExport_dumpConstant___closed__7 = (const lean_object*)&l_LeanExport_dumpConstant___closed__7_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_LeanExport_dumpConstant___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_LeanExport_dumpConstant___closed__8 = (const lean_object*)&l_LeanExport_dumpConstant___closed__8_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_LeanExport_dumpConstant___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_LeanExport_dumpConstant___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_LeanExport_dumpConstant___closed__6_value_aux_0),((lean_object*)&l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 125, 38, 34, 222, 200, 201, 80)}};
static const lean_object* l_LeanExport_dumpConstant___closed__6 = (const lean_object*)&l_LeanExport_dumpConstant___closed__6_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_LeanExport_dumpConstant___closed__6_value),((lean_object*)&l_LeanExport_dumpConstant___closed__8_value)}};
static const lean_object* l_LeanExport_dumpConstant___closed__9 = (const lean_object*)&l_LeanExport_dumpConstant___closed__9_value;
static const lean_string_object l_LeanExport_dumpConstant___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_LeanExport_dumpConstant___closed__4 = (const lean_object*)&l_LeanExport_dumpConstant___closed__4_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_LeanExport_dumpConstant___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_LeanExport_dumpConstant___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_LeanExport_dumpConstant___closed__5_value_aux_0),((lean_object*)&l_LeanExport_dumpConstant___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 113, 137, 82, 82, 132, 58, 248)}};
static const lean_object* l_LeanExport_dumpConstant___closed__5 = (const lean_object*)&l_LeanExport_dumpConstant___closed__5_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_LeanExport_dumpConstant___closed__5_value),((lean_object*)&l_LeanExport_dumpConstant___closed__9_value)}};
static const lean_object* l_LeanExport_dumpConstant___closed__10 = (const lean_object*)&l_LeanExport_dumpConstant___closed__10_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_LeanExport_dumpConstant___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_object* l_LeanExport_dumpConstant___closed__3 = (const lean_object*)&l_LeanExport_dumpConstant___closed__3_value;
static const lean_ctor_object l_LeanExport_dumpConstant___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_LeanExport_dumpConstant___closed__3_value),((lean_object*)&l_LeanExport_dumpConstant___closed__10_value)}};
static const lean_object* l_LeanExport_dumpConstant___closed__11 = (const lean_object*)&l_LeanExport_dumpConstant___closed__11_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4_value;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Constant "};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = " not found in environment."};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_LeanExport_dumpConstant___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_LeanExport_dumpConstant___closed__12 = (const lean_object*)&l_LeanExport_dumpConstant___closed__12_value;
static lean_once_cell_t l_LeanExport_dumpConstant___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpConstant___closed__13;
static lean_once_cell_t l_LeanExport_dumpConstant___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpConstant___closed__14;
static const lean_closure_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 367, .m_capacity = 367, .m_length = 366, .m_data = "assertion violation: ctorVals.size == 0\n\n    /- We dump the constructor dependencies (which will not include the inductives in this block since we've\n    added the names to `visitedConstants`) before actually outputting anything in this inductive block to\n    ensure e.g. the `LT` in `Fin.mk` is dumped before this inductive block appears in the export file. -/\n    "};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 127, .m_capacity = 127, .m_length = 126, .m_data = "assertion violation: ((!val.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1482.0 ).exportUnsafe)\n      "};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpConstant(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "version"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "githash"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__3 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__3_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__9 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__9_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "lean4export"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__10 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__10_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__10_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__11 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__11_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__9_value),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__11_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__12 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__12_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "3.2.0"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__13 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__13_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__13_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__14 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__14_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0_value),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__14_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__15 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__15_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__12_value),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16_value)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__17 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__17_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20_value;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "exporter"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__21 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__21_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__23 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__23_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "format"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__25 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__25_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33;
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_exportMetadata;
static lean_once_cell_t l_LeanExport_dumpMetadata___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpMetadata___closed__0;
static const lean_string_object l_LeanExport_dumpMetadata___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "LeanExport.dumpMetadata"};
static const lean_object* l_LeanExport_dumpMetadata___closed__1 = (const lean_object*)&l_LeanExport_dumpMetadata___closed__1_value;
static lean_once_cell_t l_LeanExport_dumpMetadata___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpMetadata___closed__2;
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpMetadata(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpEnv___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpEnv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(uint8_t v_x_10_){
_start:
{
switch(v_x_10_)
{
case 0:
{
uint8_t v___x_11_; 
v___x_11_ = 0;
return v___x_11_;
}
case 1:
{
uint8_t v___x_12_; 
v___x_12_ = 1;
return v___x_12_;
}
case 2:
{
uint8_t v___x_13_; 
v___x_13_ = 2;
return v___x_13_;
}
case 3:
{
uint8_t v___x_14_; 
v___x_14_ = 3;
return v___x_14_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec___boxed(lean_object* v_x_15_){
_start:
{
uint8_t v_x_32__boxed_16_; uint8_t v_res_17_; lean_object* v_r_18_; 
v_x_32__boxed_16_ = lean_unbox(v_x_15_);
v_res_17_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_x_32__boxed_16_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec(lean_object* v_x_19_){
_start:
{
if (!lean_is_scalar(v_x_19_))
{
uint32_t v_a_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_a_22_ = lean_ctor_get_uint32(v_x_19_, 0);
v___x_23_ = lean_uint32_to_nat(v_a_22_);
v___x_24_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_24_, 0, v___x_23_);
return v___x_24_;
}
else
switch(lean_unbox(v_x_19_))
{
case 0:
{
lean_object* v___x_20_; 
v___x_20_ = lean_box(1);
return v___x_20_;
}
case 1:
{
lean_object* v___x_21_; 
v___x_21_ = lean_box(0);
return v___x_21_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec___boxed(lean_object* v_x_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec(v_x_25_);
lean_dec(v_x_25_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling(uint8_t v_x_31_){
_start:
{
switch(v_x_31_)
{
case 0:
{
lean_object* v___x_32_; 
v___x_32_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__0));
return v___x_32_;
}
case 1:
{
lean_object* v___x_33_; 
v___x_33_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__1));
return v___x_33_;
}
case 2:
{
lean_object* v___x_34_; 
v___x_34_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__2));
return v___x_34_;
}
case 3:
{
lean_object* v___x_35_; 
v___x_35_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__3));
return v___x_35_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___boxed(lean_object* v_x_36_){
_start:
{
uint8_t v_x_40__boxed_37_; lean_object* v_res_38_; 
v_x_40__boxed_37_ = lean_unbox(v_x_36_);
v_res_38_ = l___private_LeanExport_Basic_0__Lean_QuotKind_spelling(v_x_40__boxed_37_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling(uint8_t v_x_42_){
_start:
{
switch(v_x_42_)
{
case 0:
{
lean_object* v___x_43_; 
v___x_43_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__0));
return v___x_43_;
}
case 1:
{
lean_object* v___x_44_; 
v___x_44_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__1));
return v___x_44_;
}
case 2:
{
lean_object* v___x_45_; 
v___x_45_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__2));
return v___x_45_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___boxed(lean_object* v_x_46_){
_start:
{
uint8_t v_x_31__boxed_47_; lean_object* v_res_48_; 
v_x_31__boxed_47_ = lean_unbox(v_x_46_);
v_res_48_ = l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling(v_x_31__boxed_47_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__Lean_KVMap_toJson_spec__0(lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
if (!lean_is_scalar(v_a_49_))
{
lean_object* v_head_52_; lean_object* v_tail_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_77_; 
v_head_52_ = lean_ctor_get(v_a_49_, 0);
v_tail_53_ = lean_ctor_get(v_a_49_, 1);
v_isSharedCheck_77_ = !lean_is_exclusive(v_a_49_);
if (v_isSharedCheck_77_ == 0)
{
v___x_55_ = v_a_49_;
v_isShared_56_ = v_isSharedCheck_77_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_tail_53_);
lean_inc(v_head_52_);
lean_dec(v_a_49_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_77_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v_fst_57_; lean_object* v_snd_58_; lean_object* v___x_60_; uint8_t v_isShared_61_; uint8_t v_isSharedCheck_76_; 
v_fst_57_ = lean_ctor_get(v_head_52_, 0);
v_snd_58_ = lean_ctor_get(v_head_52_, 1);
v_isSharedCheck_76_ = !lean_is_exclusive(v_head_52_);
if (v_isSharedCheck_76_ == 0)
{
v___x_60_ = v_head_52_;
v_isShared_61_ = v_isSharedCheck_76_;
goto v_resetjp_59_;
}
else
{
lean_inc(v_snd_58_);
lean_inc(v_fst_57_);
lean_dec(v_head_52_);
v___x_60_ = lean_box(0);
v_isShared_61_ = v_isSharedCheck_76_;
goto v_resetjp_59_;
}
v_resetjp_59_:
{
uint8_t v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_70_; 
v___x_62_ = 1;
v___x_63_ = l_Lean_Name_toString(v_fst_57_, v___x_62_);
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = l_Lean_instReprDataValue_repr(v_snd_58_, v___x_64_);
v___x_66_ = l_Std_Format_defWidth;
v___x_67_ = l_Std_Format_pretty(v___x_65_, v___x_66_, v___x_64_, v___x_64_);
v___x_68_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_68_, 0, v___x_67_);
if (v_isShared_61_ == 0)
{
lean_ctor_set(v___x_60_, 1, v___x_68_);
lean_ctor_set(v___x_60_, 0, v___x_63_);
v___x_70_ = v___x_60_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v___x_63_);
lean_ctor_set(v_reuseFailAlloc_75_, 1, v___x_68_);
v___x_70_ = v_reuseFailAlloc_75_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
lean_object* v___x_72_; 
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v_a_50_);
lean_ctor_set(v___x_55_, 0, v___x_70_);
v___x_72_ = v___x_55_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v___x_70_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_a_50_);
v___x_72_ = v_reuseFailAlloc_74_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
v_a_49_ = v_tail_53_;
v_a_50_ = v___x_72_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_51_; 
v___x_51_ = l_List_reverse___redArg(v_a_50_);
return v___x_51_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__Lean_KVMap_toJson(lean_object* v_kvs_78_){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_79_ = lean_box(0);
v___x_80_ = l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__Lean_KVMap_toJson_spec__0(v_kvs_78_, v___x_79_);
v___x_81_ = l_Lean_Json_mkObj(v___x_80_);
lean_dec(v___x_80_);
return v___x_81_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_chunkSize(void){
_start:
{
lean_object* v___x_86_; 
v___x_86_ = lean_unsigned_to_nat(1048576u);
return v___x_86_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0(void){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_unsigned_to_nat(1310720u);
v___x_88_ = lean_mk_empty_byte_array(v___x_87_);
return v___x_88_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_flushOut(lean_object* v_out_89_){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v_write_95_; lean_object* v___x_96_; 
v___x_91_ = lean_st_ref_take(v_out_89_);
v___x_92_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0, &l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0_once, _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0);
v___x_93_ = lean_st_ref_put(v_out_89_, v___x_92_);
v___x_94_ = lean_get_stdout();
v_write_95_ = lean_ctor_get(v___x_94_, 2);
lean_inc_ref(v_write_95_);
lean_dec_ref(v___x_94_);
v___x_96_ = lean_apply_2(v_write_95_, v___x_91_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_96_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_96_);
lean_dec_ref(v___x_96_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut___boxed(lean_object* v_out_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v_out_97_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_emit(lean_object* v_f_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_out_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v___x_111_; 
v_out_104_ = lean_ctor_get(v_a_101_, 1);
v___x_105_ = lean_st_ref_take(v_out_104_);
v___x_106_ = lean_apply_1(v_f_100_, v___x_105_);
v___x_107_ = lean_st_ref_put(v_out_104_, v___x_106_);
v___x_108_ = lean_st_ref_get(v_out_104_);
v___x_109_ = lean_unsigned_to_nat(1048576u);
v___x_110_ = lean_byte_array_size(v___x_108_);
lean_dec(v___x_108_);
v___x_111_ = lean_nat_dec_le(v___x_109_, v___x_110_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v_tag_114_; 
v___x_112_ = lean_box(0);
v___x_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v_a_102_);
v_tag_114_ = 0;
struct lean_results_1 _res = {v___x_113_, v_tag_114_};
return _res;
}
else
{
lean_object* v___y_115_; uint8_t v___y_116_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_104_);
v___y_115_ = _res.v0;
v___y_116_ = _res.v1;
}
if (v___y_116_ == 0)
{
lean_object* v___x_117_; uint8_t v_tag_118_; 
v___x_117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_117_, 0, v___y_115_);
lean_ctor_set(v___x_117_, 1, v_a_102_);
v_tag_118_ = 0;
struct lean_results_1 _res = {v___x_117_, v_tag_118_};
return _res;
}
else
{
uint8_t v_tag_119_; 
lean_dec_ref(v_a_102_);
v_tag_119_ = 1;
struct lean_results_1 _res = {v___y_115_, v_tag_119_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_emit___boxed(lean_object* v_f_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v_res_124_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_emit(v_f_120_, v_a_121_, v_a_122_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
lean_dec_ref(v_a_121_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(lean_object* v_a_125_, lean_object* v_b_126_, lean_object* v_x_127_){
_start:
{
if (!lean_is_scalar(v_x_127_))
{
lean_object* v_key_128_; lean_object* v_value_129_; lean_object* v_tail_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_142_; 
v_key_128_ = lean_ctor_get(v_x_127_, 0);
v_value_129_ = lean_ctor_get(v_x_127_, 1);
v_tail_130_ = lean_ctor_get(v_x_127_, 2);
v_isSharedCheck_142_ = !lean_is_exclusive(v_x_127_);
if (v_isSharedCheck_142_ == 0)
{
v___x_132_ = v_x_127_;
v_isShared_133_ = v_isSharedCheck_142_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_tail_130_);
lean_inc(v_value_129_);
lean_inc(v_key_128_);
lean_dec(v_x_127_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_142_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
uint8_t v___x_134_; 
v___x_134_ = lean_name_eq(v_key_128_, v_a_125_);
if (v___x_134_ == 0)
{
lean_object* v___x_135_; lean_object* v___x_137_; 
v___x_135_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_125_, v_b_126_, v_tail_130_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 2, v___x_135_);
v___x_137_ = v___x_132_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v_key_128_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v_value_129_);
lean_ctor_set(v_reuseFailAlloc_138_, 2, v___x_135_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
else
{
lean_object* v___x_140_; 
lean_dec(v_value_129_);
lean_dec(v_key_128_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 1, v_b_126_);
lean_ctor_set(v___x_132_, 0, v_a_125_);
v___x_140_ = v___x_132_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v_a_125_);
lean_ctor_set(v_reuseFailAlloc_141_, 1, v_b_126_);
lean_ctor_set(v_reuseFailAlloc_141_, 2, v_tail_130_);
v___x_140_ = v_reuseFailAlloc_141_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
return v___x_140_;
}
}
}
}
else
{
lean_dec(v_b_126_);
lean_dec(v_a_125_);
return v_x_127_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_143_, lean_object* v_x_144_){
_start:
{
if (!lean_is_scalar(v_x_144_))
{
lean_object* v_key_145_; lean_object* v_value_146_; lean_object* v_tail_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_173_; 
v_key_145_ = lean_ctor_get(v_x_144_, 0);
v_value_146_ = lean_ctor_get(v_x_144_, 1);
v_tail_147_ = lean_ctor_get(v_x_144_, 2);
v_isSharedCheck_173_ = !lean_is_exclusive(v_x_144_);
if (v_isSharedCheck_173_ == 0)
{
v___x_149_ = v_x_144_;
v_isShared_150_ = v_isSharedCheck_173_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_tail_147_);
lean_inc(v_value_146_);
lean_inc(v_key_145_);
lean_dec(v_x_144_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_173_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_151_; uint64_t v___y_153_; 
v___x_151_ = lean_array_get_size(v_x_143_);
if (lean_obj_tag(v_key_145_) == 0)
{
uint64_t v___x_171_; 
v___x_171_ = 1723ULL;
v___y_153_ = v___x_171_;
goto v___jp_152_;
}
else
{
uint64_t v_hash_172_; 
v_hash_172_ = lean_ctor_get_uint64(v_key_145_, sizeof(void*)*2);
v___y_153_ = v_hash_172_;
goto v___jp_152_;
}
v___jp_152_:
{
uint64_t v___x_154_; uint64_t v___x_155_; uint64_t v_fold_156_; uint64_t v___x_157_; uint64_t v___x_158_; uint64_t v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; size_t v___x_163_; size_t v___x_164_; lean_object* v___x_165_; lean_object* v___x_167_; 
v___x_154_ = 32ULL;
v___x_155_ = lean_uint64_shift_right(v___y_153_, v___x_154_);
v_fold_156_ = lean_uint64_xor(v___y_153_, v___x_155_);
v___x_157_ = 16ULL;
v___x_158_ = lean_uint64_shift_right(v_fold_156_, v___x_157_);
v___x_159_ = lean_uint64_xor(v_fold_156_, v___x_158_);
v___x_160_ = lean_uint64_to_usize(v___x_159_);
v___x_161_ = lean_usize_of_nat(v___x_151_);
v___x_162_ = ((size_t)1ULL);
v___x_163_ = lean_usize_sub(v___x_161_, v___x_162_);
v___x_164_ = lean_usize_land(v___x_160_, v___x_163_);
v___x_165_ = lean_array_uget_borrowed(v_x_143_, v___x_164_);
lean_inc(v___x_165_);
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 2, v___x_165_);
v___x_167_ = v___x_149_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_key_145_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_value_146_);
lean_ctor_set(v_reuseFailAlloc_170_, 2, v___x_165_);
v___x_167_ = v_reuseFailAlloc_170_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
lean_object* v___x_168_; 
v___x_168_ = lean_array_uset(v_x_143_, v___x_164_, v___x_167_);
v_x_143_ = v___x_168_;
v_x_144_ = v_tail_147_;
goto _start;
}
}
}
}
else
{
return v_x_143_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(lean_object* v_i_174_, lean_object* v_source_175_, lean_object* v_target_176_){
_start:
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = lean_array_get_size(v_source_175_);
v___x_178_ = lean_nat_dec_lt(v_i_174_, v___x_177_);
if (v___x_178_ == 0)
{
lean_dec_ref(v_source_175_);
lean_dec(v_i_174_);
return v_target_176_;
}
else
{
lean_object* v_xs_179_; lean_object* v_es_180_; lean_object* v___x_181_; lean_object* v_source_182_; lean_object* v_target_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v_xs_179_ = lean_ensure_exclusive_array(v_source_175_);
v_es_180_ = lean_array_fget_borrowed(v_xs_179_, v_i_174_);
v___x_181_ = lean_box(0);
v_source_182_ = lean_array_fset_exclusive_no_dec(v_xs_179_, v_i_174_, v___x_181_);
v_target_183_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_target_176_, v_es_180_);
v___x_184_ = lean_unsigned_to_nat(1u);
v___x_185_ = lean_nat_add(v_i_174_, v___x_184_);
lean_dec(v_i_174_);
v_i_174_ = v___x_185_;
v_source_175_ = v_source_182_;
v_target_176_ = v_target_183_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(lean_object* v_data_187_){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v_nbuckets_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_188_ = lean_array_get_size(v_data_187_);
v___x_189_ = lean_unsigned_to_nat(2u);
v_nbuckets_190_ = lean_nat_mul(v___x_188_, v___x_189_);
v___x_191_ = lean_unsigned_to_nat(0u);
v___x_192_ = lean_box(0);
v___x_193_ = lean_mk_array(v_nbuckets_190_, v___x_192_);
v___x_194_ = lean_array_propagate_mark(v_data_187_, v___x_193_);
v___x_195_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v___x_191_, v_data_187_, v___x_194_);
return v___x_195_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(lean_object* v_a_196_, lean_object* v_x_197_){
_start:
{
if (!lean_is_scalar(v_x_197_))
{
lean_object* v_key_199_; lean_object* v_tail_200_; uint8_t v___x_201_; 
v_key_199_ = lean_ctor_get(v_x_197_, 0);
v_tail_200_ = lean_ctor_get(v_x_197_, 2);
v___x_201_ = lean_name_eq(v_key_199_, v_a_196_);
if (v___x_201_ == 0)
{
v_x_197_ = v_tail_200_;
goto _start;
}
else
{
return v___x_201_;
}
}
else
{
uint8_t v___x_198_; 
v___x_198_ = 0;
return v___x_198_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg___boxed(lean_object* v_a_203_, lean_object* v_x_204_){
_start:
{
uint8_t v_res_205_; lean_object* v_r_206_; 
v_res_205_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_203_, v_x_204_);
lean_dec(v_x_204_);
lean_dec(v_a_203_);
v_r_206_ = lean_box(v_res_205_);
return v_r_206_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(lean_object* v_m_207_, lean_object* v_a_208_, lean_object* v_b_209_){
_start:
{
lean_object* v_size_210_; lean_object* v_buckets_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_257_; 
v_size_210_ = lean_ctor_get(v_m_207_, 0);
v_buckets_211_ = lean_ctor_get(v_m_207_, 1);
v_isSharedCheck_257_ = !lean_is_exclusive(v_m_207_);
if (v_isSharedCheck_257_ == 0)
{
v___x_213_ = v_m_207_;
v_isShared_214_ = v_isSharedCheck_257_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_buckets_211_);
lean_inc(v_size_210_);
lean_dec(v_m_207_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_257_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_215_; uint64_t v___y_217_; 
v___x_215_ = lean_array_get_size(v_buckets_211_);
if (lean_obj_tag(v_a_208_) == 0)
{
uint64_t v___x_255_; 
v___x_255_ = 1723ULL;
v___y_217_ = v___x_255_;
goto v___jp_216_;
}
else
{
uint64_t v_hash_256_; 
v_hash_256_ = lean_ctor_get_uint64(v_a_208_, sizeof(void*)*2);
v___y_217_ = v_hash_256_;
goto v___jp_216_;
}
v___jp_216_:
{
uint64_t v___x_218_; uint64_t v___x_219_; uint64_t v_fold_220_; uint64_t v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; size_t v___x_224_; size_t v___x_225_; size_t v___x_226_; size_t v___x_227_; size_t v___x_228_; lean_object* v_bkt_229_; uint8_t v___x_230_; 
v___x_218_ = 32ULL;
v___x_219_ = lean_uint64_shift_right(v___y_217_, v___x_218_);
v_fold_220_ = lean_uint64_xor(v___y_217_, v___x_219_);
v___x_221_ = 16ULL;
v___x_222_ = lean_uint64_shift_right(v_fold_220_, v___x_221_);
v___x_223_ = lean_uint64_xor(v_fold_220_, v___x_222_);
v___x_224_ = lean_uint64_to_usize(v___x_223_);
v___x_225_ = lean_usize_of_nat(v___x_215_);
v___x_226_ = ((size_t)1ULL);
v___x_227_ = lean_usize_sub(v___x_225_, v___x_226_);
v___x_228_ = lean_usize_land(v___x_224_, v___x_227_);
v_bkt_229_ = lean_array_uget_borrowed(v_buckets_211_, v___x_228_);
v___x_230_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_208_, v_bkt_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v_size_x27_232_; lean_object* v___x_233_; lean_object* v_buckets_x27_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_231_ = lean_unsigned_to_nat(1u);
v_size_x27_232_ = lean_nat_add(v_size_210_, v___x_231_);
lean_dec(v_size_210_);
lean_inc(v_bkt_229_);
v___x_233_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_233_, 0, v_a_208_);
lean_ctor_set(v___x_233_, 1, v_b_209_);
lean_ctor_set(v___x_233_, 2, v_bkt_229_);
v_buckets_x27_234_ = lean_array_uset(v_buckets_211_, v___x_228_, v___x_233_);
v___x_235_ = lean_unsigned_to_nat(4u);
v___x_236_ = lean_nat_mul(v_size_x27_232_, v___x_235_);
v___x_237_ = lean_unsigned_to_nat(3u);
v___x_238_ = lean_nat_div(v___x_236_, v___x_237_);
lean_dec(v___x_236_);
v___x_239_ = lean_array_get_size(v_buckets_x27_234_);
v___x_240_ = lean_nat_dec_le(v___x_238_, v___x_239_);
lean_dec(v___x_238_);
if (v___x_240_ == 0)
{
lean_object* v_val_241_; lean_object* v___x_243_; 
v_val_241_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_buckets_x27_234_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 1, v_val_241_);
lean_ctor_set(v___x_213_, 0, v_size_x27_232_);
v___x_243_ = v___x_213_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v_size_x27_232_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v_val_241_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
else
{
lean_object* v___x_246_; 
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 1, v_buckets_x27_234_);
lean_ctor_set(v___x_213_, 0, v_size_x27_232_);
v___x_246_ = v___x_213_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v_size_x27_232_);
lean_ctor_set(v_reuseFailAlloc_247_, 1, v_buckets_x27_234_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
return v___x_246_;
}
}
}
else
{
lean_object* v___x_248_; lean_object* v_buckets_x27_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_253_; 
lean_inc(v_bkt_229_);
v___x_248_ = lean_box(0);
v_buckets_x27_249_ = lean_array_uset(v_buckets_211_, v___x_228_, v___x_248_);
v___x_250_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_208_, v_b_209_, v_bkt_229_);
v___x_251_ = lean_array_uset(v_buckets_x27_249_, v___x_228_, v___x_250_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 1, v___x_251_);
v___x_253_ = v___x_213_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_size_210_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v___x_251_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(lean_object* v_a_258_, lean_object* v_b_259_, lean_object* v_x_260_){
_start:
{
if (!lean_is_scalar(v_x_260_))
{
lean_object* v_key_261_; lean_object* v_value_262_; lean_object* v_tail_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_275_; 
v_key_261_ = lean_ctor_get(v_x_260_, 0);
v_value_262_ = lean_ctor_get(v_x_260_, 1);
v_tail_263_ = lean_ctor_get(v_x_260_, 2);
v_isSharedCheck_275_ = !lean_is_exclusive(v_x_260_);
if (v_isSharedCheck_275_ == 0)
{
v___x_265_ = v_x_260_;
v_isShared_266_ = v_isSharedCheck_275_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_tail_263_);
lean_inc(v_value_262_);
lean_inc(v_key_261_);
lean_dec(v_x_260_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_275_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
uint8_t v___x_267_; 
v___x_267_ = lean_level_eq(v_key_261_, v_a_258_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_270_; 
v___x_268_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_258_, v_b_259_, v_tail_263_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 2, v___x_268_);
v___x_270_ = v___x_265_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_key_261_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_value_262_);
lean_ctor_set(v_reuseFailAlloc_271_, 2, v___x_268_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
else
{
lean_object* v___x_273_; 
lean_dec(v_value_262_);
lean_dec(v_key_261_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 1, v_b_259_);
lean_ctor_set(v___x_265_, 0, v_a_258_);
v___x_273_ = v___x_265_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v_a_258_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_b_259_);
lean_ctor_set(v_reuseFailAlloc_274_, 2, v_tail_263_);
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
else
{
lean_dec(v_b_259_);
lean_dec(v_a_258_);
return v_x_260_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(lean_object* v_x_276_, lean_object* v_x_277_){
_start:
{
if (!lean_is_scalar(v_x_277_))
{
lean_object* v_key_278_; lean_object* v_value_279_; lean_object* v_tail_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_303_; 
v_key_278_ = lean_ctor_get(v_x_277_, 0);
v_value_279_ = lean_ctor_get(v_x_277_, 1);
v_tail_280_ = lean_ctor_get(v_x_277_, 2);
v_isSharedCheck_303_ = !lean_is_exclusive(v_x_277_);
if (v_isSharedCheck_303_ == 0)
{
v___x_282_ = v_x_277_;
v_isShared_283_ = v_isSharedCheck_303_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_tail_280_);
lean_inc(v_value_279_);
lean_inc(v_key_278_);
lean_dec(v_x_277_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_303_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; uint64_t v___x_285_; uint64_t v___x_286_; uint64_t v___x_287_; uint64_t v_fold_288_; uint64_t v___x_289_; uint64_t v___x_290_; uint64_t v___x_291_; size_t v___x_292_; size_t v___x_293_; size_t v___x_294_; size_t v___x_295_; size_t v___x_296_; lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_284_ = lean_array_get_size(v_x_276_);
v___x_285_ = l_Lean_Level_hash(v_key_278_);
v___x_286_ = 32ULL;
v___x_287_ = lean_uint64_shift_right(v___x_285_, v___x_286_);
v_fold_288_ = lean_uint64_xor(v___x_285_, v___x_287_);
v___x_289_ = 16ULL;
v___x_290_ = lean_uint64_shift_right(v_fold_288_, v___x_289_);
v___x_291_ = lean_uint64_xor(v_fold_288_, v___x_290_);
v___x_292_ = lean_uint64_to_usize(v___x_291_);
v___x_293_ = lean_usize_of_nat(v___x_284_);
v___x_294_ = ((size_t)1ULL);
v___x_295_ = lean_usize_sub(v___x_293_, v___x_294_);
v___x_296_ = lean_usize_land(v___x_292_, v___x_295_);
v___x_297_ = lean_array_uget_borrowed(v_x_276_, v___x_296_);
lean_inc(v___x_297_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 2, v___x_297_);
v___x_299_ = v___x_282_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_key_278_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_value_279_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v___x_297_);
v___x_299_ = v_reuseFailAlloc_302_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_300_; 
v___x_300_ = lean_array_uset(v_x_276_, v___x_296_, v___x_299_);
v_x_276_ = v___x_300_;
v_x_277_ = v_tail_280_;
goto _start;
}
}
}
else
{
return v_x_276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(lean_object* v_i_304_, lean_object* v_source_305_, lean_object* v_target_306_){
_start:
{
lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = lean_array_get_size(v_source_305_);
v___x_308_ = lean_nat_dec_lt(v_i_304_, v___x_307_);
if (v___x_308_ == 0)
{
lean_dec_ref(v_source_305_);
lean_dec(v_i_304_);
return v_target_306_;
}
else
{
lean_object* v_xs_309_; lean_object* v_es_310_; lean_object* v___x_311_; lean_object* v_source_312_; lean_object* v_target_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v_xs_309_ = lean_ensure_exclusive_array(v_source_305_);
v_es_310_ = lean_array_fget_borrowed(v_xs_309_, v_i_304_);
v___x_311_ = lean_box(0);
v_source_312_ = lean_array_fset_exclusive_no_dec(v_xs_309_, v_i_304_, v___x_311_);
v_target_313_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_target_306_, v_es_310_);
v___x_314_ = lean_unsigned_to_nat(1u);
v___x_315_ = lean_nat_add(v_i_304_, v___x_314_);
lean_dec(v_i_304_);
v_i_304_ = v___x_315_;
v_source_305_ = v_source_312_;
v_target_306_ = v_target_313_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(lean_object* v_data_317_){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v_nbuckets_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_318_ = lean_array_get_size(v_data_317_);
v___x_319_ = lean_unsigned_to_nat(2u);
v_nbuckets_320_ = lean_nat_mul(v___x_318_, v___x_319_);
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = lean_box(0);
v___x_323_ = lean_mk_array(v_nbuckets_320_, v___x_322_);
v___x_324_ = lean_array_propagate_mark(v_data_317_, v___x_323_);
v___x_325_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v___x_321_, v_data_317_, v___x_324_);
return v___x_325_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(lean_object* v_a_326_, lean_object* v_x_327_){
_start:
{
if (!lean_is_scalar(v_x_327_))
{
lean_object* v_key_329_; lean_object* v_tail_330_; uint8_t v___x_331_; 
v_key_329_ = lean_ctor_get(v_x_327_, 0);
v_tail_330_ = lean_ctor_get(v_x_327_, 2);
v___x_331_ = lean_level_eq(v_key_329_, v_a_326_);
if (v___x_331_ == 0)
{
v_x_327_ = v_tail_330_;
goto _start;
}
else
{
return v___x_331_;
}
}
else
{
uint8_t v___x_328_; 
v___x_328_ = 0;
return v___x_328_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg___boxed(lean_object* v_a_333_, lean_object* v_x_334_){
_start:
{
uint8_t v_res_335_; lean_object* v_r_336_; 
v_res_335_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_333_, v_x_334_);
lean_dec(v_x_334_);
lean_dec(v_a_333_);
v_r_336_ = lean_box(v_res_335_);
return v_r_336_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(lean_object* v_m_337_, lean_object* v_a_338_, lean_object* v_b_339_){
_start:
{
lean_object* v_size_340_; lean_object* v_buckets_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_384_; 
v_size_340_ = lean_ctor_get(v_m_337_, 0);
v_buckets_341_ = lean_ctor_get(v_m_337_, 1);
v_isSharedCheck_384_ = !lean_is_exclusive(v_m_337_);
if (v_isSharedCheck_384_ == 0)
{
v___x_343_ = v_m_337_;
v_isShared_344_ = v_isSharedCheck_384_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_buckets_341_);
lean_inc(v_size_340_);
lean_dec(v_m_337_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_384_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_345_; uint64_t v___x_346_; uint64_t v___x_347_; uint64_t v___x_348_; uint64_t v_fold_349_; uint64_t v___x_350_; uint64_t v___x_351_; uint64_t v___x_352_; size_t v___x_353_; size_t v___x_354_; size_t v___x_355_; size_t v___x_356_; size_t v___x_357_; lean_object* v_bkt_358_; uint8_t v___x_359_; 
v___x_345_ = lean_array_get_size(v_buckets_341_);
v___x_346_ = l_Lean_Level_hash(v_a_338_);
v___x_347_ = 32ULL;
v___x_348_ = lean_uint64_shift_right(v___x_346_, v___x_347_);
v_fold_349_ = lean_uint64_xor(v___x_346_, v___x_348_);
v___x_350_ = 16ULL;
v___x_351_ = lean_uint64_shift_right(v_fold_349_, v___x_350_);
v___x_352_ = lean_uint64_xor(v_fold_349_, v___x_351_);
v___x_353_ = lean_uint64_to_usize(v___x_352_);
v___x_354_ = lean_usize_of_nat(v___x_345_);
v___x_355_ = ((size_t)1ULL);
v___x_356_ = lean_usize_sub(v___x_354_, v___x_355_);
v___x_357_ = lean_usize_land(v___x_353_, v___x_356_);
v_bkt_358_ = lean_array_uget_borrowed(v_buckets_341_, v___x_357_);
v___x_359_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_338_, v_bkt_358_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; lean_object* v_size_x27_361_; lean_object* v___x_362_; lean_object* v_buckets_x27_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
v___x_360_ = lean_unsigned_to_nat(1u);
v_size_x27_361_ = lean_nat_add(v_size_340_, v___x_360_);
lean_dec(v_size_340_);
lean_inc(v_bkt_358_);
v___x_362_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_362_, 0, v_a_338_);
lean_ctor_set(v___x_362_, 1, v_b_339_);
lean_ctor_set(v___x_362_, 2, v_bkt_358_);
v_buckets_x27_363_ = lean_array_uset(v_buckets_341_, v___x_357_, v___x_362_);
v___x_364_ = lean_unsigned_to_nat(4u);
v___x_365_ = lean_nat_mul(v_size_x27_361_, v___x_364_);
v___x_366_ = lean_unsigned_to_nat(3u);
v___x_367_ = lean_nat_div(v___x_365_, v___x_366_);
lean_dec(v___x_365_);
v___x_368_ = lean_array_get_size(v_buckets_x27_363_);
v___x_369_ = lean_nat_dec_le(v___x_367_, v___x_368_);
lean_dec(v___x_367_);
if (v___x_369_ == 0)
{
lean_object* v_val_370_; lean_object* v___x_372_; 
v_val_370_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_buckets_x27_363_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 1, v_val_370_);
lean_ctor_set(v___x_343_, 0, v_size_x27_361_);
v___x_372_ = v___x_343_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_size_x27_361_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_val_370_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
else
{
lean_object* v___x_375_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 1, v_buckets_x27_363_);
lean_ctor_set(v___x_343_, 0, v_size_x27_361_);
v___x_375_ = v___x_343_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v_size_x27_361_);
lean_ctor_set(v_reuseFailAlloc_376_, 1, v_buckets_x27_363_);
v___x_375_ = v_reuseFailAlloc_376_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
return v___x_375_;
}
}
}
else
{
lean_object* v___x_377_; lean_object* v_buckets_x27_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_382_; 
lean_inc(v_bkt_358_);
v___x_377_ = lean_box(0);
v_buckets_x27_378_ = lean_array_uset(v_buckets_341_, v___x_357_, v___x_377_);
v___x_379_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_338_, v_b_339_, v_bkt_358_);
v___x_380_ = lean_array_uset(v_buckets_x27_378_, v___x_357_, v___x_379_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 1, v___x_380_);
v___x_382_ = v___x_343_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_size_340_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v___x_380_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_385_ = lean_box(0);
v___x_386_ = lean_unsigned_to_nat(524288u);
v___x_387_ = lean_mk_array(v___x_386_, v___x_385_);
return v___x_387_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_388_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__0, &l_LeanExport_M_run___redArg___closed__0_once, _init_l_LeanExport_M_run___redArg___closed__0);
v___x_389_ = lean_unsigned_to_nat(0u);
v___x_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
lean_ctor_set(v___x_390_, 1, v___x_388_);
return v___x_390_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_391_ = lean_unsigned_to_nat(0u);
v___x_392_ = lean_box(0);
v___x_393_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__1, &l_LeanExport_M_run___redArg___closed__1_once, _init_l_LeanExport_M_run___redArg___closed__1);
v___x_394_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v___x_393_, v___x_392_, v___x_391_);
return v___x_394_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_395_ = lean_box(0);
v___x_396_ = lean_unsigned_to_nat(2048u);
v___x_397_ = lean_mk_array(v___x_396_, v___x_395_);
return v___x_397_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__4(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__3, &l_LeanExport_M_run___redArg___closed__3_once, _init_l_LeanExport_M_run___redArg___closed__3);
v___x_399_ = lean_unsigned_to_nat(0u);
v___x_400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set(v___x_400_, 1, v___x_398_);
return v___x_400_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__5(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_401_ = lean_unsigned_to_nat(0u);
v___x_402_ = lean_box(0);
v___x_403_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__4, &l_LeanExport_M_run___redArg___closed__4_once, _init_l_LeanExport_M_run___redArg___closed__4);
v___x_404_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v___x_403_, v___x_402_, v___x_401_);
return v___x_404_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__6(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_box(0);
v___x_406_ = lean_unsigned_to_nat(16777216u);
v___x_407_ = lean_mk_array(v___x_406_, v___x_405_);
return v___x_407_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__7(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__6, &l_LeanExport_M_run___redArg___closed__6_once, _init_l_LeanExport_M_run___redArg___closed__6);
v___x_409_ = lean_unsigned_to_nat(0u);
v___x_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
lean_ctor_set(v___x_410_, 1, v___x_408_);
return v___x_410_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__8(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_411_ = lean_box(0);
v___x_412_ = lean_unsigned_to_nat(16u);
v___x_413_ = lean_mk_array(v___x_412_, v___x_411_);
return v___x_413_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__9(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_414_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__8, &l_LeanExport_M_run___redArg___closed__8_once, _init_l_LeanExport_M_run___redArg___closed__8);
v___x_415_ = lean_unsigned_to_nat(0u);
v___x_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
lean_ctor_set(v___x_416_, 1, v___x_414_);
return v___x_416_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__10(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_417_ = lean_box(0);
v___x_418_ = lean_unsigned_to_nat(262144u);
v___x_419_ = lean_mk_array(v___x_418_, v___x_417_);
return v___x_419_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__11(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_420_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__10, &l_LeanExport_M_run___redArg___closed__10_once, _init_l_LeanExport_M_run___redArg___closed__10);
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
lean_ctor_set(v___x_422_, 1, v___x_420_);
return v___x_422_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__12(void){
_start:
{
lean_object* v___x_423_; uint8_t v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_423_ = lean_box(1);
v___x_424_ = 0;
v___x_425_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__11, &l_LeanExport_M_run___redArg___closed__11_once, _init_l_LeanExport_M_run___redArg___closed__11);
v___x_426_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__9, &l_LeanExport_M_run___redArg___closed__9_once, _init_l_LeanExport_M_run___redArg___closed__9);
v___x_427_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__7, &l_LeanExport_M_run___redArg___closed__7_once, _init_l_LeanExport_M_run___redArg___closed__7);
v___x_428_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__5, &l_LeanExport_M_run___redArg___closed__5_once, _init_l_LeanExport_M_run___redArg___closed__5);
v___x_429_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__2, &l_LeanExport_M_run___redArg___closed__2_once, _init_l_LeanExport_M_run___redArg___closed__2);
v___x_430_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_428_);
lean_ctor_set(v___x_430_, 2, v___x_427_);
lean_ctor_set(v___x_430_, 3, v___x_426_);
lean_ctor_set(v___x_430_, 4, v___x_425_);
lean_ctor_set(v___x_430_, 5, v___x_423_);
lean_ctor_set_uint8(v___x_430_, sizeof(void*)*6, v___x_424_);
lean_ctor_set_uint8(v___x_430_, sizeof(void*)*6 + 1, v___x_424_);
lean_ctor_set_uint8(v___x_430_, sizeof(void*)*6 + 2, v___x_424_);
return v___x_430_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_M_run___redArg(lean_object* v_env_431_, lean_object* v_act_432_){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_434_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0, &l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0_once, _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0);
v___x_435_ = lean_st_mk_ref(v___x_434_);
lean_inc(v___x_435_);
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v_env_431_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
v___x_437_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__12, &l_LeanExport_M_run___redArg___closed__12_once, _init_l_LeanExport_M_run___redArg___closed__12);
v___x_438_ = lean_apply_3(v_act_432_, v___x_436_, v___x_437_, lean_box(0));
if (lean_ptr_tag(v___x_438_) == 0)
{
lean_object* v_a_439_; lean_object* v_fst_440_; lean_object* v___y_441_; uint8_t v___y_442_; 
v_a_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_439_);
lean_dec_ref_known(v___x_438_, 1);
v_fst_440_ = lean_ctor_get(v_a_439_, 0);
lean_inc(v_fst_440_);
lean_dec(v_a_439_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v___x_435_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
lean_dec(v___x_435_);
if (v___y_442_ == 0)
{
lean_object* v___x_443_; lean_object* v_flush_444_; lean_object* v___x_445_; 
lean_dec(v___y_441_);
v___x_443_ = lean_get_stdout();
v_flush_444_ = lean_ctor_get(v___x_443_, 0);
lean_inc_ref(v_flush_444_);
lean_dec_ref(v___x_443_);
v___x_445_ = lean_apply_1(v_flush_444_, lean_box(0));
if (lean_ptr_tag(v___x_445_) == 0)
{
uint8_t v_tag_446_; 
lean_dec_ref_known(v___x_445_, 1);
v_tag_446_ = 0;
struct lean_results_1 _res = {v_fst_440_, v_tag_446_};
return _res;
}
else
{
lean_object* v_a_447_; uint8_t v_tag_448_; 
lean_dec(v_fst_440_);
v_a_447_ = lean_ctor_get(v___x_445_, 0);
lean_inc(v_a_447_);
lean_dec_ref_known(v___x_445_, 1);
v_tag_448_ = 1;
struct lean_results_1 _res = {v_a_447_, v_tag_448_};
return _res;
}
}
else
{
uint8_t v_tag_449_; 
lean_dec(v_fst_440_);
v_tag_449_ = 1;
struct lean_results_1 _res = {v___y_441_, v_tag_449_};
return _res;
}
}
else
{
lean_object* v_a_450_; uint8_t v_tag_451_; 
lean_dec(v___x_435_);
v_a_450_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_438_, 1);
v_tag_451_ = 1;
struct lean_results_1 _res = {v_a_450_, v_tag_451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg___boxed(lean_object* v_env_452_, lean_object* v_act_453_, lean_object* v_a_454_){
_start:
{
lean_object* v_res_455_; 
{
struct lean_results_1 _res = l_LeanExport_M_run___redArg(v_env_452_, v_act_453_);
v_res_455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_455_, 0, _res.v0);
}
return v_res_455_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_M_run(lean_object* v_00_u03b1_456_, lean_object* v_env_457_, lean_object* v_act_458_){
_start:
{
return l_LeanExport_M_run___redArg(v_env_457_, v_act_458_);
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___boxed(lean_object* v_00_u03b1_462_, lean_object* v_env_463_, lean_object* v_act_464_, lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
{
struct lean_results_1 _res = l_LeanExport_M_run(v_00_u03b1_462_, v_env_463_, v_act_464_);
v_res_466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_466_, 0, _res.v0);
}
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0(lean_object* v_00_u03b2_467_, lean_object* v_m_468_, lean_object* v_a_469_, lean_object* v_b_470_){
_start:
{
lean_object* v___x_471_; 
v___x_471_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_m_468_, v_a_469_, v_b_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1(lean_object* v_00_u03b2_472_, lean_object* v_m_473_, lean_object* v_a_474_, lean_object* v_b_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_m_473_, v_a_474_, v_b_475_);
return v___x_476_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(lean_object* v_00_u03b2_477_, lean_object* v_a_478_, lean_object* v_x_479_){
_start:
{
uint8_t v___x_480_; 
v___x_480_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_478_, v_x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___boxed(lean_object* v_00_u03b2_481_, lean_object* v_a_482_, lean_object* v_x_483_){
_start:
{
uint8_t v_res_484_; lean_object* v_r_485_; 
v_res_484_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(v_00_u03b2_481_, v_a_482_, v_x_483_);
lean_dec(v_x_483_);
lean_dec(v_a_482_);
v_r_485_ = lean_box(v_res_484_);
return v_r_485_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1(lean_object* v_00_u03b2_486_, lean_object* v_data_487_){
_start:
{
lean_object* v___x_488_; 
v___x_488_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_data_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2(lean_object* v_00_u03b2_489_, lean_object* v_a_490_, lean_object* v_b_491_, lean_object* v_x_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_490_, v_b_491_, v_x_492_);
return v___x_493_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(lean_object* v_00_u03b2_494_, lean_object* v_a_495_, lean_object* v_x_496_){
_start:
{
uint8_t v___x_497_; 
v___x_497_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_495_, v_x_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___boxed(lean_object* v_00_u03b2_498_, lean_object* v_a_499_, lean_object* v_x_500_){
_start:
{
uint8_t v_res_501_; lean_object* v_r_502_; 
v_res_501_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(v_00_u03b2_498_, v_a_499_, v_x_500_);
lean_dec(v_x_500_);
lean_dec(v_a_499_);
v_r_502_ = lean_box(v_res_501_);
return v_r_502_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5(lean_object* v_00_u03b2_503_, lean_object* v_data_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_data_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6(lean_object* v_00_u03b2_506_, lean_object* v_a_507_, lean_object* v_b_508_, lean_object* v_x_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_507_, v_b_508_, v_x_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_511_, lean_object* v_i_512_, lean_object* v_source_513_, lean_object* v_target_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v_i_512_, v_source_513_, v_target_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7(lean_object* v_00_u03b2_516_, lean_object* v_i_517_, lean_object* v_source_518_, lean_object* v_target_519_){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v_i_517_, v_source_518_, v_target_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_521_, lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_x_522_, v_x_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_525_, lean_object* v_x_526_, lean_object* v_x_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_x_526_, v_x_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(lean_object* v_val_529_, lean_object* v_x_530_){
_start:
{
if (!lean_is_scalar(v_x_530_))
{
lean_object* v_toConstantVal_536_; lean_object* v_val_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_546_; 
v_toConstantVal_536_ = lean_ctor_get(v_val_529_, 0);
lean_inc_ref(v_toConstantVal_536_);
lean_dec_ref(v_val_529_);
v_val_537_ = lean_ctor_get(v_x_530_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v_x_530_);
if (v_isSharedCheck_546_ == 0)
{
v___x_539_ = v_x_530_;
v_isShared_540_ = v_isSharedCheck_546_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_val_537_);
lean_dec(v_x_530_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_546_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v_name_541_; lean_object* v___x_542_; lean_object* v___x_544_; 
v_name_541_ = lean_ctor_get(v_toConstantVal_536_, 0);
lean_inc(v_name_541_);
lean_dec_ref(v_toConstantVal_536_);
v___x_542_ = l_Lean_NameSet_insert(v_val_537_, v_name_541_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___x_542_);
v___x_544_ = v___x_539_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v___x_542_);
v___x_544_ = v_reuseFailAlloc_545_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
return v___x_544_;
}
}
}
else
{
lean_object* v_toConstantVal_531_; lean_object* v_name_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_toConstantVal_531_ = lean_ctor_get(v_val_529_, 0);
lean_inc_ref(v_toConstantVal_531_);
lean_dec_ref(v_val_529_);
v_name_532_ = lean_ctor_get(v_toConstantVal_531_, 0);
lean_inc(v_name_532_);
lean_dec_ref(v_toConstantVal_531_);
v___x_533_ = l_Lean_NameSet_empty;
v___x_534_ = l_Lean_NameSet_insert(v___x_533_, v_name_532_);
v___x_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_535_, 0, v___x_534_);
return v___x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(lean_object* v_val_547_, lean_object* v_k_548_, lean_object* v_t_549_){
_start:
{
if (!lean_is_scalar(v_t_549_))
{
lean_object* v_size_550_; lean_object* v_k_551_; lean_object* v_v_552_; lean_object* v_l_553_; lean_object* v_r_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_569_; 
v_size_550_ = lean_ctor_get(v_t_549_, 0);
v_k_551_ = lean_ctor_get(v_t_549_, 1);
v_v_552_ = lean_ctor_get(v_t_549_, 2);
v_l_553_ = lean_ctor_get(v_t_549_, 3);
v_r_554_ = lean_ctor_get(v_t_549_, 4);
v_isSharedCheck_569_ = !lean_is_exclusive(v_t_549_);
if (v_isSharedCheck_569_ == 0)
{
v___x_556_ = v_t_549_;
v_isShared_557_ = v_isSharedCheck_569_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_r_554_);
lean_inc(v_l_553_);
lean_inc(v_v_552_);
lean_inc(v_k_551_);
lean_inc(v_size_550_);
lean_dec(v_t_549_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_569_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
uint8_t v___x_558_; 
v___x_558_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_548_, v_k_551_);
switch(v___x_558_)
{
case 0:
{
lean_object* v_impl_559_; lean_object* v___x_560_; 
lean_del_object(v___x_556_);
lean_dec(v_size_550_);
v_impl_559_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_547_, v_k_548_, v_l_553_);
v___x_560_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_551_, v_v_552_, v_impl_559_, v_r_554_);
return v___x_560_;
}
case 1:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v_val_563_; lean_object* v___x_565_; 
lean_dec(v_k_551_);
v___x_561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_561_, 0, v_v_552_);
v___x_562_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_547_, v___x_561_);
v_val_563_ = lean_ctor_get(v___x_562_, 0);
lean_inc(v_val_563_);
lean_dec(v___x_562_);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 2, v_val_563_);
lean_ctor_set(v___x_556_, 1, v_k_548_);
v___x_565_ = v___x_556_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v_size_550_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v_k_548_);
lean_ctor_set(v_reuseFailAlloc_566_, 2, v_val_563_);
lean_ctor_set(v_reuseFailAlloc_566_, 3, v_l_553_);
lean_ctor_set(v_reuseFailAlloc_566_, 4, v_r_554_);
v___x_565_ = v_reuseFailAlloc_566_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
return v___x_565_;
}
}
case 2:
{
lean_object* v_impl_567_; lean_object* v___x_568_; 
lean_del_object(v___x_556_);
lean_dec(v_size_550_);
v_impl_567_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_547_, v_k_548_, v_r_554_);
v___x_568_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_551_, v_v_552_, v_l_553_, v_impl_567_);
return v___x_568_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v_val_572_; lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_570_ = lean_box(0);
v___x_571_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_547_, v___x_570_);
v_val_572_ = lean_ctor_get(v___x_571_, 0);
lean_inc(v_val_572_);
lean_dec(v___x_571_);
v___x_573_ = lean_unsigned_to_nat(1u);
v___x_574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_574_, 0, v___x_573_);
lean_ctor_set(v___x_574_, 1, v_k_548_);
lean_ctor_set(v___x_574_, 2, v_val_572_);
lean_ctor_set(v___x_574_, 3, v_t_549_);
lean_ctor_set(v___x_574_, 4, v_t_549_);
return v___x_574_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(lean_object* v_val_575_, lean_object* v_as_x27_576_, lean_object* v_b_577_, lean_object* v___y_578_){
_start:
{
if (!lean_is_scalar(v_as_x27_576_))
{
lean_object* v_head_582_; lean_object* v_tail_583_; lean_object* v___x_584_; 
v_head_582_ = lean_ctor_get(v_as_x27_576_, 0);
v_tail_583_ = lean_ctor_get(v_as_x27_576_, 1);
lean_inc(v_head_582_);
lean_inc_ref(v_val_575_);
v___x_584_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_575_, v_head_582_, v_b_577_);
v_as_x27_576_ = v_tail_583_;
v_b_577_ = v___x_584_;
goto _start;
}
else
{
lean_object* v___x_580_; uint8_t v_tag_581_; 
lean_dec_ref(v_val_575_);
v___x_580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_580_, 0, v_b_577_);
lean_ctor_set(v___x_580_, 1, v___y_578_);
v_tag_581_ = 0;
struct lean_results_1 _res = {v___x_580_, v_tag_581_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg___boxed(lean_object* v_val_587_, lean_object* v_as_x27_588_, lean_object* v_b_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_587_, v_as_x27_588_, v_b_589_, v___y_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec(v_as_x27_588_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_initState___lam__0(lean_object* v_n_593_, lean_object* v_v_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_){
_start:
{
lean_object* v_a_600_; lean_object* v_snd_601_; 
if (lean_ptr_tag(v_v_594_) == 7)
{
lean_object* v_val_607_; lean_object* v_all_608_; lean_object* v___y_609_; uint8_t v___y_610_; lean_object* v_fst_611_; lean_object* v_snd_612_; 
v_val_607_ = lean_ctor_get(v_v_594_, 0);
lean_inc_ref(v_val_607_);
lean_dec_ref_known(v_v_594_, 1);
v_all_608_ = lean_ctor_get(v_val_607_, 1);
lean_inc(v_all_608_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_607_, v_all_608_, v___y_595_, v___y_597_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
lean_dec(v_all_608_);
v_fst_611_ = lean_ctor_get(v___y_609_, 0);
lean_inc(v_fst_611_);
v_snd_612_ = lean_ctor_get(v___y_609_, 1);
lean_inc(v_snd_612_);
lean_dec(v___y_609_);
v_a_600_ = v_fst_611_;
v_snd_601_ = v_snd_612_;
goto v___jp_599_;
}
else
{
lean_dec_ref(v_v_594_);
v_a_600_ = v___y_595_;
v_snd_601_ = v___y_597_;
goto v___jp_599_;
}
v___jp_599_:
{
lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v_tag_606_; 
v___x_602_ = lean_box(0);
v___x_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
lean_ctor_set(v___x_603_, 1, v_a_600_);
v___x_604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_604_, 0, v___x_603_);
v___x_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
lean_ctor_set(v___x_605_, 1, v_snd_601_);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0___boxed(lean_object* v_n_613_, lean_object* v_v_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l_LeanExport_initState___lam__0(v_n_613_, v_v_614_, v___y_615_, v___y_616_, v___y_617_);
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
lean_dec_ref(v___y_616_);
lean_dec(v_n_613_);
return v_res_619_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__2(lean_object* v_x_621_){
_start:
{
if (!lean_is_scalar(v_x_621_))
{
lean_object* v_head_623_; lean_object* v_tail_624_; lean_object* v___x_625_; uint8_t v___x_626_; 
v_head_623_ = lean_ctor_get(v_x_621_, 0);
v_tail_624_ = lean_ctor_get(v_x_621_, 1);
v___x_625_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__2___closed__0));
v___x_626_ = lean_string_dec_eq(v_head_623_, v___x_625_);
if (v___x_626_ == 0)
{
v_x_621_ = v_tail_624_;
goto _start;
}
else
{
return v___x_626_;
}
}
else
{
uint8_t v___x_622_; 
v___x_622_ = 0;
return v___x_622_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__2___boxed(lean_object* v_x_628_){
_start:
{
uint8_t v_res_629_; lean_object* v_r_630_; 
v_res_629_ = l_List_any___at___00LeanExport_initState_spec__2(v_x_628_);
lean_dec(v_x_628_);
v_r_630_ = lean_box(v_res_629_);
return v_r_630_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__0(lean_object* v_x_632_){
_start:
{
if (!lean_is_scalar(v_x_632_))
{
lean_object* v_head_634_; lean_object* v_tail_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
v_head_634_ = lean_ctor_get(v_x_632_, 0);
v_tail_635_ = lean_ctor_get(v_x_632_, 1);
v___x_636_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__0___closed__0));
v___x_637_ = lean_string_dec_eq(v_head_634_, v___x_636_);
if (v___x_637_ == 0)
{
v_x_632_ = v_tail_635_;
goto _start;
}
else
{
return v___x_637_;
}
}
else
{
uint8_t v___x_633_; 
v___x_633_ = 0;
return v___x_633_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__0___boxed(lean_object* v_x_639_){
_start:
{
uint8_t v_res_640_; lean_object* v_r_641_; 
v_res_640_ = l_List_any___at___00LeanExport_initState_spec__0(v_x_639_);
lean_dec(v_x_639_);
v_r_641_ = lean_box(v_res_640_);
return v_r_641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(lean_object* v_t_642_, lean_object* v_f_643_, lean_object* v_init_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
switch(lean_ptr_tag(v_t_642_))
{
case 0:
{
lean_object* v_key_649_; lean_object* v_val_650_; lean_object* v___x_651_; 
v_key_649_ = lean_ctor_get(v_t_642_, 0);
lean_inc(v_key_649_);
v_val_650_ = lean_ctor_get(v_t_642_, 1);
lean_inc(v_val_650_);
lean_dec_ref_known(v_t_642_, 2);
lean_inc_ref(v___y_646_);
v___x_651_ = lean_apply_7(v_f_643_, v_init_644_, v_key_649_, v_val_650_, v___y_645_, v___y_646_, v___y_647_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_651_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_651_);
lean_dec_ref(v___x_651_);
return _res;
}
case 1:
{
lean_object* v_children_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_669_; 
v_children_652_ = lean_ctor_get(v_t_642_, 1);
v_isSharedCheck_669_ = !lean_is_exclusive(v_t_642_);
if (v_isSharedCheck_669_ == 0)
{
lean_object* v_unused_670_; 
v_unused_670_ = lean_ctor_get(v_t_642_, 0);
lean_dec(v_unused_670_);
v___x_654_ = v_t_642_;
v_isShared_655_ = v_isSharedCheck_669_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_children_652_);
lean_dec(v_t_642_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_669_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___x_657_; uint8_t v___x_658_; 
v___x_656_ = lean_unsigned_to_nat(0u);
v___x_657_ = lean_array_get_size(v_children_652_);
v___x_658_ = lean_nat_dec_lt(v___x_656_, v___x_657_);
if (v___x_658_ == 0)
{
lean_object* v___x_660_; 
lean_dec_ref(v_children_652_);
lean_dec_ref(v_f_643_);
if (v_isShared_655_ == 0)
{
lean_ctor_set_tag(v___x_654_, 0);
lean_ctor_set(v___x_654_, 1, v___y_645_);
lean_ctor_set(v___x_654_, 0, v_init_644_);
v___x_660_ = v___x_654_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_init_644_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v___y_645_);
v___x_660_ = v_reuseFailAlloc_664_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v_tag_663_; 
v___x_661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_661_, 0, v___x_660_);
v___x_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_662_, 0, v___x_661_);
lean_ctor_set(v___x_662_, 1, v___y_647_);
v_tag_663_ = 0;
struct lean_results_1 _res = {v___x_662_, v_tag_663_};
return _res;
}
}
else
{
size_t v___x_665_; size_t v___x_666_; lean_object* v___y_667_; uint8_t v___y_668_; 
lean_del_object(v___x_654_);
v___x_665_ = ((size_t)0ULL);
v___x_666_ = lean_usize_of_nat(v___x_657_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_643_, v_children_652_, v___x_665_, v___x_666_, v_init_644_, v___y_645_, v___y_646_, v___y_647_);
v___y_667_ = _res.v0;
v___y_668_ = _res.v1;
}
lean_dec_ref(v_children_652_);
struct lean_results_1 _res = {v___y_667_, v___y_668_};
return _res;
}
}
}
case 2:
{
lean_object* v_key_671_; lean_object* v_val_672_; lean_object* v_children_673_; lean_object* v___x_674_; 
v_key_671_ = lean_ctor_get(v_t_642_, 0);
lean_inc(v_key_671_);
v_val_672_ = lean_ctor_get(v_t_642_, 1);
lean_inc(v_val_672_);
v_children_673_ = lean_ctor_get(v_t_642_, 2);
lean_inc_ref(v_children_673_);
lean_dec_ref_known(v_t_642_, 3);
lean_inc_ref(v_f_643_);
lean_inc_ref(v___y_646_);
v___x_674_ = lean_apply_7(v_f_643_, v_init_644_, v_key_671_, v_val_672_, v___y_645_, v___y_646_, v___y_647_, lean_box(0));
if (lean_ptr_tag(v___x_674_) == 0)
{
lean_object* v_a_675_; lean_object* v_fst_676_; 
v_a_675_ = lean_ctor_get(v___x_674_, 0);
lean_inc(v_a_675_);
v_fst_676_ = lean_ctor_get(v_a_675_, 0);
if (lean_obj_tag(v_fst_676_) == 0)
{
lean_dec(v_a_675_);
lean_dec_ref(v_children_673_);
lean_dec_ref(v_f_643_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_674_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_674_);
lean_dec_ref(v___x_674_);
return _res;
}
else
{
lean_object* v_a_677_; lean_object* v_snd_678_; lean_object* v_fst_679_; lean_object* v_snd_680_; lean_object* v___x_681_; lean_object* v___x_682_; uint8_t v___x_683_; 
v_a_677_ = lean_ctor_get(v_fst_676_, 0);
lean_inc(v_a_677_);
v_snd_678_ = lean_ctor_get(v_a_675_, 1);
lean_inc(v_snd_678_);
lean_dec(v_a_675_);
v_fst_679_ = lean_ctor_get(v_a_677_, 0);
lean_inc(v_fst_679_);
v_snd_680_ = lean_ctor_get(v_a_677_, 1);
lean_inc(v_snd_680_);
lean_dec(v_a_677_);
v___x_681_ = lean_unsigned_to_nat(0u);
v___x_682_ = lean_array_get_size(v_children_673_);
v___x_683_ = lean_nat_dec_lt(v___x_681_, v___x_682_);
if (v___x_683_ == 0)
{
lean_dec(v_snd_680_);
lean_dec(v_fst_679_);
lean_dec(v_snd_678_);
lean_dec_ref(v_children_673_);
lean_dec_ref(v_f_643_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_674_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_674_);
lean_dec_ref(v___x_674_);
return _res;
}
else
{
size_t v___x_684_; size_t v___x_685_; lean_object* v___y_686_; uint8_t v___y_687_; 
lean_dec_ref_known(v___x_674_, 1);
v___x_684_ = ((size_t)0ULL);
v___x_685_ = lean_usize_of_nat(v___x_682_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_643_, v_children_673_, v___x_684_, v___x_685_, v_fst_679_, v_snd_680_, v___y_646_, v_snd_678_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
lean_dec_ref(v_children_673_);
struct lean_results_1 _res = {v___y_686_, v___y_687_};
return _res;
}
}
}
else
{
lean_dec_ref(v_children_673_);
lean_dec_ref(v_f_643_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_674_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_674_);
lean_dec_ref(v___x_674_);
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(lean_object* v_f_688_, lean_object* v_as_689_, size_t v_i_690_, size_t v_stop_691_, lean_object* v_b_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
uint8_t v___x_697_; 
v___x_697_ = lean_usize_dec_eq(v_i_690_, v_stop_691_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___y_699_; uint8_t v___y_700_; 
v___x_698_ = lean_array_uget_borrowed(v_as_689_, v_i_690_);
lean_inc_ref(v_f_688_);
lean_inc(v___x_698_);
{
struct lean_results_1 _res = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v___x_698_, v_f_688_, v_b_692_, v___y_693_, v___y_694_, v___y_695_);
v___y_699_ = _res.v0;
v___y_700_ = _res.v1;
}
if (v___y_700_ == 0)
{
lean_object* v_fst_701_; 
v_fst_701_ = lean_ctor_get(v___y_699_, 0);
if (lean_obj_tag(v_fst_701_) == 0)
{
lean_dec_ref(v_f_688_);
struct lean_results_1 _res = {v___y_699_, v___y_700_};
return _res;
}
else
{
lean_object* v_a_702_; lean_object* v_snd_703_; lean_object* v_fst_704_; lean_object* v_snd_705_; size_t v___x_706_; size_t v___x_707_; 
v_a_702_ = lean_ctor_get(v_fst_701_, 0);
lean_inc(v_a_702_);
v_snd_703_ = lean_ctor_get(v___y_699_, 1);
lean_inc(v_snd_703_);
lean_dec(v___y_699_);
v_fst_704_ = lean_ctor_get(v_a_702_, 0);
lean_inc(v_fst_704_);
v_snd_705_ = lean_ctor_get(v_a_702_, 1);
lean_inc(v_snd_705_);
lean_dec(v_a_702_);
v___x_706_ = ((size_t)1ULL);
v___x_707_ = lean_usize_add(v_i_690_, v___x_706_);
v_i_690_ = v___x_707_;
v_b_692_ = v_fst_704_;
v___y_693_ = v_snd_705_;
v___y_695_ = v_snd_703_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_688_);
struct lean_results_1 _res = {v___y_699_, v___y_700_};
return _res;
}
}
else
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; uint8_t v_tag_713_; 
lean_dec_ref(v_f_688_);
v___x_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_710_, 0, v_b_692_);
lean_ctor_set(v___x_710_, 1, v___y_693_);
v___x_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
v___x_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
lean_ctor_set(v___x_712_, 1, v___y_695_);
v_tag_713_ = 0;
struct lean_results_1 _res = {v___x_712_, v_tag_713_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_f_714_, lean_object* v_as_715_, lean_object* v_i_716_, lean_object* v_stop_717_, lean_object* v_b_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_){
_start:
{
size_t v_i_boxed_723_; size_t v_stop_boxed_724_; lean_object* v_res_725_; 
v_i_boxed_723_ = lean_unbox_usize(v_i_716_);
lean_dec(v_i_716_);
v_stop_boxed_724_ = lean_unbox_usize(v_stop_717_);
lean_dec(v_stop_717_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_714_, v_as_715_, v_i_boxed_723_, v_stop_boxed_724_, v_b_718_, v___y_719_, v___y_720_, v___y_721_);
v_res_725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_725_, 0, _res.v0);
}
lean_dec_ref(v___y_720_);
lean_dec_ref(v_as_715_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg___boxed(lean_object* v_t_726_, lean_object* v_f_727_, lean_object* v_init_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_){
_start:
{
lean_object* v_res_733_; 
{
struct lean_results_1 _res = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_726_, v_f_727_, v_init_728_, v___y_729_, v___y_730_, v___y_731_);
v_res_733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_733_, 0, _res.v0);
}
lean_dec_ref(v___y_730_);
return v_res_733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(lean_object* v_t_734_, lean_object* v_f_735_, lean_object* v_init_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
switch(lean_ptr_tag(v_t_734_))
{
case 0:
{
lean_object* v_tree_741_; 
v_tree_741_ = lean_ctor_get(v_t_734_, 1);
lean_inc_ref(v_tree_741_);
lean_dec_ref_known(v_t_734_, 2);
return l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_tree_741_, v_f_735_, v_init_736_, v___y_737_, v___y_738_, v___y_739_);
}
case 1:
{
lean_object* v_key_744_; lean_object* v_entry_x3f_745_; lean_object* v_children_746_; lean_object* v_s_748_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; 
v_key_744_ = lean_ctor_get(v_t_734_, 0);
lean_inc(v_key_744_);
v_entry_x3f_745_ = lean_ctor_get(v_t_734_, 1);
lean_inc(v_entry_x3f_745_);
v_children_746_ = lean_ctor_get(v_t_734_, 2);
lean_inc_ref(v_children_746_);
lean_dec_ref_known(v_t_734_, 3);
if (lean_obj_tag(v_entry_x3f_745_) == 1)
{
lean_object* v_val_763_; lean_object* v_fst_764_; lean_object* v___x_765_; 
v_val_763_ = lean_ctor_get(v_entry_x3f_745_, 0);
lean_inc(v_val_763_);
lean_dec_ref_known(v_entry_x3f_745_, 1);
v_fst_764_ = lean_ctor_get(v_val_763_, 0);
lean_inc(v_fst_764_);
lean_dec(v_val_763_);
lean_inc_ref(v_f_735_);
lean_inc_ref(v___y_738_);
v___x_765_ = lean_apply_7(v_f_735_, v_init_736_, v_key_744_, v_fst_764_, v___y_737_, v___y_738_, v___y_739_, lean_box(0));
if (lean_ptr_tag(v___x_765_) == 0)
{
lean_object* v_a_766_; lean_object* v_fst_767_; 
v_a_766_ = lean_ctor_get(v___x_765_, 0);
lean_inc(v_a_766_);
v_fst_767_ = lean_ctor_get(v_a_766_, 0);
if (lean_obj_tag(v_fst_767_) == 0)
{
lean_dec(v_a_766_);
lean_dec_ref(v_children_746_);
lean_dec_ref(v_f_735_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_765_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_765_);
lean_dec_ref(v___x_765_);
return _res;
}
else
{
lean_object* v_a_768_; lean_object* v_snd_769_; lean_object* v_fst_770_; lean_object* v_snd_771_; 
lean_dec_ref_known(v___x_765_, 1);
v_a_768_ = lean_ctor_get(v_fst_767_, 0);
lean_inc(v_a_768_);
v_snd_769_ = lean_ctor_get(v_a_766_, 1);
lean_inc(v_snd_769_);
lean_dec(v_a_766_);
v_fst_770_ = lean_ctor_get(v_a_768_, 0);
lean_inc(v_fst_770_);
v_snd_771_ = lean_ctor_get(v_a_768_, 1);
lean_inc(v_snd_771_);
lean_dec(v_a_768_);
v_s_748_ = v_fst_770_;
v___y_749_ = v_snd_771_;
v___y_750_ = v___y_738_;
v___y_751_ = v_snd_769_;
goto v___jp_747_;
}
}
else
{
lean_dec_ref(v_children_746_);
lean_dec_ref(v_f_735_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_765_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_765_);
lean_dec_ref(v___x_765_);
return _res;
}
}
else
{
lean_dec(v_entry_x3f_745_);
lean_dec(v_key_744_);
v_s_748_ = v_init_736_;
v___y_749_ = v___y_737_;
v___y_750_ = v___y_738_;
v___y_751_ = v___y_739_;
goto v___jp_747_;
}
v___jp_747_:
{
lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_752_ = lean_unsigned_to_nat(0u);
v___x_753_ = lean_array_get_size(v_children_746_);
v___x_754_ = lean_nat_dec_lt(v___x_752_, v___x_753_);
if (v___x_754_ == 0)
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; uint8_t v_tag_758_; 
lean_dec_ref(v_children_746_);
lean_dec_ref(v_f_735_);
v___x_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_755_, 0, v_s_748_);
lean_ctor_set(v___x_755_, 1, v___y_749_);
v___x_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
v___x_757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_757_, 0, v___x_756_);
lean_ctor_set(v___x_757_, 1, v___y_751_);
v_tag_758_ = 0;
struct lean_results_1 _res = {v___x_757_, v_tag_758_};
return _res;
}
else
{
size_t v___x_759_; size_t v___x_760_; lean_object* v___y_761_; uint8_t v___y_762_; 
v___x_759_ = ((size_t)0ULL);
v___x_760_ = lean_usize_of_nat(v___x_753_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_735_, v_children_746_, v___x_759_, v___x_760_, v_s_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
lean_dec_ref(v_children_746_);
struct lean_results_1 _res = {v___y_761_, v___y_762_};
return _res;
}
}
}
case 2:
{
lean_object* v_key_772_; lean_object* v_entry_x3f_773_; lean_object* v_children_774_; lean_object* v_s_776_; lean_object* v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; 
v_key_772_ = lean_ctor_get(v_t_734_, 0);
lean_inc(v_key_772_);
v_entry_x3f_773_ = lean_ctor_get(v_t_734_, 1);
lean_inc(v_entry_x3f_773_);
v_children_774_ = lean_ctor_get(v_t_734_, 2);
lean_inc_ref(v_children_774_);
lean_dec_ref_known(v_t_734_, 3);
if (lean_obj_tag(v_entry_x3f_773_) == 1)
{
lean_object* v_val_792_; lean_object* v_fst_793_; lean_object* v___x_794_; 
v_val_792_ = lean_ctor_get(v_entry_x3f_773_, 0);
lean_inc(v_val_792_);
lean_dec_ref_known(v_entry_x3f_773_, 1);
v_fst_793_ = lean_ctor_get(v_val_792_, 0);
lean_inc(v_fst_793_);
lean_dec(v_val_792_);
lean_inc_ref(v_f_735_);
lean_inc_ref(v___y_738_);
v___x_794_ = lean_apply_7(v_f_735_, v_init_736_, v_key_772_, v_fst_793_, v___y_737_, v___y_738_, v___y_739_, lean_box(0));
if (lean_ptr_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v_fst_796_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_a_795_);
v_fst_796_ = lean_ctor_get(v_a_795_, 0);
if (lean_obj_tag(v_fst_796_) == 0)
{
lean_dec(v_a_795_);
lean_dec_ref(v_children_774_);
lean_dec_ref(v_f_735_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_794_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_794_);
lean_dec_ref(v___x_794_);
return _res;
}
else
{
lean_object* v_a_797_; lean_object* v_snd_798_; lean_object* v_fst_799_; lean_object* v_snd_800_; 
lean_dec_ref_known(v___x_794_, 1);
v_a_797_ = lean_ctor_get(v_fst_796_, 0);
lean_inc(v_a_797_);
v_snd_798_ = lean_ctor_get(v_a_795_, 1);
lean_inc(v_snd_798_);
lean_dec(v_a_795_);
v_fst_799_ = lean_ctor_get(v_a_797_, 0);
lean_inc(v_fst_799_);
v_snd_800_ = lean_ctor_get(v_a_797_, 1);
lean_inc(v_snd_800_);
lean_dec(v_a_797_);
v_s_776_ = v_fst_799_;
v___y_777_ = v_snd_800_;
v___y_778_ = v___y_738_;
v___y_779_ = v_snd_798_;
goto v___jp_775_;
}
}
else
{
lean_dec_ref(v_children_774_);
lean_dec_ref(v_f_735_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_794_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_794_);
lean_dec_ref(v___x_794_);
return _res;
}
}
else
{
lean_dec(v_entry_x3f_773_);
lean_dec(v_key_772_);
v_s_776_ = v_init_736_;
v___y_777_ = v___y_737_;
v___y_778_ = v___y_738_;
v___y_779_ = v___y_739_;
goto v___jp_775_;
}
v___jp_775_:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
v___x_780_ = lean_thunk_get_own(v_children_774_);
lean_dec_ref(v_children_774_);
v___x_781_ = lean_unsigned_to_nat(0u);
v___x_782_ = lean_array_get_size(v___x_780_);
v___x_783_ = lean_nat_dec_lt(v___x_781_, v___x_782_);
if (v___x_783_ == 0)
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; uint8_t v_tag_787_; 
lean_dec(v___x_780_);
lean_dec_ref(v_f_735_);
v___x_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_784_, 0, v_s_776_);
lean_ctor_set(v___x_784_, 1, v___y_777_);
v___x_785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_785_, 0, v___x_784_);
v___x_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_786_, 0, v___x_785_);
lean_ctor_set(v___x_786_, 1, v___y_779_);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_786_, v_tag_787_};
return _res;
}
else
{
size_t v___x_788_; size_t v___x_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v___x_788_ = ((size_t)0ULL);
v___x_789_ = lean_usize_of_nat(v___x_782_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_735_, v___x_780_, v___x_788_, v___x_789_, v_s_776_, v___y_777_, v___y_778_, v___y_779_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
lean_dec(v___x_780_);
struct lean_results_1 _res = {v___y_790_, v___y_791_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(lean_object* v_f_801_, lean_object* v_as_802_, size_t v_i_803_, size_t v_stop_804_, lean_object* v_b_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
uint8_t v___x_810_; 
v___x_810_ = lean_usize_dec_eq(v_i_803_, v_stop_804_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; lean_object* v___y_812_; uint8_t v___y_813_; 
v___x_811_ = lean_array_uget_borrowed(v_as_802_, v_i_803_);
lean_inc_ref(v_f_801_);
lean_inc(v___x_811_);
{
struct lean_results_1 _res = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v___x_811_, v_f_801_, v_b_805_, v___y_806_, v___y_807_, v___y_808_);
v___y_812_ = _res.v0;
v___y_813_ = _res.v1;
}
if (v___y_813_ == 0)
{
lean_object* v_fst_814_; 
v_fst_814_ = lean_ctor_get(v___y_812_, 0);
if (lean_obj_tag(v_fst_814_) == 0)
{
lean_dec_ref(v_f_801_);
struct lean_results_1 _res = {v___y_812_, v___y_813_};
return _res;
}
else
{
lean_object* v_a_815_; lean_object* v_snd_816_; lean_object* v_fst_817_; lean_object* v_snd_818_; size_t v___x_819_; size_t v___x_820_; 
v_a_815_ = lean_ctor_get(v_fst_814_, 0);
lean_inc(v_a_815_);
v_snd_816_ = lean_ctor_get(v___y_812_, 1);
lean_inc(v_snd_816_);
lean_dec(v___y_812_);
v_fst_817_ = lean_ctor_get(v_a_815_, 0);
lean_inc(v_fst_817_);
v_snd_818_ = lean_ctor_get(v_a_815_, 1);
lean_inc(v_snd_818_);
lean_dec(v_a_815_);
v___x_819_ = ((size_t)1ULL);
v___x_820_ = lean_usize_add(v_i_803_, v___x_819_);
v_i_803_ = v___x_820_;
v_b_805_ = v_fst_817_;
v___y_806_ = v_snd_818_;
v___y_808_ = v_snd_816_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_801_);
struct lean_results_1 _res = {v___y_812_, v___y_813_};
return _res;
}
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v_tag_826_; 
lean_dec_ref(v_f_801_);
v___x_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_823_, 0, v_b_805_);
lean_ctor_set(v___x_823_, 1, v___y_806_);
v___x_824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
lean_ctor_set(v___x_825_, 1, v___y_808_);
v_tag_826_ = 0;
struct lean_results_1 _res = {v___x_825_, v_tag_826_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_f_827_, lean_object* v_as_828_, lean_object* v_i_829_, lean_object* v_stop_830_, lean_object* v_b_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
size_t v_i_boxed_836_; size_t v_stop_boxed_837_; lean_object* v_res_838_; 
v_i_boxed_836_ = lean_unbox_usize(v_i_829_);
lean_dec(v_i_829_);
v_stop_boxed_837_ = lean_unbox_usize(v_stop_830_);
lean_dec(v_stop_830_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_827_, v_as_828_, v_i_boxed_836_, v_stop_boxed_837_, v_b_831_, v___y_832_, v___y_833_, v___y_834_);
v_res_838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_838_, 0, _res.v0);
}
lean_dec_ref(v___y_833_);
lean_dec_ref(v_as_828_);
return v_res_838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_t_839_, lean_object* v_f_840_, lean_object* v_init_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_res_846_; 
{
struct lean_results_1 _res = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_839_, v_f_840_, v_init_841_, v___y_842_, v___y_843_, v___y_844_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec_ref(v___y_843_);
return v_res_846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(lean_object* v_t_847_, lean_object* v_f_848_, lean_object* v_init_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v_tree_854_; 
v_tree_854_ = lean_ctor_get(v_t_847_, 1);
lean_inc_ref(v_tree_854_);
lean_dec_ref(v_t_847_);
return l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_tree_854_, v_f_848_, v_init_849_, v___y_850_, v___y_851_, v___y_852_);
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg___boxed(lean_object* v_t_857_, lean_object* v_f_858_, lean_object* v_init_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
lean_object* v_res_864_; 
{
struct lean_results_1 _res = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_857_, v_f_858_, v_init_859_, v___y_860_, v___y_861_, v___y_862_);
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
lean_dec_ref(v___y_861_);
return v_res_864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(lean_object* v_f_865_, lean_object* v_x_866_, lean_object* v_n_867_, lean_object* v_v_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v___x_873_; 
lean_inc_ref(v___y_870_);
v___x_873_ = lean_apply_6(v_f_865_, v_n_867_, v_v_868_, v___y_869_, v___y_870_, v___y_871_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_873_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_873_);
lean_dec_ref(v___x_873_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed(lean_object* v_f_874_, lean_object* v_x_875_, lean_object* v_n_876_, lean_object* v_v_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
lean_object* v_res_882_; 
{
struct lean_results_1 _res = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(v_f_874_, v_x_875_, v_n_876_, v_v_877_, v___y_878_, v___y_879_, v___y_880_);
v_res_882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_882_, 0, _res.v0);
}
lean_dec_ref(v___y_879_);
return v_res_882_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(lean_object* v_t_883_, lean_object* v_f_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
lean_object* v___f_889_; lean_object* v___x_890_; 
v___f_889_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_889_, 0, v_f_884_);
v___x_890_ = lean_box(0);
return l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_883_, v___f_889_, v___x_890_, v___y_885_, v___y_886_, v___y_887_);
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___boxed(lean_object* v_t_893_, lean_object* v_f_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
lean_object* v_res_899_; 
{
struct lean_results_1 _res = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_893_, v_f_894_, v___y_895_, v___y_896_, v___y_897_);
v_res_899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_899_, 0, _res.v0);
}
lean_dec_ref(v___y_896_);
return v_res_899_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(lean_object* v_f_900_, lean_object* v_keys_901_, lean_object* v_vals_902_, lean_object* v_i_903_, lean_object* v_acc_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
lean_object* v___x_909_; uint8_t v___x_910_; 
v___x_909_ = lean_array_get_size(v_keys_901_);
v___x_910_ = lean_nat_dec_lt(v_i_903_, v___x_909_);
if (v___x_910_ == 0)
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v_tag_914_; 
lean_dec(v_i_903_);
lean_dec_ref(v_f_900_);
v___x_911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_911_, 0, v_acc_904_);
lean_ctor_set(v___x_911_, 1, v___y_905_);
v___x_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_912_, 0, v___x_911_);
v___x_913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
lean_ctor_set(v___x_913_, 1, v___y_907_);
v_tag_914_ = 0;
struct lean_results_1 _res = {v___x_913_, v_tag_914_};
return _res;
}
else
{
lean_object* v_k_915_; lean_object* v_v_916_; lean_object* v___x_917_; 
v_k_915_ = lean_array_fget_borrowed(v_keys_901_, v_i_903_);
v_v_916_ = lean_array_fget_borrowed(v_vals_902_, v_i_903_);
lean_inc_ref(v_f_900_);
lean_inc_ref(v___y_906_);
lean_inc(v_v_916_);
lean_inc(v_k_915_);
v___x_917_ = lean_apply_7(v_f_900_, v_acc_904_, v_k_915_, v_v_916_, v___y_905_, v___y_906_, v___y_907_, lean_box(0));
if (lean_ptr_tag(v___x_917_) == 0)
{
lean_object* v_a_918_; lean_object* v_fst_919_; 
v_a_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_a_918_);
v_fst_919_ = lean_ctor_get(v_a_918_, 0);
if (lean_obj_tag(v_fst_919_) == 0)
{
lean_dec(v_a_918_);
lean_dec(v_i_903_);
lean_dec_ref(v_f_900_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_917_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_917_);
lean_dec_ref(v___x_917_);
return _res;
}
else
{
lean_object* v_a_920_; lean_object* v_snd_921_; lean_object* v_fst_922_; lean_object* v_snd_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
lean_dec_ref_known(v___x_917_, 1);
v_a_920_ = lean_ctor_get(v_fst_919_, 0);
lean_inc(v_a_920_);
v_snd_921_ = lean_ctor_get(v_a_918_, 1);
lean_inc(v_snd_921_);
lean_dec(v_a_918_);
v_fst_922_ = lean_ctor_get(v_a_920_, 0);
lean_inc(v_fst_922_);
v_snd_923_ = lean_ctor_get(v_a_920_, 1);
lean_inc(v_snd_923_);
lean_dec(v_a_920_);
v___x_924_ = lean_unsigned_to_nat(1u);
v___x_925_ = lean_nat_add(v_i_903_, v___x_924_);
lean_dec(v_i_903_);
v_i_903_ = v___x_925_;
v_acc_904_ = v_fst_922_;
v___y_905_ = v_snd_923_;
v___y_907_ = v_snd_921_;
goto _start;
}
}
else
{
lean_dec(v_i_903_);
lean_dec_ref(v_f_900_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_917_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_917_);
lean_dec_ref(v___x_917_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg___boxed(lean_object* v_f_928_, lean_object* v_keys_929_, lean_object* v_vals_930_, lean_object* v_i_931_, lean_object* v_acc_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v_res_937_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_928_, v_keys_929_, v_vals_930_, v_i_931_, v_acc_932_, v___y_933_, v___y_934_, v___y_935_);
v_res_937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_937_, 0, _res.v0);
}
lean_dec_ref(v___y_934_);
lean_dec_ref(v_vals_930_);
lean_dec_ref(v_keys_929_);
return v_res_937_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(lean_object* v_f_938_, lean_object* v_as_939_, size_t v_i_940_, size_t v_stop_941_, lean_object* v_b_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_){
_start:
{
lean_object* v_fst_948_; lean_object* v_snd_949_; lean_object* v_snd_950_; lean_object* v___y_956_; uint8_t v___x_963_; 
v___x_963_ = lean_usize_dec_eq(v_i_940_, v_stop_941_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; 
v___x_964_ = lean_array_uget_borrowed(v_as_939_, v_i_940_);
switch(lean_obj_tag(v___x_964_))
{
case 0:
{
lean_object* v_key_965_; lean_object* v_val_966_; lean_object* v___x_967_; 
v_key_965_ = lean_ctor_get(v___x_964_, 0);
v_val_966_ = lean_ctor_get(v___x_964_, 1);
lean_inc_ref(v_f_938_);
lean_inc_ref(v___y_944_);
lean_inc(v_val_966_);
lean_inc(v_key_965_);
v___x_967_ = lean_apply_7(v_f_938_, v_b_942_, v_key_965_, v_val_966_, v___y_943_, v___y_944_, v___y_945_, lean_box(0));
v___y_956_ = v___x_967_;
goto v___jp_955_;
}
case 1:
{
lean_object* v_node_968_; lean_object* v___x_969_; 
v_node_968_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_node_968_);
lean_inc_ref(v_f_938_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_938_, v_node_968_, v_b_942_, v___y_943_, v___y_944_, v___y_945_);
v___x_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_969_, 0, _res.v0);
}
v___y_956_ = v___x_969_;
goto v___jp_955_;
}
case 2:
{
v_fst_948_ = v_b_942_;
v_snd_949_ = v___y_943_;
v_snd_950_ = v___y_945_;
goto v___jp_947_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; uint8_t v_tag_973_; 
lean_dec_ref(v_f_938_);
v___x_970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_970_, 0, v_b_942_);
lean_ctor_set(v___x_970_, 1, v___y_943_);
v___x_971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_971_, 0, v___x_970_);
v___x_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_972_, 0, v___x_971_);
lean_ctor_set(v___x_972_, 1, v___y_945_);
v_tag_973_ = 0;
struct lean_results_1 _res = {v___x_972_, v_tag_973_};
return _res;
}
v___jp_947_:
{
size_t v___x_951_; size_t v___x_952_; 
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_940_, v___x_951_);
v_i_940_ = v___x_952_;
v_b_942_ = v_fst_948_;
v___y_943_ = v_snd_949_;
v___y_945_ = v_snd_950_;
goto _start;
}
v___jp_955_:
{
if (lean_ptr_tag(v___y_956_) == 0)
{
lean_object* v_a_957_; lean_object* v_fst_958_; 
v_a_957_ = lean_ctor_get(v___y_956_, 0);
v_fst_958_ = lean_ctor_get(v_a_957_, 0);
if (lean_obj_tag(v_fst_958_) == 0)
{
lean_dec_ref(v_f_938_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_956_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_956_);
lean_dec_ref(v___y_956_);
return _res;
}
else
{
lean_object* v_a_959_; lean_object* v_snd_960_; lean_object* v_fst_961_; lean_object* v_snd_962_; 
lean_inc(v_a_957_);
lean_dec_ref_known(v___y_956_, 1);
v_a_959_ = lean_ctor_get(v_fst_958_, 0);
lean_inc(v_a_959_);
v_snd_960_ = lean_ctor_get(v_a_957_, 1);
lean_inc(v_snd_960_);
lean_dec(v_a_957_);
v_fst_961_ = lean_ctor_get(v_a_959_, 0);
lean_inc(v_fst_961_);
v_snd_962_ = lean_ctor_get(v_a_959_, 1);
lean_inc(v_snd_962_);
lean_dec(v_a_959_);
v_fst_948_ = v_fst_961_;
v_snd_949_ = v_snd_962_;
v_snd_950_ = v_snd_960_;
goto v___jp_947_;
}
}
else
{
lean_dec_ref(v_f_938_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_956_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_956_);
lean_dec_ref(v___y_956_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(lean_object* v_f_974_, lean_object* v_x_975_, lean_object* v_x_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
if (lean_ptr_tag(v_x_975_) == 0)
{
lean_object* v_es_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_998_; 
v_es_981_ = lean_ctor_get(v_x_975_, 0);
v_isSharedCheck_998_ = !lean_is_exclusive(v_x_975_);
if (v_isSharedCheck_998_ == 0)
{
v___x_983_ = v_x_975_;
v_isShared_984_ = v_isSharedCheck_998_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_es_981_);
lean_dec(v_x_975_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_998_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_985_; lean_object* v___x_986_; uint8_t v___x_987_; 
v___x_985_ = lean_unsigned_to_nat(0u);
v___x_986_ = lean_array_get_size(v_es_981_);
v___x_987_ = lean_nat_dec_lt(v___x_985_, v___x_986_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; lean_object* v___x_990_; 
lean_dec_ref(v_es_981_);
lean_dec_ref(v_f_974_);
v___x_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_988_, 0, v_x_976_);
lean_ctor_set(v___x_988_, 1, v___y_977_);
if (v_isShared_984_ == 0)
{
lean_ctor_set_tag(v___x_983_, 1);
lean_ctor_set(v___x_983_, 0, v___x_988_);
v___x_990_ = v___x_983_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v___x_988_);
v___x_990_ = v_reuseFailAlloc_993_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
lean_object* v___x_991_; uint8_t v_tag_992_; 
v___x_991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_991_, 0, v___x_990_);
lean_ctor_set(v___x_991_, 1, v___y_979_);
v_tag_992_ = 0;
struct lean_results_1 _res = {v___x_991_, v_tag_992_};
return _res;
}
}
else
{
size_t v___x_994_; size_t v___x_995_; lean_object* v___y_996_; uint8_t v___y_997_; 
lean_del_object(v___x_983_);
v___x_994_ = ((size_t)0ULL);
v___x_995_ = lean_usize_of_nat(v___x_986_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_974_, v_es_981_, v___x_994_, v___x_995_, v_x_976_, v___y_977_, v___y_978_, v___y_979_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
lean_dec_ref(v_es_981_);
struct lean_results_1 _res = {v___y_996_, v___y_997_};
return _res;
}
}
}
else
{
lean_object* v_ks_999_; lean_object* v_vs_1000_; lean_object* v___x_1001_; lean_object* v___y_1002_; uint8_t v___y_1003_; 
v_ks_999_ = lean_ctor_get(v_x_975_, 0);
lean_inc_ref(v_ks_999_);
v_vs_1000_ = lean_ctor_get(v_x_975_, 1);
lean_inc_ref(v_vs_1000_);
lean_dec_ref_known(v_x_975_, 2);
v___x_1001_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_974_, v_ks_999_, v_vs_1000_, v___x_1001_, v_x_976_, v___y_977_, v___y_978_, v___y_979_);
v___y_1002_ = _res.v0;
v___y_1003_ = _res.v1;
}
lean_dec_ref(v_vs_1000_);
lean_dec_ref(v_ks_999_);
struct lean_results_1 _res = {v___y_1002_, v___y_1003_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v_f_1004_, lean_object* v_x_1005_, lean_object* v_x_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_res_1011_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1004_, v_x_1005_, v_x_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec_ref(v___y_1008_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg___boxed(lean_object* v_f_1012_, lean_object* v_as_1013_, lean_object* v_i_1014_, lean_object* v_stop_1015_, lean_object* v_b_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
size_t v_i_boxed_1021_; size_t v_stop_boxed_1022_; lean_object* v_res_1023_; 
v_i_boxed_1021_ = lean_unbox_usize(v_i_1014_);
lean_dec(v_i_1014_);
v_stop_boxed_1022_ = lean_unbox_usize(v_stop_1015_);
lean_dec(v_stop_1015_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1012_, v_as_1013_, v_i_boxed_1021_, v_stop_boxed_1022_, v_b_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
v_res_1023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1023_, 0, _res.v0);
}
lean_dec_ref(v___y_1018_);
lean_dec_ref(v_as_1013_);
return v_res_1023_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(lean_object* v_f_1024_, lean_object* v_x_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v___x_1032_; 
lean_inc_ref(v___y_1029_);
v___x_1032_ = lean_apply_6(v_f_1024_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1032_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1032_);
lean_dec_ref(v___x_1032_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed(lean_object* v_f_1033_, lean_object* v_x_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(v_f_1033_, v_x_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec_ref(v___y_1038_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(lean_object* v_map_1042_, lean_object* v_f_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v___f_1048_; lean_object* v___x_1049_; 
v___f_1048_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1048_, 0, v_f_1043_);
v___x_1049_ = lean_box(0);
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v___f_1048_, v_map_1042_, v___x_1049_, v___y_1044_, v___y_1045_, v___y_1046_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___boxed(lean_object* v_map_1052_, lean_object* v_f_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1052_, v_f_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
v_res_1058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1058_, 0, _res.v0);
}
lean_dec_ref(v___y_1055_);
return v_res_1058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(lean_object* v_map_1059_, lean_object* v_f_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v_map_u2081_1065_; lean_object* v_map_u2082_1066_; lean_object* v___y_1067_; uint8_t v___y_1068_; 
v_map_u2081_1065_ = lean_ctor_get(v_map_1059_, 0);
lean_inc_ref(v_map_u2081_1065_);
v_map_u2082_1066_ = lean_ctor_get(v_map_1059_, 1);
lean_inc_ref(v_map_u2082_1066_);
lean_dec_ref(v_map_1059_);
lean_inc_ref(v_f_1060_);
{
struct lean_results_1 _res = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_map_u2081_1065_, v_f_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1067_ = _res.v0;
v___y_1068_ = _res.v1;
}
if (v___y_1068_ == 0)
{
lean_object* v_fst_1069_; 
v_fst_1069_ = lean_ctor_get(v___y_1067_, 0);
if (lean_obj_tag(v_fst_1069_) == 0)
{
lean_dec_ref(v_map_u2082_1066_);
lean_dec_ref(v_f_1060_);
struct lean_results_1 _res = {v___y_1067_, v___y_1068_};
return _res;
}
else
{
lean_object* v_a_1070_; lean_object* v_snd_1071_; lean_object* v_snd_1072_; 
v_a_1070_ = lean_ctor_get(v_fst_1069_, 0);
lean_inc(v_a_1070_);
v_snd_1071_ = lean_ctor_get(v___y_1067_, 1);
lean_inc(v_snd_1071_);
lean_dec(v___y_1067_);
v_snd_1072_ = lean_ctor_get(v_a_1070_, 1);
lean_inc(v_snd_1072_);
lean_dec(v_a_1070_);
return l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_u2082_1066_, v_f_1060_, v_snd_1072_, v___y_1062_, v_snd_1071_);
}
}
else
{
lean_dec_ref(v_map_u2082_1066_);
lean_dec_ref(v_f_1060_);
struct lean_results_1 _res = {v___y_1067_, v___y_1068_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5___boxed(lean_object* v_map_1075_, lean_object* v_f_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
{
struct lean_results_1 _res = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v_map_1075_, v_f_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec_ref(v___y_1078_);
return v_res_1081_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__1(lean_object* v_x_1083_){
_start:
{
if (!lean_is_scalar(v_x_1083_))
{
lean_object* v_head_1085_; lean_object* v_tail_1086_; lean_object* v___x_1087_; uint8_t v___x_1088_; 
v_head_1085_ = lean_ctor_get(v_x_1083_, 0);
v_tail_1086_ = lean_ctor_get(v_x_1083_, 1);
v___x_1087_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__1___closed__0));
v___x_1088_ = lean_string_dec_eq(v_head_1085_, v___x_1087_);
if (v___x_1088_ == 0)
{
v_x_1083_ = v_tail_1086_;
goto _start;
}
else
{
return v___x_1088_;
}
}
else
{
uint8_t v___x_1084_; 
v___x_1084_ = 0;
return v___x_1084_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__1___boxed(lean_object* v_x_1090_){
_start:
{
uint8_t v_res_1091_; lean_object* v_r_1092_; 
v_res_1091_ = l_List_any___at___00LeanExport_initState_spec__1(v_x_1090_);
lean_dec(v_x_1090_);
v_r_1092_ = lean_box(v_res_1091_);
return v_r_1092_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_initState(lean_object* v_env_1094_, lean_object* v_cliOptions_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_fst_1100_; lean_object* v_snd_1101_; lean_object* v___f_1121_; lean_object* v_recursorMap_1122_; lean_object* v___x_1123_; lean_object* v___y_1124_; uint8_t v___y_1125_; 
v___f_1121_ = ((lean_object*)(l_LeanExport_initState___closed__0));
v_recursorMap_1122_ = lean_box(1);
v___x_1123_ = l_Lean_Environment_constants(v_env_1094_);
{
struct lean_results_1 _res = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v___x_1123_, v___f_1121_, v_recursorMap_1122_, v_a_1096_, v_a_1097_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
lean_object* v_fst_1126_; 
v_fst_1126_ = lean_ctor_get(v___y_1124_, 0);
if (lean_obj_tag(v_fst_1126_) == 0)
{
lean_object* v_snd_1127_; lean_object* v_a_1128_; 
lean_inc_ref(v_fst_1126_);
v_snd_1127_ = lean_ctor_get(v___y_1124_, 1);
lean_inc(v_snd_1127_);
lean_dec(v___y_1124_);
v_a_1128_ = lean_ctor_get(v_fst_1126_, 0);
lean_inc(v_a_1128_);
lean_dec_ref_known(v_fst_1126_, 1);
v_fst_1100_ = v_a_1128_;
v_snd_1101_ = v_snd_1127_;
goto v___jp_1099_;
}
else
{
lean_object* v_a_1129_; lean_object* v_snd_1130_; lean_object* v_snd_1131_; 
v_a_1129_ = lean_ctor_get(v_fst_1126_, 0);
lean_inc(v_a_1129_);
v_snd_1130_ = lean_ctor_get(v___y_1124_, 1);
lean_inc(v_snd_1130_);
lean_dec(v___y_1124_);
v_snd_1131_ = lean_ctor_get(v_a_1129_, 1);
lean_inc(v_snd_1131_);
lean_dec(v_a_1129_);
v_fst_1100_ = v_snd_1131_;
v_snd_1101_ = v_snd_1130_;
goto v___jp_1099_;
}
}
else
{
uint8_t v_tag_1132_; 
v_tag_1132_ = 1;
struct lean_results_1 _res = {v___y_1124_, v_tag_1132_};
return _res;
}
v___jp_1099_:
{
lean_object* v_visitedNames_1102_; lean_object* v_visitedLevels_1103_; lean_object* v_visitedExprs_1104_; lean_object* v_visitedConstants_1105_; lean_object* v_noMDataExprs_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1119_; 
v_visitedNames_1102_ = lean_ctor_get(v_snd_1101_, 0);
v_visitedLevels_1103_ = lean_ctor_get(v_snd_1101_, 1);
v_visitedExprs_1104_ = lean_ctor_get(v_snd_1101_, 2);
v_visitedConstants_1105_ = lean_ctor_get(v_snd_1101_, 3);
v_noMDataExprs_1106_ = lean_ctor_get(v_snd_1101_, 4);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_snd_1101_);
if (v_isSharedCheck_1119_ == 0)
{
lean_object* v_unused_1120_; 
v_unused_1120_ = lean_ctor_get(v_snd_1101_, 5);
lean_dec(v_unused_1120_);
v___x_1108_ = v_snd_1101_;
v_isShared_1109_ = v_isSharedCheck_1119_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_noMDataExprs_1106_);
lean_inc(v_visitedConstants_1105_);
lean_inc(v_visitedExprs_1104_);
lean_inc(v_visitedLevels_1103_);
lean_inc(v_visitedNames_1102_);
lean_dec(v_snd_1101_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1119_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v___x_1110_; uint8_t v___x_1111_; uint8_t v___x_1112_; uint8_t v___x_1113_; lean_object* v___x_1115_; 
v___x_1110_ = lean_box(0);
v___x_1111_ = l_List_any___at___00LeanExport_initState_spec__0(v_cliOptions_1095_);
v___x_1112_ = l_List_any___at___00LeanExport_initState_spec__1(v_cliOptions_1095_);
v___x_1113_ = l_List_any___at___00LeanExport_initState_spec__2(v_cliOptions_1095_);
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 5, v_fst_1100_);
v___x_1115_ = v___x_1108_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_visitedNames_1102_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v_visitedLevels_1103_);
lean_ctor_set(v_reuseFailAlloc_1118_, 2, v_visitedExprs_1104_);
lean_ctor_set(v_reuseFailAlloc_1118_, 3, v_visitedConstants_1105_);
lean_ctor_set(v_reuseFailAlloc_1118_, 4, v_noMDataExprs_1106_);
lean_ctor_set(v_reuseFailAlloc_1118_, 5, v_fst_1100_);
v___x_1115_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
lean_object* v___x_1116_; uint8_t v_tag_1117_; 
lean_ctor_set_uint8(v___x_1115_, sizeof(void*)*6, v___x_1111_);
lean_ctor_set_uint8(v___x_1115_, sizeof(void*)*6 + 1, v___x_1112_);
lean_ctor_set_uint8(v___x_1115_, sizeof(void*)*6 + 2, v___x_1113_);
v___x_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1110_);
lean_ctor_set(v___x_1116_, 1, v___x_1115_);
v_tag_1117_ = 0;
struct lean_results_1 _res = {v___x_1116_, v_tag_1117_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___boxed(lean_object* v_env_1133_, lean_object* v_cliOptions_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v_res_1138_; 
{
struct lean_results_1 _res = l_LeanExport_initState(v_env_1133_, v_cliOptions_1134_, v_a_1135_, v_a_1136_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
lean_dec_ref(v_a_1135_);
lean_dec(v_cliOptions_1134_);
lean_dec_ref(v_env_1133_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3(lean_object* v_val_1139_, lean_object* v_k_1140_, lean_object* v_t_1141_, lean_object* v_hl_1142_){
_start:
{
lean_object* v___x_1143_; 
v___x_1143_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_1139_, v_k_1140_, v_t_1141_);
return v___x_1143_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(lean_object* v_val_1144_, lean_object* v_as_1145_, lean_object* v_as_x27_1146_, lean_object* v_b_1147_, lean_object* v_a_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
return l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_1144_, v_as_x27_1146_, v_b_1147_, v___y_1150_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___boxed(lean_object* v_val_1154_, lean_object* v_as_1155_, lean_object* v_as_x27_1156_, lean_object* v_b_1157_, lean_object* v_a_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
lean_object* v_res_1162_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(v_val_1154_, v_as_1155_, v_as_x27_1156_, v_b_1157_, v_a_1158_, v___y_1159_, v___y_1160_);
v_res_1162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1162_, 0, _res.v0);
}
lean_dec_ref(v___y_1159_);
lean_dec(v_as_x27_1156_);
lean_dec(v_as_1155_);
return v_res_1162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(lean_object* v_00_u03b1_1163_, lean_object* v_t_1164_, lean_object* v_f_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
return l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_1164_, v_f_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___boxed(lean_object* v_00_u03b1_1172_, lean_object* v_t_1173_, lean_object* v_f_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
lean_object* v_res_1179_; 
{
struct lean_results_1 _res = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(v_00_u03b1_1172_, v_t_1173_, v_f_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
v_res_1179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1179_, 0, _res.v0);
}
lean_dec_ref(v___y_1176_);
return v_res_1179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(lean_object* v_00_u03b2_1180_, lean_object* v_map_1181_, lean_object* v_f_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_){
_start:
{
return l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1181_, v_f_1182_, v___y_1183_, v___y_1184_, v___y_1185_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1189_, lean_object* v_map_1190_, lean_object* v_f_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v_res_1196_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(v_00_u03b2_1189_, v_map_1190_, v_f_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec_ref(v___y_1193_);
return v_res_1196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(lean_object* v_00_u03b1_1197_, lean_object* v_00_u03c3_1198_, lean_object* v_t_1199_, lean_object* v_f_1200_, lean_object* v_init_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
return l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_1199_, v_f_1200_, v_init_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___boxed(lean_object* v_00_u03b1_1208_, lean_object* v_00_u03c3_1209_, lean_object* v_t_1210_, lean_object* v_f_1211_, lean_object* v_init_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_){
_start:
{
lean_object* v_res_1217_; 
{
struct lean_results_1 _res = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(v_00_u03b1_1208_, v_00_u03c3_1209_, v_t_1210_, v_f_1211_, v_init_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
lean_dec_ref(v___y_1214_);
return v_res_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(lean_object* v_map_1218_, lean_object* v_f_1219_, lean_object* v_init_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1219_, v_map_1218_, v_init_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg___boxed(lean_object* v_map_1227_, lean_object* v_f_1228_, lean_object* v_init_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v_res_1234_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(v_map_1227_, v_f_1228_, v_init_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
v_res_1234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1234_, 0, _res.v0);
}
lean_dec_ref(v___y_1231_);
return v_res_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(lean_object* v_00_u03c3_1235_, lean_object* v_00_u03b2_1236_, lean_object* v_map_1237_, lean_object* v_f_1238_, lean_object* v_init_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1238_, v_map_1237_, v_init_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___boxed(lean_object* v_00_u03c3_1246_, lean_object* v_00_u03b2_1247_, lean_object* v_map_1248_, lean_object* v_f_1249_, lean_object* v_init_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v_res_1255_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(v_00_u03c3_1246_, v_00_u03b2_1247_, v_map_1248_, v_f_1249_, v_init_1250_, v___y_1251_, v___y_1252_, v___y_1253_);
v_res_1255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1255_, 0, _res.v0);
}
lean_dec_ref(v___y_1252_);
return v_res_1255_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(lean_object* v_00_u03b1_1256_, lean_object* v_00_u03c3_1257_, lean_object* v_t_1258_, lean_object* v_f_1259_, lean_object* v_init_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
return l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_1258_, v_f_1259_, v_init_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___boxed(lean_object* v_00_u03b1_1267_, lean_object* v_00_u03c3_1268_, lean_object* v_t_1269_, lean_object* v_f_1270_, lean_object* v_init_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v_res_1276_; 
{
struct lean_results_1 _res = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(v_00_u03b1_1267_, v_00_u03c3_1268_, v_t_1269_, v_f_1270_, v_init_1271_, v___y_1272_, v___y_1273_, v___y_1274_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec_ref(v___y_1273_);
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(lean_object* v_00_u03c3_1277_, lean_object* v_00_u03b1_1278_, lean_object* v_00_u03b2_1279_, lean_object* v_f_1280_, lean_object* v_x_1281_, lean_object* v_x_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1280_, v_x_1281_, v_x_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___boxed(lean_object* v_00_u03c3_1289_, lean_object* v_00_u03b1_1290_, lean_object* v_00_u03b2_1291_, lean_object* v_f_1292_, lean_object* v_x_1293_, lean_object* v_x_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_){
_start:
{
lean_object* v_res_1299_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(v_00_u03c3_1289_, v_00_u03b1_1290_, v_00_u03b2_1291_, v_f_1292_, v_x_1293_, v_x_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v_res_1299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1299_, 0, _res.v0);
}
lean_dec_ref(v___y_1296_);
return v_res_1299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(lean_object* v_00_u03b1_1300_, lean_object* v_00_u03c3_1301_, lean_object* v_t_1302_, lean_object* v_f_1303_, lean_object* v_init_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
return l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_1302_, v_f_1303_, v_init_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1311_, lean_object* v_00_u03c3_1312_, lean_object* v_t_1313_, lean_object* v_f_1314_, lean_object* v_init_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
lean_object* v_res_1320_; 
{
struct lean_results_1 _res = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(v_00_u03b1_1311_, v_00_u03c3_1312_, v_t_1313_, v_f_1314_, v_init_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
v_res_1320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1320_, 0, _res.v0);
}
lean_dec_ref(v___y_1317_);
return v_res_1320_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(lean_object* v_00_u03b1_1321_, lean_object* v_00_u03c3_1322_, lean_object* v_f_1323_, lean_object* v_as_1324_, size_t v_i_1325_, size_t v_stop_1326_, lean_object* v_b_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_1323_, v_as_1324_, v_i_1325_, v_stop_1326_, v_b_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1334_, lean_object* v_00_u03c3_1335_, lean_object* v_f_1336_, lean_object* v_as_1337_, lean_object* v_i_1338_, lean_object* v_stop_1339_, lean_object* v_b_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
size_t v_i_boxed_1345_; size_t v_stop_boxed_1346_; lean_object* v_res_1347_; 
v_i_boxed_1345_ = lean_unbox_usize(v_i_1338_);
lean_dec(v_i_1338_);
v_stop_boxed_1346_ = lean_unbox_usize(v_stop_1339_);
lean_dec(v_stop_1339_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(v_00_u03b1_1334_, v_00_u03c3_1335_, v_f_1336_, v_as_1337_, v_i_boxed_1345_, v_stop_boxed_1346_, v_b_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
v_res_1347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1347_, 0, _res.v0);
}
lean_dec_ref(v___y_1342_);
lean_dec_ref(v_as_1337_);
return v_res_1347_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(lean_object* v_00_u03b1_1348_, lean_object* v_00_u03b2_1349_, lean_object* v_00_u03c3_1350_, lean_object* v_f_1351_, lean_object* v_as_1352_, size_t v_i_1353_, size_t v_stop_1354_, lean_object* v_b_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1351_, v_as_1352_, v_i_1353_, v_stop_1354_, v_b_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___boxed(lean_object* v_00_u03b1_1362_, lean_object* v_00_u03b2_1363_, lean_object* v_00_u03c3_1364_, lean_object* v_f_1365_, lean_object* v_as_1366_, lean_object* v_i_1367_, lean_object* v_stop_1368_, lean_object* v_b_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
size_t v_i_boxed_1374_; size_t v_stop_boxed_1375_; lean_object* v_res_1376_; 
v_i_boxed_1374_ = lean_unbox_usize(v_i_1367_);
lean_dec(v_i_1367_);
v_stop_boxed_1375_ = lean_unbox_usize(v_stop_1368_);
lean_dec(v_stop_1368_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(v_00_u03b1_1362_, v_00_u03b2_1363_, v_00_u03c3_1364_, v_f_1365_, v_as_1366_, v_i_boxed_1374_, v_stop_boxed_1375_, v_b_1369_, v___y_1370_, v___y_1371_, v___y_1372_);
v_res_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1376_, 0, _res.v0);
}
lean_dec_ref(v___y_1371_);
lean_dec_ref(v_as_1366_);
return v_res_1376_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(lean_object* v_00_u03c3_1377_, lean_object* v_00_u03b1_1378_, lean_object* v_00_u03b2_1379_, lean_object* v_f_1380_, lean_object* v_keys_1381_, lean_object* v_vals_1382_, lean_object* v_heq_1383_, lean_object* v_i_1384_, lean_object* v_acc_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_1380_, v_keys_1381_, v_vals_1382_, v_i_1384_, v_acc_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___boxed(lean_object* v_00_u03c3_1392_, lean_object* v_00_u03b1_1393_, lean_object* v_00_u03b2_1394_, lean_object* v_f_1395_, lean_object* v_keys_1396_, lean_object* v_vals_1397_, lean_object* v_heq_1398_, lean_object* v_i_1399_, lean_object* v_acc_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v_res_1405_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(v_00_u03c3_1392_, v_00_u03b1_1393_, v_00_u03b2_1394_, v_f_1395_, v_keys_1396_, v_vals_1397_, v_heq_1398_, v_i_1399_, v_acc_1400_, v___y_1401_, v___y_1402_, v___y_1403_);
v_res_1405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1405_, 0, _res.v0);
}
lean_dec_ref(v___y_1402_);
lean_dec_ref(v_vals_1397_);
lean_dec_ref(v_keys_1396_);
return v_res_1405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_1406_, lean_object* v_00_u03c3_1407_, lean_object* v_f_1408_, lean_object* v_as_1409_, size_t v_i_1410_, size_t v_stop_1411_, lean_object* v_b_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_1408_, v_as_1409_, v_i_1410_, v_stop_1411_, v_b_1412_, v___y_1413_, v___y_1414_, v___y_1415_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_1419_, lean_object* v_00_u03c3_1420_, lean_object* v_f_1421_, lean_object* v_as_1422_, lean_object* v_i_1423_, lean_object* v_stop_1424_, lean_object* v_b_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
size_t v_i_boxed_1430_; size_t v_stop_boxed_1431_; lean_object* v_res_1432_; 
v_i_boxed_1430_ = lean_unbox_usize(v_i_1423_);
lean_dec(v_i_1423_);
v_stop_boxed_1431_ = lean_unbox_usize(v_stop_1424_);
lean_dec(v_stop_1424_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(v_00_u03b1_1419_, v_00_u03c3_1420_, v_f_1421_, v_as_1422_, v_i_boxed_1430_, v_stop_boxed_1431_, v_b_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
v_res_1432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1432_, 0, _res.v0);
}
lean_dec_ref(v___y_1427_);
lean_dec_ref(v_as_1422_);
return v_res_1432_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(lean_object* v_inst_1433_, lean_object* v_inst_1434_, lean_object* v_x_1435_, lean_object* v_getM_1436_, lean_object* v_setM_1437_, lean_object* v_rec_1438_, lean_object* v_write_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_){
_start:
{
lean_object* v___x_1443_; lean_object* v___x_1444_; 
lean_inc_ref(v_getM_1436_);
lean_inc_ref(v_a_1441_);
v___x_1443_ = lean_apply_1(v_getM_1436_, v_a_1441_);
lean_inc(v_x_1435_);
lean_inc_ref(v_inst_1433_);
lean_inc_ref(v_inst_1434_);
v___x_1444_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1434_, v_inst_1433_, v___x_1443_, v_x_1435_);
lean_dec_ref(v___x_1443_);
if (lean_obj_tag(v___x_1444_) == 1)
{
lean_object* v_val_1445_; lean_object* v___x_1446_; uint8_t v_tag_1447_; 
lean_dec_ref(v_write_1439_);
lean_dec_ref(v_rec_1438_);
lean_dec_ref(v_setM_1437_);
lean_dec_ref(v_getM_1436_);
lean_dec(v_x_1435_);
lean_dec_ref(v_inst_1434_);
lean_dec_ref(v_inst_1433_);
v_val_1445_ = lean_ctor_get(v___x_1444_, 0);
lean_inc(v_val_1445_);
lean_dec_ref_known(v___x_1444_, 1);
v___x_1446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1446_, 0, v_val_1445_);
lean_ctor_set(v___x_1446_, 1, v_a_1441_);
v_tag_1447_ = 0;
struct lean_results_1 _res = {v___x_1446_, v_tag_1447_};
return _res;
}
else
{
lean_object* v___x_1448_; 
lean_dec(v___x_1444_);
lean_inc_ref(v_a_1440_);
v___x_1448_ = lean_apply_3(v_rec_1438_, v_a_1440_, v_a_1441_, lean_box(0));
if (lean_ptr_tag(v___x_1448_) == 0)
{
lean_object* v_a_1449_; lean_object* v_fst_1450_; lean_object* v_snd_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1477_; 
v_a_1449_ = lean_ctor_get(v___x_1448_, 0);
lean_inc(v_a_1449_);
lean_dec_ref_known(v___x_1448_, 1);
v_fst_1450_ = lean_ctor_get(v_a_1449_, 0);
v_snd_1451_ = lean_ctor_get(v_a_1449_, 1);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_a_1449_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1453_ = v_a_1449_;
v_isShared_1454_ = v_isSharedCheck_1477_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_snd_1451_);
lean_inc(v_fst_1450_);
lean_dec(v_a_1449_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1477_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1455_; lean_object* v_size_1456_; lean_object* v_snd_1458_; lean_object* v_out_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
lean_inc_ref(v_getM_1436_);
lean_inc(v_snd_1451_);
v___x_1455_ = lean_apply_1(v_getM_1436_, v_snd_1451_);
v_size_1456_ = lean_ctor_get(v___x_1455_, 0);
lean_inc_n(v_size_1456_, 2);
lean_dec_ref(v___x_1455_);
v_out_1466_ = lean_ctor_get(v_a_1440_, 1);
v___x_1467_ = lean_st_ref_take(v_out_1466_);
v___x_1468_ = lean_apply_3(v_write_1439_, v_size_1456_, v_fst_1450_, v___x_1467_);
v___x_1469_ = lean_st_ref_put(v_out_1466_, v___x_1468_);
v___x_1470_ = lean_st_ref_get(v_out_1466_);
v___x_1471_ = lean_unsigned_to_nat(1048576u);
v___x_1472_ = lean_byte_array_size(v___x_1470_);
lean_dec(v___x_1470_);
v___x_1473_ = lean_nat_dec_le(v___x_1471_, v___x_1472_);
if (v___x_1473_ == 0)
{
v_snd_1458_ = v_snd_1451_;
goto v___jp_1457_;
}
else
{
lean_object* v___y_1474_; uint8_t v___y_1475_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1466_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
if (v___y_1475_ == 0)
{
lean_dec(v___y_1474_);
v_snd_1458_ = v_snd_1451_;
goto v___jp_1457_;
}
else
{
uint8_t v_tag_1476_; 
lean_dec(v_size_1456_);
lean_del_object(v___x_1453_);
lean_dec(v_snd_1451_);
lean_dec_ref(v_setM_1437_);
lean_dec_ref(v_getM_1436_);
lean_dec(v_x_1435_);
lean_dec_ref(v_inst_1434_);
lean_dec_ref(v_inst_1433_);
v_tag_1476_ = 1;
struct lean_results_1 _res = {v___y_1474_, v_tag_1476_};
return _res;
}
}
v___jp_1457_:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1463_; 
lean_inc_ref(v_snd_1458_);
v___x_1459_ = lean_apply_1(v_getM_1436_, v_snd_1458_);
lean_inc(v_size_1456_);
v___x_1460_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1434_, v_inst_1433_, v___x_1459_, v_x_1435_, v_size_1456_);
v___x_1461_ = lean_apply_2(v_setM_1437_, v_snd_1458_, v___x_1460_);
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 1, v___x_1461_);
lean_ctor_set(v___x_1453_, 0, v_size_1456_);
v___x_1463_ = v___x_1453_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v_size_1456_);
lean_ctor_set(v_reuseFailAlloc_1465_, 1, v___x_1461_);
v___x_1463_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
uint8_t v_tag_1464_; 
v_tag_1464_ = 0;
struct lean_results_1 _res = {v___x_1463_, v_tag_1464_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1478_; uint8_t v_tag_1479_; 
lean_dec_ref(v_write_1439_);
lean_dec_ref(v_setM_1437_);
lean_dec_ref(v_getM_1436_);
lean_dec(v_x_1435_);
lean_dec_ref(v_inst_1434_);
lean_dec_ref(v_inst_1433_);
v_a_1478_ = lean_ctor_get(v___x_1448_, 0);
lean_inc(v_a_1478_);
lean_dec_ref_known(v___x_1448_, 1);
v_tag_1479_ = 1;
struct lean_results_1 _res = {v_a_1478_, v_tag_1479_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg___boxed(lean_object* v_inst_1480_, lean_object* v_inst_1481_, lean_object* v_x_1482_, lean_object* v_getM_1483_, lean_object* v_setM_1484_, lean_object* v_rec_1485_, lean_object* v_write_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v_res_1490_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(v_inst_1480_, v_inst_1481_, v_x_1482_, v_getM_1483_, v_setM_1484_, v_rec_1485_, v_write_1486_, v_a_1487_, v_a_1488_);
v_res_1490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1490_, 0, _res.v0);
}
lean_dec_ref(v_a_1487_);
return v_res_1490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_getIdx(lean_object* v_00_u03b1_1491_, lean_object* v_00_u03c3_1492_, lean_object* v_inst_1493_, lean_object* v_inst_1494_, lean_object* v_x_1495_, lean_object* v_getM_1496_, lean_object* v_setM_1497_, lean_object* v_rec_1498_, lean_object* v_write_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
lean_inc_ref(v_getM_1496_);
lean_inc_ref(v_a_1501_);
v___x_1503_ = lean_apply_1(v_getM_1496_, v_a_1501_);
lean_inc(v_x_1495_);
lean_inc_ref(v_inst_1493_);
lean_inc_ref(v_inst_1494_);
v___x_1504_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1494_, v_inst_1493_, v___x_1503_, v_x_1495_);
lean_dec_ref(v___x_1503_);
if (lean_obj_tag(v___x_1504_) == 1)
{
lean_object* v_val_1505_; lean_object* v___x_1506_; uint8_t v_tag_1507_; 
lean_dec_ref(v_write_1499_);
lean_dec_ref(v_rec_1498_);
lean_dec_ref(v_setM_1497_);
lean_dec_ref(v_getM_1496_);
lean_dec(v_x_1495_);
lean_dec_ref(v_inst_1494_);
lean_dec_ref(v_inst_1493_);
v_val_1505_ = lean_ctor_get(v___x_1504_, 0);
lean_inc(v_val_1505_);
lean_dec_ref_known(v___x_1504_, 1);
v___x_1506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1506_, 0, v_val_1505_);
lean_ctor_set(v___x_1506_, 1, v_a_1501_);
v_tag_1507_ = 0;
struct lean_results_1 _res = {v___x_1506_, v_tag_1507_};
return _res;
}
else
{
lean_object* v___x_1508_; 
lean_dec(v___x_1504_);
lean_inc_ref(v_a_1500_);
v___x_1508_ = lean_apply_3(v_rec_1498_, v_a_1500_, v_a_1501_, lean_box(0));
if (lean_ptr_tag(v___x_1508_) == 0)
{
lean_object* v_a_1509_; lean_object* v_fst_1510_; lean_object* v_snd_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1537_; 
v_a_1509_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_a_1509_);
lean_dec_ref_known(v___x_1508_, 1);
v_fst_1510_ = lean_ctor_get(v_a_1509_, 0);
v_snd_1511_ = lean_ctor_get(v_a_1509_, 1);
v_isSharedCheck_1537_ = !lean_is_exclusive(v_a_1509_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1513_ = v_a_1509_;
v_isShared_1514_ = v_isSharedCheck_1537_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_snd_1511_);
lean_inc(v_fst_1510_);
lean_dec(v_a_1509_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1537_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1515_; lean_object* v_size_1516_; lean_object* v_snd_1518_; lean_object* v_out_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; uint8_t v___x_1533_; 
lean_inc_ref(v_getM_1496_);
lean_inc(v_snd_1511_);
v___x_1515_ = lean_apply_1(v_getM_1496_, v_snd_1511_);
v_size_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc_n(v_size_1516_, 2);
lean_dec_ref(v___x_1515_);
v_out_1526_ = lean_ctor_get(v_a_1500_, 1);
v___x_1527_ = lean_st_ref_take(v_out_1526_);
v___x_1528_ = lean_apply_3(v_write_1499_, v_size_1516_, v_fst_1510_, v___x_1527_);
v___x_1529_ = lean_st_ref_put(v_out_1526_, v___x_1528_);
v___x_1530_ = lean_st_ref_get(v_out_1526_);
v___x_1531_ = lean_unsigned_to_nat(1048576u);
v___x_1532_ = lean_byte_array_size(v___x_1530_);
lean_dec(v___x_1530_);
v___x_1533_ = lean_nat_dec_le(v___x_1531_, v___x_1532_);
if (v___x_1533_ == 0)
{
v_snd_1518_ = v_snd_1511_;
goto v___jp_1517_;
}
else
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1526_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
lean_dec(v___y_1534_);
v_snd_1518_ = v_snd_1511_;
goto v___jp_1517_;
}
else
{
uint8_t v_tag_1536_; 
lean_dec(v_size_1516_);
lean_del_object(v___x_1513_);
lean_dec(v_snd_1511_);
lean_dec_ref(v_setM_1497_);
lean_dec_ref(v_getM_1496_);
lean_dec(v_x_1495_);
lean_dec_ref(v_inst_1494_);
lean_dec_ref(v_inst_1493_);
v_tag_1536_ = 1;
struct lean_results_1 _res = {v___y_1534_, v_tag_1536_};
return _res;
}
}
v___jp_1517_:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1523_; 
lean_inc_ref(v_snd_1518_);
v___x_1519_ = lean_apply_1(v_getM_1496_, v_snd_1518_);
lean_inc(v_size_1516_);
v___x_1520_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1494_, v_inst_1493_, v___x_1519_, v_x_1495_, v_size_1516_);
v___x_1521_ = lean_apply_2(v_setM_1497_, v_snd_1518_, v___x_1520_);
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 1, v___x_1521_);
lean_ctor_set(v___x_1513_, 0, v_size_1516_);
v___x_1523_ = v___x_1513_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_size_1516_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v___x_1521_);
v___x_1523_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
uint8_t v_tag_1524_; 
v_tag_1524_ = 0;
struct lean_results_1 _res = {v___x_1523_, v_tag_1524_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1538_; uint8_t v_tag_1539_; 
lean_dec_ref(v_write_1499_);
lean_dec_ref(v_setM_1497_);
lean_dec_ref(v_getM_1496_);
lean_dec(v_x_1495_);
lean_dec_ref(v_inst_1494_);
lean_dec_ref(v_inst_1493_);
v_a_1538_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_a_1538_);
lean_dec_ref_known(v___x_1508_, 1);
v_tag_1539_ = 1;
struct lean_results_1 _res = {v_a_1538_, v_tag_1539_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___boxed(lean_object* v_00_u03b1_1540_, lean_object* v_00_u03c3_1541_, lean_object* v_inst_1542_, lean_object* v_inst_1543_, lean_object* v_x_1544_, lean_object* v_getM_1545_, lean_object* v_setM_1546_, lean_object* v_rec_1547_, lean_object* v_write_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_){
_start:
{
lean_object* v_res_1552_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_getIdx(v_00_u03b1_1540_, v_00_u03c3_1541_, v_inst_1542_, v_inst_1543_, v_x_1544_, v_getM_1545_, v_setM_1546_, v_rec_1547_, v_write_1548_, v_a_1549_, v_a_1550_);
v_res_1552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1552_, 0, _res.v0);
}
lean_dec_ref(v_a_1549_);
return v_res_1552_;
}
}
static lean_object* _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1553_; 
v___x_1553_ = l_instMonadEIO___redArg();
return v___x_1553_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(lean_object* v_msg_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
lean_object* v___x_1558_; lean_object* v___f_1559_; lean_object* v___f_1560_; lean_object* v___f_1561_; lean_object* v___f_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___f_1571_; lean_object* v___x_671__overap_1572_; lean_object* v___x_1573_; 
v___x_1558_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1559_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1559_, 0, v___x_1558_);
v___f_1560_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1560_, 0, v___x_1558_);
v___f_1561_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1561_, 0, v___x_1558_);
v___f_1562_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1562_, 0, v___x_1558_);
v___x_1563_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1563_, 0, lean_box(0));
lean_closure_set(v___x_1563_, 1, lean_box(0));
lean_closure_set(v___x_1563_, 2, v___x_1558_);
v___x_1564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
lean_ctor_set(v___x_1564_, 1, v___f_1559_);
v___x_1565_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1565_, 0, lean_box(0));
lean_closure_set(v___x_1565_, 1, lean_box(0));
lean_closure_set(v___x_1565_, 2, v___x_1558_);
v___x_1566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1564_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
lean_ctor_set(v___x_1566_, 2, v___f_1560_);
lean_ctor_set(v___x_1566_, 3, v___f_1561_);
lean_ctor_set(v___x_1566_, 4, v___f_1562_);
v___x_1567_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1567_, 0, lean_box(0));
lean_closure_set(v___x_1567_, 1, lean_box(0));
lean_closure_set(v___x_1567_, 2, v___x_1558_);
v___x_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1568_, 0, v___x_1566_);
lean_ctor_set(v___x_1568_, 1, v___x_1567_);
v___x_1569_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedNameRec));
v___x_1570_ = l_instInhabitedOfMonad___redArg(v___x_1568_, v___x_1569_);
v___f_1571_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1571_, 0, v___x_1570_);
v___x_671__overap_1572_ = lean_panic_fn_borrowed(v___f_1571_, v_msg_1554_);
lean_dec_ref(v___f_1571_);
lean_inc_ref(v___y_1555_);
v___x_1573_ = lean_apply_3(v___x_671__overap_1572_, v___y_1555_, v___y_1556_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1573_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1573_);
lean_dec_ref(v___x_1573_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___boxed(lean_object* v_msg_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v_msg_1574_, v___y_1575_, v___y_1576_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec_ref(v___y_1575_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(lean_object* v_a_1579_, lean_object* v_x_1580_){
_start:
{
if (!lean_is_scalar(v_x_1580_))
{
lean_object* v_key_1582_; lean_object* v_value_1583_; lean_object* v_tail_1584_; uint8_t v___x_1585_; 
v_key_1582_ = lean_ctor_get(v_x_1580_, 0);
v_value_1583_ = lean_ctor_get(v_x_1580_, 1);
v_tail_1584_ = lean_ctor_get(v_x_1580_, 2);
v___x_1585_ = lean_name_eq(v_key_1582_, v_a_1579_);
if (v___x_1585_ == 0)
{
v_x_1580_ = v_tail_1584_;
goto _start;
}
else
{
lean_object* v___x_1587_; 
lean_inc(v_value_1583_);
v___x_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1587_, 0, v_value_1583_);
return v___x_1587_;
}
}
else
{
lean_object* v___x_1581_; 
v___x_1581_ = lean_box(0);
return v___x_1581_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg___boxed(lean_object* v_a_1588_, lean_object* v_x_1589_){
_start:
{
lean_object* v_res_1590_; 
v_res_1590_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1588_, v_x_1589_);
lean_dec(v_x_1589_);
lean_dec(v_a_1588_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(lean_object* v_m_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v_buckets_1593_; lean_object* v___x_1594_; uint64_t v___y_1596_; 
v_buckets_1593_ = lean_ctor_get(v_m_1591_, 1);
v___x_1594_ = lean_array_get_size(v_buckets_1593_);
if (lean_obj_tag(v_a_1592_) == 0)
{
uint64_t v___x_1610_; 
v___x_1610_ = 1723ULL;
v___y_1596_ = v___x_1610_;
goto v___jp_1595_;
}
else
{
uint64_t v_hash_1611_; 
v_hash_1611_ = lean_ctor_get_uint64(v_a_1592_, sizeof(void*)*2);
v___y_1596_ = v_hash_1611_;
goto v___jp_1595_;
}
v___jp_1595_:
{
uint64_t v___x_1597_; uint64_t v___x_1598_; uint64_t v_fold_1599_; uint64_t v___x_1600_; uint64_t v___x_1601_; uint64_t v___x_1602_; size_t v___x_1603_; size_t v___x_1604_; size_t v___x_1605_; size_t v___x_1606_; size_t v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1597_ = 32ULL;
v___x_1598_ = lean_uint64_shift_right(v___y_1596_, v___x_1597_);
v_fold_1599_ = lean_uint64_xor(v___y_1596_, v___x_1598_);
v___x_1600_ = 16ULL;
v___x_1601_ = lean_uint64_shift_right(v_fold_1599_, v___x_1600_);
v___x_1602_ = lean_uint64_xor(v_fold_1599_, v___x_1601_);
v___x_1603_ = lean_uint64_to_usize(v___x_1602_);
v___x_1604_ = lean_usize_of_nat(v___x_1594_);
v___x_1605_ = ((size_t)1ULL);
v___x_1606_ = lean_usize_sub(v___x_1604_, v___x_1605_);
v___x_1607_ = lean_usize_land(v___x_1603_, v___x_1606_);
v___x_1608_ = lean_array_uget_borrowed(v_buckets_1593_, v___x_1607_);
v___x_1609_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1592_, v___x_1608_);
return v___x_1609_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg___boxed(lean_object* v_m_1612_, lean_object* v_a_1613_){
_start:
{
lean_object* v_res_1614_; 
v_res_1614_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1612_, v_a_1613_);
lean_dec(v_a_1613_);
lean_dec_ref(v_m_1612_);
return v_res_1614_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3(void){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1618_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1619_ = lean_unsigned_to_nat(18u);
v___x_1620_ = lean_unsigned_to_nat(154u);
v___x_1621_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__1));
v___x_1622_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1623_ = l_mkPanicMessageWithDecl(v___x_1622_, v___x_1621_, v___x_1620_, v___x_1619_, v___x_1618_);
return v___x_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpName(lean_object* v_n_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_){
_start:
{
lean_object* v___y_1629_; lean_object* v_visitedNames_1630_; lean_object* v_visitedLevels_1631_; lean_object* v_visitedExprs_1632_; lean_object* v_visitedConstants_1633_; lean_object* v_noMDataExprs_1634_; uint8_t v_exportMData_1635_; uint8_t v_exportUnsafe_1636_; uint8_t v_ignoreMissing_1637_; lean_object* v_recursorMap_1638_; lean_object* v_fst_1644_; lean_object* v_snd_1645_; lean_object* v_visitedNames_1667_; lean_object* v___x_1668_; 
v_visitedNames_1667_ = lean_ctor_get(v_a_1626_, 0);
v___x_1668_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_visitedNames_1667_, v_n_1624_);
if (lean_obj_tag(v___x_1668_) == 1)
{
lean_object* v_val_1669_; lean_object* v___x_1670_; uint8_t v_tag_1671_; 
lean_dec(v_n_1624_);
v_val_1669_ = lean_ctor_get(v___x_1668_, 0);
lean_inc(v_val_1669_);
lean_dec_ref_known(v___x_1668_, 1);
v___x_1670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1670_, 0, v_val_1669_);
lean_ctor_set(v___x_1670_, 1, v_a_1626_);
v_tag_1671_ = 0;
struct lean_results_1 _res = {v___x_1670_, v_tag_1671_};
return _res;
}
else
{
lean_dec(v___x_1668_);
switch(lean_obj_tag(v_n_1624_))
{
case 0:
{
lean_object* v___x_1672_; lean_object* v___y_1673_; uint8_t v___y_1674_; 
v___x_1672_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3, &l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v___x_1672_, v_a_1625_, v_a_1626_);
v___y_1673_ = _res.v0;
v___y_1674_ = _res.v1;
}
if (v___y_1674_ == 0)
{
lean_object* v_fst_1675_; lean_object* v_snd_1676_; 
v_fst_1675_ = lean_ctor_get(v___y_1673_, 0);
lean_inc(v_fst_1675_);
v_snd_1676_ = lean_ctor_get(v___y_1673_, 1);
lean_inc(v_snd_1676_);
lean_dec(v___y_1673_);
v_fst_1644_ = v_fst_1675_;
v_snd_1645_ = v_snd_1676_;
goto v___jp_1643_;
}
else
{
uint8_t v_tag_1677_; 
v_tag_1677_ = 1;
struct lean_results_1 _res = {v___y_1673_, v_tag_1677_};
return _res;
}
}
case 1:
{
lean_object* v_pre_1678_; lean_object* v_str_1679_; lean_object* v___y_1680_; uint8_t v___y_1681_; 
v_pre_1678_ = lean_ctor_get(v_n_1624_, 0);
v_str_1679_ = lean_ctor_get(v_n_1624_, 1);
lean_inc(v_pre_1678_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1678_, v_a_1625_, v_a_1626_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
lean_object* v_fst_1682_; lean_object* v_snd_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1690_; 
v_fst_1682_ = lean_ctor_get(v___y_1680_, 0);
v_snd_1683_ = lean_ctor_get(v___y_1680_, 1);
v_isSharedCheck_1690_ = !lean_is_exclusive(v___y_1680_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1685_ = v___y_1680_;
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_snd_1683_);
lean_inc(v_fst_1682_);
lean_dec(v___y_1680_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1688_; 
lean_inc_ref(v_str_1679_);
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 1, v_str_1679_);
v___x_1688_ = v___x_1685_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_fst_1682_);
lean_ctor_set(v_reuseFailAlloc_1689_, 1, v_str_1679_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
v_fst_1644_ = v___x_1688_;
v_snd_1645_ = v_snd_1683_;
goto v___jp_1643_;
}
}
}
else
{
lean_dec_ref_known(v_n_1624_, 2);
struct lean_results_1 _res = {v___y_1680_, v___y_1681_};
return _res;
}
}
case 2:
{
lean_object* v_pre_1691_; lean_object* v_i_1692_; lean_object* v___y_1693_; uint8_t v___y_1694_; 
v_pre_1691_ = lean_ctor_get(v_n_1624_, 0);
v_i_1692_ = lean_ctor_get(v_n_1624_, 1);
lean_inc(v_pre_1691_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1691_, v_a_1625_, v_a_1626_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
lean_object* v_fst_1695_; lean_object* v_snd_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1703_; 
v_fst_1695_ = lean_ctor_get(v___y_1693_, 0);
v_snd_1696_ = lean_ctor_get(v___y_1693_, 1);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___y_1693_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1698_ = v___y_1693_;
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_snd_1696_);
lean_inc(v_fst_1695_);
lean_dec(v___y_1693_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1701_; 
lean_inc(v_i_1692_);
if (v_isShared_1699_ == 0)
{
lean_ctor_set_tag(v___x_1698_, 1);
lean_ctor_set(v___x_1698_, 1, v_i_1692_);
v___x_1701_ = v___x_1698_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_fst_1695_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_i_1692_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
v_fst_1644_ = v___x_1701_;
v_snd_1645_ = v_snd_1696_;
goto v___jp_1643_;
}
}
}
else
{
lean_dec_ref_known(v_n_1624_, 2);
struct lean_results_1 _res = {v___y_1693_, v___y_1694_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1628_:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; uint8_t v_tag_1642_; 
lean_inc(v___y_1629_);
v___x_1639_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_visitedNames_1630_, v_n_1624_, v___y_1629_);
v___x_1640_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1640_, 0, v___x_1639_);
lean_ctor_set(v___x_1640_, 1, v_visitedLevels_1631_);
lean_ctor_set(v___x_1640_, 2, v_visitedExprs_1632_);
lean_ctor_set(v___x_1640_, 3, v_visitedConstants_1633_);
lean_ctor_set(v___x_1640_, 4, v_noMDataExprs_1634_);
lean_ctor_set(v___x_1640_, 5, v_recursorMap_1638_);
lean_ctor_set_uint8(v___x_1640_, sizeof(void*)*6, v_exportMData_1635_);
lean_ctor_set_uint8(v___x_1640_, sizeof(void*)*6 + 1, v_exportUnsafe_1636_);
lean_ctor_set_uint8(v___x_1640_, sizeof(void*)*6 + 2, v_ignoreMissing_1637_);
v___x_1641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1641_, 0, v___y_1629_);
lean_ctor_set(v___x_1641_, 1, v___x_1640_);
v_tag_1642_ = 0;
struct lean_results_1 _res = {v___x_1641_, v_tag_1642_};
return _res;
}
v___jp_1643_:
{
lean_object* v_visitedNames_1646_; lean_object* v_visitedLevels_1647_; lean_object* v_visitedExprs_1648_; lean_object* v_visitedConstants_1649_; lean_object* v_noMDataExprs_1650_; uint8_t v_exportMData_1651_; uint8_t v_exportUnsafe_1652_; uint8_t v_ignoreMissing_1653_; lean_object* v_recursorMap_1654_; lean_object* v_size_1655_; lean_object* v_out_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; uint8_t v___x_1663_; 
v_visitedNames_1646_ = lean_ctor_get(v_snd_1645_, 0);
lean_inc_ref(v_visitedNames_1646_);
v_visitedLevels_1647_ = lean_ctor_get(v_snd_1645_, 1);
lean_inc_ref(v_visitedLevels_1647_);
v_visitedExprs_1648_ = lean_ctor_get(v_snd_1645_, 2);
lean_inc_ref(v_visitedExprs_1648_);
v_visitedConstants_1649_ = lean_ctor_get(v_snd_1645_, 3);
lean_inc_ref(v_visitedConstants_1649_);
v_noMDataExprs_1650_ = lean_ctor_get(v_snd_1645_, 4);
lean_inc_ref(v_noMDataExprs_1650_);
v_exportMData_1651_ = lean_ctor_get_uint8(v_snd_1645_, sizeof(void*)*6);
v_exportUnsafe_1652_ = lean_ctor_get_uint8(v_snd_1645_, sizeof(void*)*6 + 1);
v_ignoreMissing_1653_ = lean_ctor_get_uint8(v_snd_1645_, sizeof(void*)*6 + 2);
v_recursorMap_1654_ = lean_ctor_get(v_snd_1645_, 5);
lean_inc(v_recursorMap_1654_);
lean_dec_ref(v_snd_1645_);
v_size_1655_ = lean_ctor_get(v_visitedNames_1646_, 0);
lean_inc(v_size_1655_);
v_out_1656_ = lean_ctor_get(v_a_1625_, 1);
v___x_1657_ = lean_st_ref_take(v_out_1656_);
v___x_1658_ = l_LeanExport_Scan_writeNameLine(v_size_1655_, v_fst_1644_, v___x_1657_);
lean_dec_ref(v_fst_1644_);
v___x_1659_ = lean_st_ref_put(v_out_1656_, v___x_1658_);
v___x_1660_ = lean_st_ref_get(v_out_1656_);
v___x_1661_ = lean_unsigned_to_nat(1048576u);
v___x_1662_ = lean_byte_array_size(v___x_1660_);
lean_dec(v___x_1660_);
v___x_1663_ = lean_nat_dec_le(v___x_1661_, v___x_1662_);
if (v___x_1663_ == 0)
{
v___y_1629_ = v_size_1655_;
v_visitedNames_1630_ = v_visitedNames_1646_;
v_visitedLevels_1631_ = v_visitedLevels_1647_;
v_visitedExprs_1632_ = v_visitedExprs_1648_;
v_visitedConstants_1633_ = v_visitedConstants_1649_;
v_noMDataExprs_1634_ = v_noMDataExprs_1650_;
v_exportMData_1635_ = v_exportMData_1651_;
v_exportUnsafe_1636_ = v_exportUnsafe_1652_;
v_ignoreMissing_1637_ = v_ignoreMissing_1653_;
v_recursorMap_1638_ = v_recursorMap_1654_;
goto v___jp_1628_;
}
else
{
lean_object* v___y_1664_; uint8_t v___y_1665_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1656_);
v___y_1664_ = _res.v0;
v___y_1665_ = _res.v1;
}
if (v___y_1665_ == 0)
{
lean_dec(v___y_1664_);
v___y_1629_ = v_size_1655_;
v_visitedNames_1630_ = v_visitedNames_1646_;
v_visitedLevels_1631_ = v_visitedLevels_1647_;
v_visitedExprs_1632_ = v_visitedExprs_1648_;
v_visitedConstants_1633_ = v_visitedConstants_1649_;
v_noMDataExprs_1634_ = v_noMDataExprs_1650_;
v_exportMData_1635_ = v_exportMData_1651_;
v_exportUnsafe_1636_ = v_exportUnsafe_1652_;
v_ignoreMissing_1637_ = v_ignoreMissing_1653_;
v_recursorMap_1638_ = v_recursorMap_1654_;
goto v___jp_1628_;
}
else
{
uint8_t v_tag_1666_; 
lean_dec(v_size_1655_);
lean_dec(v_recursorMap_1654_);
lean_dec_ref(v_noMDataExprs_1650_);
lean_dec_ref(v_visitedConstants_1649_);
lean_dec_ref(v_visitedExprs_1648_);
lean_dec_ref(v_visitedLevels_1647_);
lean_dec_ref(v_visitedNames_1646_);
lean_dec(v_n_1624_);
v_tag_1666_ = 1;
struct lean_results_1 _res = {v___y_1664_, v_tag_1666_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___boxed(lean_object* v_n_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_){
_start:
{
lean_object* v_res_1708_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_n_1704_, v_a_1705_, v_a_1706_);
v_res_1708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1708_, 0, _res.v0);
}
lean_dec_ref(v_a_1705_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(lean_object* v_00_u03b2_1709_, lean_object* v_m_1710_, lean_object* v_a_1711_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1710_, v_a_1711_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___boxed(lean_object* v_00_u03b2_1713_, lean_object* v_m_1714_, lean_object* v_a_1715_){
_start:
{
lean_object* v_res_1716_; 
v_res_1716_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(v_00_u03b2_1713_, v_m_1714_, v_a_1715_);
lean_dec(v_a_1715_);
lean_dec_ref(v_m_1714_);
return v_res_1716_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(lean_object* v_00_u03b2_1717_, lean_object* v_a_1718_, lean_object* v_x_1719_){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1718_, v_x_1719_);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1721_, lean_object* v_a_1722_, lean_object* v_x_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(v_00_u03b2_1721_, v_a_1722_, v_x_1723_);
lean_dec(v_x_1723_);
lean_dec(v_a_1722_);
return v_res_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(lean_object* v_msg_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
lean_object* v___x_1729_; lean_object* v___f_1730_; lean_object* v___f_1731_; lean_object* v___f_1732_; lean_object* v___f_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___f_1742_; lean_object* v___x_1426__overap_1743_; lean_object* v___x_1744_; 
v___x_1729_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1730_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1730_, 0, v___x_1729_);
v___f_1731_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1731_, 0, v___x_1729_);
v___f_1732_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1732_, 0, v___x_1729_);
v___f_1733_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1733_, 0, v___x_1729_);
v___x_1734_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1734_, 0, lean_box(0));
lean_closure_set(v___x_1734_, 1, lean_box(0));
lean_closure_set(v___x_1734_, 2, v___x_1729_);
v___x_1735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1734_);
lean_ctor_set(v___x_1735_, 1, v___f_1730_);
v___x_1736_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1736_, 0, lean_box(0));
lean_closure_set(v___x_1736_, 1, lean_box(0));
lean_closure_set(v___x_1736_, 2, v___x_1729_);
v___x_1737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1735_);
lean_ctor_set(v___x_1737_, 1, v___x_1736_);
lean_ctor_set(v___x_1737_, 2, v___f_1731_);
lean_ctor_set(v___x_1737_, 3, v___f_1732_);
lean_ctor_set(v___x_1737_, 4, v___f_1733_);
v___x_1738_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1738_, 0, lean_box(0));
lean_closure_set(v___x_1738_, 1, lean_box(0));
lean_closure_set(v___x_1738_, 2, v___x_1729_);
v___x_1739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1737_);
lean_ctor_set(v___x_1739_, 1, v___x_1738_);
v___x_1740_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedLevelRec));
v___x_1741_ = l_instInhabitedOfMonad___redArg(v___x_1739_, v___x_1740_);
v___f_1742_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1742_, 0, v___x_1741_);
v___x_1426__overap_1743_ = lean_panic_fn_borrowed(v___f_1742_, v_msg_1725_);
lean_dec_ref(v___f_1742_);
lean_inc_ref(v___y_1726_);
v___x_1744_ = lean_apply_3(v___x_1426__overap_1743_, v___y_1726_, v___y_1727_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1744_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1744_);
lean_dec_ref(v___x_1744_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1___boxed(lean_object* v_msg_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_){
_start:
{
lean_object* v_res_1749_; 
{
struct lean_results_1 _res = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v_msg_1745_, v___y_1746_, v___y_1747_);
v_res_1749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1749_, 0, _res.v0);
}
lean_dec_ref(v___y_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(lean_object* v_a_1750_, lean_object* v_x_1751_){
_start:
{
if (!lean_is_scalar(v_x_1751_))
{
lean_object* v_key_1753_; lean_object* v_value_1754_; lean_object* v_tail_1755_; uint8_t v___x_1756_; 
v_key_1753_ = lean_ctor_get(v_x_1751_, 0);
v_value_1754_ = lean_ctor_get(v_x_1751_, 1);
v_tail_1755_ = lean_ctor_get(v_x_1751_, 2);
v___x_1756_ = lean_level_eq(v_key_1753_, v_a_1750_);
if (v___x_1756_ == 0)
{
v_x_1751_ = v_tail_1755_;
goto _start;
}
else
{
lean_object* v___x_1758_; 
lean_inc(v_value_1754_);
v___x_1758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1758_, 0, v_value_1754_);
return v___x_1758_;
}
}
else
{
lean_object* v___x_1752_; 
v___x_1752_ = lean_box(0);
return v___x_1752_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg___boxed(lean_object* v_a_1759_, lean_object* v_x_1760_){
_start:
{
lean_object* v_res_1761_; 
v_res_1761_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1759_, v_x_1760_);
lean_dec(v_x_1760_);
lean_dec(v_a_1759_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(lean_object* v_m_1762_, lean_object* v_a_1763_){
_start:
{
lean_object* v_buckets_1764_; lean_object* v___x_1765_; uint64_t v___x_1766_; uint64_t v___x_1767_; uint64_t v___x_1768_; uint64_t v_fold_1769_; uint64_t v___x_1770_; uint64_t v___x_1771_; uint64_t v___x_1772_; size_t v___x_1773_; size_t v___x_1774_; size_t v___x_1775_; size_t v___x_1776_; size_t v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v_buckets_1764_ = lean_ctor_get(v_m_1762_, 1);
v___x_1765_ = lean_array_get_size(v_buckets_1764_);
v___x_1766_ = l_Lean_Level_hash(v_a_1763_);
v___x_1767_ = 32ULL;
v___x_1768_ = lean_uint64_shift_right(v___x_1766_, v___x_1767_);
v_fold_1769_ = lean_uint64_xor(v___x_1766_, v___x_1768_);
v___x_1770_ = 16ULL;
v___x_1771_ = lean_uint64_shift_right(v_fold_1769_, v___x_1770_);
v___x_1772_ = lean_uint64_xor(v_fold_1769_, v___x_1771_);
v___x_1773_ = lean_uint64_to_usize(v___x_1772_);
v___x_1774_ = lean_usize_of_nat(v___x_1765_);
v___x_1775_ = ((size_t)1ULL);
v___x_1776_ = lean_usize_sub(v___x_1774_, v___x_1775_);
v___x_1777_ = lean_usize_land(v___x_1773_, v___x_1776_);
v___x_1778_ = lean_array_uget_borrowed(v_buckets_1764_, v___x_1777_);
v___x_1779_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1763_, v___x_1778_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg___boxed(lean_object* v_m_1780_, lean_object* v_a_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_1780_, v_a_1781_);
lean_dec(v_a_1781_);
lean_dec_ref(v_m_1780_);
return v_res_1782_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1(void){
_start:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1784_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1785_ = lean_unsigned_to_nat(23u);
v___x_1786_ = lean_unsigned_to_nat(162u);
v___x_1787_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0));
v___x_1788_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1789_ = l_mkPanicMessageWithDecl(v___x_1788_, v___x_1787_, v___x_1786_, v___x_1785_, v___x_1784_);
return v___x_1789_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpLevel(lean_object* v_l_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_){
_start:
{
lean_object* v___y_1795_; lean_object* v_visitedNames_1796_; lean_object* v_visitedLevels_1797_; lean_object* v_visitedExprs_1798_; lean_object* v_visitedConstants_1799_; lean_object* v_noMDataExprs_1800_; uint8_t v_exportMData_1801_; uint8_t v_exportUnsafe_1802_; uint8_t v_ignoreMissing_1803_; lean_object* v_recursorMap_1804_; lean_object* v_fst_1810_; lean_object* v_snd_1811_; lean_object* v_visitedLevels_1833_; lean_object* v___x_1834_; 
v_visitedLevels_1833_ = lean_ctor_get(v_a_1792_, 1);
v___x_1834_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_visitedLevels_1833_, v_l_1790_);
if (lean_obj_tag(v___x_1834_) == 1)
{
lean_object* v_val_1835_; lean_object* v___x_1836_; uint8_t v_tag_1837_; 
lean_dec(v_l_1790_);
v_val_1835_ = lean_ctor_get(v___x_1834_, 0);
lean_inc(v_val_1835_);
lean_dec_ref_known(v___x_1834_, 1);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v_val_1835_);
lean_ctor_set(v___x_1836_, 1, v_a_1792_);
v_tag_1837_ = 0;
struct lean_results_1 _res = {v___x_1836_, v_tag_1837_};
return _res;
}
else
{
lean_dec(v___x_1834_);
switch(lean_obj_tag(v_l_1790_))
{
case 1:
{
lean_object* v_a_1838_; lean_object* v___y_1839_; uint8_t v___y_1840_; 
v_a_1838_ = lean_ctor_get(v_l_1790_, 0);
lean_inc(v_a_1838_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1838_, v_a_1791_, v_a_1792_);
v___y_1839_ = _res.v0;
v___y_1840_ = _res.v1;
}
if (v___y_1840_ == 0)
{
lean_object* v_fst_1841_; lean_object* v_snd_1842_; lean_object* v___x_1843_; 
v_fst_1841_ = lean_ctor_get(v___y_1839_, 0);
lean_inc(v_fst_1841_);
v_snd_1842_ = lean_ctor_get(v___y_1839_, 1);
lean_inc(v_snd_1842_);
lean_dec(v___y_1839_);
v___x_1843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1843_, 0, v_fst_1841_);
v_fst_1810_ = v___x_1843_;
v_snd_1811_ = v_snd_1842_;
goto v___jp_1809_;
}
else
{
lean_dec_ref_known(v_l_1790_, 1);
struct lean_results_1 _res = {v___y_1839_, v___y_1840_};
return _res;
}
}
case 2:
{
lean_object* v_a_1844_; lean_object* v_a_1845_; lean_object* v___y_1846_; uint8_t v___y_1847_; 
v_a_1844_ = lean_ctor_get(v_l_1790_, 0);
v_a_1845_ = lean_ctor_get(v_l_1790_, 1);
lean_inc(v_a_1844_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1844_, v_a_1791_, v_a_1792_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
lean_object* v_fst_1848_; lean_object* v_snd_1849_; lean_object* v___y_1850_; uint8_t v___y_1851_; 
v_fst_1848_ = lean_ctor_get(v___y_1846_, 0);
lean_inc(v_fst_1848_);
v_snd_1849_ = lean_ctor_get(v___y_1846_, 1);
lean_inc(v_snd_1849_);
lean_dec(v___y_1846_);
lean_inc(v_a_1845_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1845_, v_a_1791_, v_snd_1849_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 0)
{
lean_object* v_fst_1852_; lean_object* v_snd_1853_; lean_object* v___x_1855_; uint8_t v_isShared_1856_; uint8_t v_isSharedCheck_1860_; 
v_fst_1852_ = lean_ctor_get(v___y_1850_, 0);
v_snd_1853_ = lean_ctor_get(v___y_1850_, 1);
v_isSharedCheck_1860_ = !lean_is_exclusive(v___y_1850_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1855_ = v___y_1850_;
v_isShared_1856_ = v_isSharedCheck_1860_;
goto v_resetjp_1854_;
}
else
{
lean_inc(v_snd_1853_);
lean_inc(v_fst_1852_);
lean_dec(v___y_1850_);
v___x_1855_ = lean_box(0);
v_isShared_1856_ = v_isSharedCheck_1860_;
goto v_resetjp_1854_;
}
v_resetjp_1854_:
{
lean_object* v___x_1858_; 
if (v_isShared_1856_ == 0)
{
lean_ctor_set_tag(v___x_1855_, 1);
lean_ctor_set(v___x_1855_, 1, v_fst_1852_);
lean_ctor_set(v___x_1855_, 0, v_fst_1848_);
v___x_1858_ = v___x_1855_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v_fst_1848_);
lean_ctor_set(v_reuseFailAlloc_1859_, 1, v_fst_1852_);
v___x_1858_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
v_fst_1810_ = v___x_1858_;
v_snd_1811_ = v_snd_1853_;
goto v___jp_1809_;
}
}
}
else
{
lean_dec(v_fst_1848_);
lean_dec_ref_known(v_l_1790_, 2);
struct lean_results_1 _res = {v___y_1850_, v___y_1851_};
return _res;
}
}
else
{
lean_dec_ref_known(v_l_1790_, 2);
struct lean_results_1 _res = {v___y_1846_, v___y_1847_};
return _res;
}
}
case 3:
{
lean_object* v_a_1861_; lean_object* v_a_1862_; lean_object* v___y_1863_; uint8_t v___y_1864_; 
v_a_1861_ = lean_ctor_get(v_l_1790_, 0);
v_a_1862_ = lean_ctor_get(v_l_1790_, 1);
lean_inc(v_a_1861_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1861_, v_a_1791_, v_a_1792_);
v___y_1863_ = _res.v0;
v___y_1864_ = _res.v1;
}
if (v___y_1864_ == 0)
{
lean_object* v_fst_1865_; lean_object* v_snd_1866_; lean_object* v___y_1867_; uint8_t v___y_1868_; 
v_fst_1865_ = lean_ctor_get(v___y_1863_, 0);
lean_inc(v_fst_1865_);
v_snd_1866_ = lean_ctor_get(v___y_1863_, 1);
lean_inc(v_snd_1866_);
lean_dec(v___y_1863_);
lean_inc(v_a_1862_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1862_, v_a_1791_, v_snd_1866_);
v___y_1867_ = _res.v0;
v___y_1868_ = _res.v1;
}
if (v___y_1868_ == 0)
{
lean_object* v_fst_1869_; lean_object* v_snd_1870_; lean_object* v___x_1872_; uint8_t v_isShared_1873_; uint8_t v_isSharedCheck_1877_; 
v_fst_1869_ = lean_ctor_get(v___y_1867_, 0);
v_snd_1870_ = lean_ctor_get(v___y_1867_, 1);
v_isSharedCheck_1877_ = !lean_is_exclusive(v___y_1867_);
if (v_isSharedCheck_1877_ == 0)
{
v___x_1872_ = v___y_1867_;
v_isShared_1873_ = v_isSharedCheck_1877_;
goto v_resetjp_1871_;
}
else
{
lean_inc(v_snd_1870_);
lean_inc(v_fst_1869_);
lean_dec(v___y_1867_);
v___x_1872_ = lean_box(0);
v_isShared_1873_ = v_isSharedCheck_1877_;
goto v_resetjp_1871_;
}
v_resetjp_1871_:
{
lean_object* v___x_1875_; 
if (v_isShared_1873_ == 0)
{
lean_ctor_set_tag(v___x_1872_, 2);
lean_ctor_set(v___x_1872_, 1, v_fst_1869_);
lean_ctor_set(v___x_1872_, 0, v_fst_1865_);
v___x_1875_ = v___x_1872_;
goto v_reusejp_1874_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v_fst_1865_);
lean_ctor_set(v_reuseFailAlloc_1876_, 1, v_fst_1869_);
v___x_1875_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1874_;
}
v_reusejp_1874_:
{
v_fst_1810_ = v___x_1875_;
v_snd_1811_ = v_snd_1870_;
goto v___jp_1809_;
}
}
}
else
{
lean_dec(v_fst_1865_);
lean_dec_ref_known(v_l_1790_, 2);
struct lean_results_1 _res = {v___y_1867_, v___y_1868_};
return _res;
}
}
else
{
lean_dec_ref_known(v_l_1790_, 2);
struct lean_results_1 _res = {v___y_1863_, v___y_1864_};
return _res;
}
}
case 4:
{
lean_object* v_a_1878_; lean_object* v___y_1879_; uint8_t v___y_1880_; 
v_a_1878_ = lean_ctor_get(v_l_1790_, 0);
lean_inc(v_a_1878_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_a_1878_, v_a_1791_, v_a_1792_);
v___y_1879_ = _res.v0;
v___y_1880_ = _res.v1;
}
if (v___y_1880_ == 0)
{
lean_object* v_fst_1881_; lean_object* v_snd_1882_; lean_object* v___x_1883_; 
v_fst_1881_ = lean_ctor_get(v___y_1879_, 0);
lean_inc(v_fst_1881_);
v_snd_1882_ = lean_ctor_get(v___y_1879_, 1);
lean_inc(v_snd_1882_);
lean_dec(v___y_1879_);
v___x_1883_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1883_, 0, v_fst_1881_);
v_fst_1810_ = v___x_1883_;
v_snd_1811_ = v_snd_1882_;
goto v___jp_1809_;
}
else
{
lean_dec_ref_known(v_l_1790_, 1);
struct lean_results_1 _res = {v___y_1879_, v___y_1880_};
return _res;
}
}
default: 
{
lean_object* v___x_1884_; lean_object* v___y_1885_; uint8_t v___y_1886_; 
v___x_1884_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1, &l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v___x_1884_, v_a_1791_, v_a_1792_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
if (v___y_1886_ == 0)
{
lean_object* v_fst_1887_; lean_object* v_snd_1888_; 
v_fst_1887_ = lean_ctor_get(v___y_1885_, 0);
lean_inc(v_fst_1887_);
v_snd_1888_ = lean_ctor_get(v___y_1885_, 1);
lean_inc(v_snd_1888_);
lean_dec(v___y_1885_);
v_fst_1810_ = v_fst_1887_;
v_snd_1811_ = v_snd_1888_;
goto v___jp_1809_;
}
else
{
uint8_t v_tag_1889_; 
lean_dec(v_l_1790_);
v_tag_1889_ = 1;
struct lean_results_1 _res = {v___y_1885_, v_tag_1889_};
return _res;
}
}
}
}
v___jp_1794_:
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; uint8_t v_tag_1808_; 
lean_inc(v___y_1795_);
v___x_1805_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_visitedLevels_1797_, v_l_1790_, v___y_1795_);
v___x_1806_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1806_, 0, v_visitedNames_1796_);
lean_ctor_set(v___x_1806_, 1, v___x_1805_);
lean_ctor_set(v___x_1806_, 2, v_visitedExprs_1798_);
lean_ctor_set(v___x_1806_, 3, v_visitedConstants_1799_);
lean_ctor_set(v___x_1806_, 4, v_noMDataExprs_1800_);
lean_ctor_set(v___x_1806_, 5, v_recursorMap_1804_);
lean_ctor_set_uint8(v___x_1806_, sizeof(void*)*6, v_exportMData_1801_);
lean_ctor_set_uint8(v___x_1806_, sizeof(void*)*6 + 1, v_exportUnsafe_1802_);
lean_ctor_set_uint8(v___x_1806_, sizeof(void*)*6 + 2, v_ignoreMissing_1803_);
v___x_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1807_, 0, v___y_1795_);
lean_ctor_set(v___x_1807_, 1, v___x_1806_);
v_tag_1808_ = 0;
struct lean_results_1 _res = {v___x_1807_, v_tag_1808_};
return _res;
}
v___jp_1809_:
{
lean_object* v_visitedLevels_1812_; lean_object* v_visitedNames_1813_; lean_object* v_visitedExprs_1814_; lean_object* v_visitedConstants_1815_; lean_object* v_noMDataExprs_1816_; uint8_t v_exportMData_1817_; uint8_t v_exportUnsafe_1818_; uint8_t v_ignoreMissing_1819_; lean_object* v_recursorMap_1820_; lean_object* v_size_1821_; lean_object* v_out_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; uint8_t v___x_1829_; 
v_visitedLevels_1812_ = lean_ctor_get(v_snd_1811_, 1);
lean_inc_ref(v_visitedLevels_1812_);
v_visitedNames_1813_ = lean_ctor_get(v_snd_1811_, 0);
lean_inc_ref(v_visitedNames_1813_);
v_visitedExprs_1814_ = lean_ctor_get(v_snd_1811_, 2);
lean_inc_ref(v_visitedExprs_1814_);
v_visitedConstants_1815_ = lean_ctor_get(v_snd_1811_, 3);
lean_inc_ref(v_visitedConstants_1815_);
v_noMDataExprs_1816_ = lean_ctor_get(v_snd_1811_, 4);
lean_inc_ref(v_noMDataExprs_1816_);
v_exportMData_1817_ = lean_ctor_get_uint8(v_snd_1811_, sizeof(void*)*6);
v_exportUnsafe_1818_ = lean_ctor_get_uint8(v_snd_1811_, sizeof(void*)*6 + 1);
v_ignoreMissing_1819_ = lean_ctor_get_uint8(v_snd_1811_, sizeof(void*)*6 + 2);
v_recursorMap_1820_ = lean_ctor_get(v_snd_1811_, 5);
lean_inc(v_recursorMap_1820_);
lean_dec_ref(v_snd_1811_);
v_size_1821_ = lean_ctor_get(v_visitedLevels_1812_, 0);
lean_inc(v_size_1821_);
v_out_1822_ = lean_ctor_get(v_a_1791_, 1);
v___x_1823_ = lean_st_ref_take(v_out_1822_);
v___x_1824_ = l_LeanExport_Scan_writeLevelLine(v_size_1821_, v_fst_1810_, v___x_1823_);
v___x_1825_ = lean_st_ref_put(v_out_1822_, v___x_1824_);
v___x_1826_ = lean_st_ref_get(v_out_1822_);
v___x_1827_ = lean_unsigned_to_nat(1048576u);
v___x_1828_ = lean_byte_array_size(v___x_1826_);
lean_dec(v___x_1826_);
v___x_1829_ = lean_nat_dec_le(v___x_1827_, v___x_1828_);
if (v___x_1829_ == 0)
{
v___y_1795_ = v_size_1821_;
v_visitedNames_1796_ = v_visitedNames_1813_;
v_visitedLevels_1797_ = v_visitedLevels_1812_;
v_visitedExprs_1798_ = v_visitedExprs_1814_;
v_visitedConstants_1799_ = v_visitedConstants_1815_;
v_noMDataExprs_1800_ = v_noMDataExprs_1816_;
v_exportMData_1801_ = v_exportMData_1817_;
v_exportUnsafe_1802_ = v_exportUnsafe_1818_;
v_ignoreMissing_1803_ = v_ignoreMissing_1819_;
v_recursorMap_1804_ = v_recursorMap_1820_;
goto v___jp_1794_;
}
else
{
lean_object* v___y_1830_; uint8_t v___y_1831_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1822_);
v___y_1830_ = _res.v0;
v___y_1831_ = _res.v1;
}
if (v___y_1831_ == 0)
{
lean_dec(v___y_1830_);
v___y_1795_ = v_size_1821_;
v_visitedNames_1796_ = v_visitedNames_1813_;
v_visitedLevels_1797_ = v_visitedLevels_1812_;
v_visitedExprs_1798_ = v_visitedExprs_1814_;
v_visitedConstants_1799_ = v_visitedConstants_1815_;
v_noMDataExprs_1800_ = v_noMDataExprs_1816_;
v_exportMData_1801_ = v_exportMData_1817_;
v_exportUnsafe_1802_ = v_exportUnsafe_1818_;
v_ignoreMissing_1803_ = v_ignoreMissing_1819_;
v_recursorMap_1804_ = v_recursorMap_1820_;
goto v___jp_1794_;
}
else
{
uint8_t v_tag_1832_; 
lean_dec(v_size_1821_);
lean_dec(v_recursorMap_1820_);
lean_dec_ref(v_noMDataExprs_1816_);
lean_dec_ref(v_visitedConstants_1815_);
lean_dec_ref(v_visitedExprs_1814_);
lean_dec_ref(v_visitedNames_1813_);
lean_dec_ref(v_visitedLevels_1812_);
lean_dec(v_l_1790_);
v_tag_1832_ = 1;
struct lean_results_1 _res = {v___y_1830_, v_tag_1832_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___boxed(lean_object* v_l_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_){
_start:
{
lean_object* v_res_1894_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_l_1890_, v_a_1891_, v_a_1892_);
v_res_1894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1894_, 0, _res.v0);
}
lean_dec_ref(v_a_1891_);
return v_res_1894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(lean_object* v_00_u03b2_1895_, lean_object* v_m_1896_, lean_object* v_a_1897_){
_start:
{
lean_object* v___x_1898_; 
v___x_1898_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_1896_, v_a_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___boxed(lean_object* v_00_u03b2_1899_, lean_object* v_m_1900_, lean_object* v_a_1901_){
_start:
{
lean_object* v_res_1902_; 
v_res_1902_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(v_00_u03b2_1899_, v_m_1900_, v_a_1901_);
lean_dec(v_a_1901_);
lean_dec_ref(v_m_1900_);
return v_res_1902_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(lean_object* v_00_u03b2_1903_, lean_object* v_a_1904_, lean_object* v_x_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1904_, v_x_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1907_, lean_object* v_a_1908_, lean_object* v_x_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(v_00_u03b2_1907_, v_a_1908_, v_x_1909_);
lean_dec(v_x_1909_);
lean_dec(v_a_1908_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(lean_object* v_a_1911_, lean_object* v_a_1912_){
_start:
{
if (!lean_is_scalar(v_a_1911_))
{
lean_object* v_head_1914_; lean_object* v_tail_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1924_; 
v_head_1914_ = lean_ctor_get(v_a_1911_, 0);
v_tail_1915_ = lean_ctor_get(v_a_1911_, 1);
v_isSharedCheck_1924_ = !lean_is_exclusive(v_a_1911_);
if (v_isSharedCheck_1924_ == 0)
{
v___x_1917_ = v_a_1911_;
v_isShared_1918_ = v_isSharedCheck_1924_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_tail_1915_);
lean_inc(v_head_1914_);
lean_dec(v_a_1911_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1924_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1919_; lean_object* v___x_1921_; 
v___x_1919_ = l_Lean_Level_param___override(v_head_1914_);
if (v_isShared_1918_ == 0)
{
lean_ctor_set(v___x_1917_, 1, v_a_1912_);
lean_ctor_set(v___x_1917_, 0, v___x_1919_);
v___x_1921_ = v___x_1917_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v___x_1919_);
lean_ctor_set(v_reuseFailAlloc_1923_, 1, v_a_1912_);
v___x_1921_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1920_;
}
v_reusejp_1920_:
{
v_a_1911_ = v_tail_1915_;
v_a_1912_ = v___x_1921_;
goto _start;
}
}
}
else
{
lean_object* v___x_1913_; 
v___x_1913_ = l_List_reverse___redArg(v_a_1912_);
return v___x_1913_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(lean_object* v_x_1925_, lean_object* v_x_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_){
_start:
{
if (!lean_is_scalar(v_x_1925_))
{
lean_object* v_head_1933_; lean_object* v_tail_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1948_; 
v_head_1933_ = lean_ctor_get(v_x_1925_, 0);
v_tail_1934_ = lean_ctor_get(v_x_1925_, 1);
v_isSharedCheck_1948_ = !lean_is_exclusive(v_x_1925_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1936_ = v_x_1925_;
v_isShared_1937_ = v_isSharedCheck_1948_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_tail_1934_);
lean_inc(v_head_1933_);
lean_dec(v_x_1925_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1948_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___y_1938_; uint8_t v___y_1939_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_head_1933_, v___y_1927_, v___y_1928_);
v___y_1938_ = _res.v0;
v___y_1939_ = _res.v1;
}
if (v___y_1939_ == 0)
{
lean_object* v_fst_1940_; lean_object* v_snd_1941_; lean_object* v___x_1943_; 
v_fst_1940_ = lean_ctor_get(v___y_1938_, 0);
lean_inc(v_fst_1940_);
v_snd_1941_ = lean_ctor_get(v___y_1938_, 1);
lean_inc(v_snd_1941_);
lean_dec(v___y_1938_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 1, v_x_1926_);
lean_ctor_set(v___x_1936_, 0, v_fst_1940_);
v___x_1943_ = v___x_1936_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v_fst_1940_);
lean_ctor_set(v_reuseFailAlloc_1946_, 1, v_x_1926_);
v___x_1943_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
v_x_1925_ = v_tail_1934_;
v_x_1926_ = v___x_1943_;
v___y_1928_ = v_snd_1941_;
goto _start;
}
}
else
{
uint8_t v_tag_1947_; 
lean_del_object(v___x_1936_);
lean_dec(v_tail_1934_);
lean_dec(v_x_1926_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___y_1938_, v_tag_1947_};
return _res;
}
}
}
else
{
lean_object* v___x_1930_; lean_object* v___x_1931_; uint8_t v_tag_1932_; 
v___x_1930_ = l_List_reverse___redArg(v_x_1926_);
v___x_1931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
lean_ctor_set(v___x_1931_, 1, v___y_1928_);
v_tag_1932_ = 0;
struct lean_results_1 _res = {v___x_1931_, v_tag_1932_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2___boxed(lean_object* v_x_1949_, lean_object* v_x_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_){
_start:
{
lean_object* v_res_1954_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_x_1949_, v_x_1950_, v___y_1951_, v___y_1952_);
v_res_1954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1954_, 0, _res.v0);
}
lean_dec_ref(v___y_1951_);
return v_res_1954_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(lean_object* v_x_1955_, lean_object* v_x_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
if (!lean_is_scalar(v_x_1955_))
{
lean_object* v_head_1963_; lean_object* v_tail_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1978_; 
v_head_1963_ = lean_ctor_get(v_x_1955_, 0);
v_tail_1964_ = lean_ctor_get(v_x_1955_, 1);
v_isSharedCheck_1978_ = !lean_is_exclusive(v_x_1955_);
if (v_isSharedCheck_1978_ == 0)
{
v___x_1966_ = v_x_1955_;
v_isShared_1967_ = v_isSharedCheck_1978_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_tail_1964_);
lean_inc(v_head_1963_);
lean_dec(v_x_1955_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1978_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___y_1968_; uint8_t v___y_1969_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_head_1963_, v___y_1957_, v___y_1958_);
v___y_1968_ = _res.v0;
v___y_1969_ = _res.v1;
}
if (v___y_1969_ == 0)
{
lean_object* v_fst_1970_; lean_object* v_snd_1971_; lean_object* v___x_1973_; 
v_fst_1970_ = lean_ctor_get(v___y_1968_, 0);
lean_inc(v_fst_1970_);
v_snd_1971_ = lean_ctor_get(v___y_1968_, 1);
lean_inc(v_snd_1971_);
lean_dec(v___y_1968_);
if (v_isShared_1967_ == 0)
{
lean_ctor_set(v___x_1966_, 1, v_x_1956_);
lean_ctor_set(v___x_1966_, 0, v_fst_1970_);
v___x_1973_ = v___x_1966_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v_fst_1970_);
lean_ctor_set(v_reuseFailAlloc_1976_, 1, v_x_1956_);
v___x_1973_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
v_x_1955_ = v_tail_1964_;
v_x_1956_ = v___x_1973_;
v___y_1958_ = v_snd_1971_;
goto _start;
}
}
else
{
uint8_t v_tag_1977_; 
lean_del_object(v___x_1966_);
lean_dec(v_tail_1964_);
lean_dec(v_x_1956_);
v_tag_1977_ = 1;
struct lean_results_1 _res = {v___y_1968_, v_tag_1977_};
return _res;
}
}
}
else
{
lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v_tag_1962_; 
v___x_1960_ = l_List_reverse___redArg(v_x_1956_);
v___x_1961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
lean_ctor_set(v___x_1961_, 1, v___y_1958_);
v_tag_1962_ = 0;
struct lean_results_1 _res = {v___x_1961_, v_tag_1962_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0___boxed(lean_object* v_x_1979_, lean_object* v_x_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_){
_start:
{
lean_object* v_res_1984_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_x_1979_, v_x_1980_, v___y_1981_, v___y_1982_);
v_res_1984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1984_, 0, _res.v0);
}
lean_dec_ref(v___y_1981_);
return v_res_1984_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpUparams(lean_object* v_uparams_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_){
_start:
{
lean_object* v___x_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
v___x_1989_ = lean_box(0);
lean_inc(v_uparams_1985_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_1985_, v___x_1989_, v_a_1986_, v_a_1987_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
lean_object* v_fst_1992_; lean_object* v_snd_1993_; lean_object* v___x_1994_; lean_object* v___y_1995_; uint8_t v___y_1996_; 
v_fst_1992_ = lean_ctor_get(v___y_1990_, 0);
lean_inc(v_fst_1992_);
v_snd_1993_ = lean_ctor_get(v___y_1990_, 1);
lean_inc(v_snd_1993_);
lean_dec(v___y_1990_);
v___x_1994_ = l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(v_uparams_1985_, v___x_1989_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v___x_1994_, v___x_1989_, v_a_1986_, v_snd_1993_);
v___y_1995_ = _res.v0;
v___y_1996_ = _res.v1;
}
if (v___y_1996_ == 0)
{
lean_object* v_snd_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2005_; 
v_snd_1997_ = lean_ctor_get(v___y_1995_, 1);
v_isSharedCheck_2005_ = !lean_is_exclusive(v___y_1995_);
if (v_isSharedCheck_2005_ == 0)
{
lean_object* v_unused_2006_; 
v_unused_2006_ = lean_ctor_get(v___y_1995_, 0);
lean_dec(v_unused_2006_);
v___x_1999_ = v___y_1995_;
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_snd_1997_);
lean_dec(v___y_1995_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2002_; 
if (v_isShared_2000_ == 0)
{
lean_ctor_set(v___x_1999_, 0, v_fst_1992_);
v___x_2002_ = v___x_1999_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v_fst_1992_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v_snd_1997_);
v___x_2002_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
uint8_t v_tag_2003_; 
v_tag_2003_ = 0;
struct lean_results_1 _res = {v___x_2002_, v_tag_2003_};
return _res;
}
}
}
else
{
lean_dec(v_fst_1992_);
struct lean_results_1 _res = {v___y_1995_, v___y_1996_};
return _res;
}
}
else
{
lean_dec(v_uparams_1985_);
struct lean_results_1 _res = {v___y_1990_, v___y_1991_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams___boxed(lean_object* v_uparams_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_){
_start:
{
lean_object* v_res_2011_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_uparams_2007_, v_a_2008_, v_a_2009_);
v_res_2011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2011_, 0, _res.v0);
}
lean_dec_ref(v_a_2008_);
return v_res_2011_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpNames(lean_object* v_uparams_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_){
_start:
{
lean_object* v___x_2016_; 
v___x_2016_ = lean_box(0);
return l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_2012_, v___x_2016_, v_a_2013_, v_a_2014_);
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames___boxed(lean_object* v_uparams_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_){
_start:
{
lean_object* v_res_2023_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_uparams_2019_, v_a_2020_, v_a_2021_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
lean_dec_ref(v_a_2020_);
return v_res_2023_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(lean_object* v_msg_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_){
_start:
{
lean_object* v___x_2028_; lean_object* v___f_2029_; lean_object* v___f_2030_; lean_object* v___f_2031_; lean_object* v___f_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___f_2041_; lean_object* v___x_7299__overap_2042_; lean_object* v___x_2043_; 
v___x_2028_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2029_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2029_, 0, v___x_2028_);
v___f_2030_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2030_, 0, v___x_2028_);
v___f_2031_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2031_, 0, v___x_2028_);
v___f_2032_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2032_, 0, v___x_2028_);
v___x_2033_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2033_, 0, lean_box(0));
lean_closure_set(v___x_2033_, 1, lean_box(0));
lean_closure_set(v___x_2033_, 2, v___x_2028_);
v___x_2034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2034_, 0, v___x_2033_);
lean_ctor_set(v___x_2034_, 1, v___f_2029_);
v___x_2035_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2035_, 0, lean_box(0));
lean_closure_set(v___x_2035_, 1, lean_box(0));
lean_closure_set(v___x_2035_, 2, v___x_2028_);
v___x_2036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2034_);
lean_ctor_set(v___x_2036_, 1, v___x_2035_);
lean_ctor_set(v___x_2036_, 2, v___f_2030_);
lean_ctor_set(v___x_2036_, 3, v___f_2031_);
lean_ctor_set(v___x_2036_, 4, v___f_2032_);
v___x_2037_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2037_, 0, lean_box(0));
lean_closure_set(v___x_2037_, 1, lean_box(0));
lean_closure_set(v___x_2037_, 2, v___x_2028_);
v___x_2038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2036_);
lean_ctor_set(v___x_2038_, 1, v___x_2037_);
v___x_2039_ = l_Lean_instInhabitedExpr;
v___x_2040_ = l_instInhabitedOfMonad___redArg(v___x_2038_, v___x_2039_);
v___f_2041_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2041_, 0, v___x_2040_);
v___x_7299__overap_2042_ = lean_panic_fn_borrowed(v___f_2041_, v_msg_2024_);
lean_dec_ref(v___f_2041_);
lean_inc_ref(v___y_2025_);
v___x_2043_ = lean_apply_3(v___x_7299__overap_2042_, v___y_2025_, v___y_2026_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2043_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2043_);
lean_dec_ref(v___x_2043_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2___boxed(lean_object* v_msg_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
lean_object* v_res_2048_; 
{
struct lean_results_1 _res = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v_msg_2044_, v___y_2045_, v___y_2046_);
v_res_2048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2048_, 0, _res.v0);
}
lean_dec_ref(v___y_2045_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(lean_object* v_a_2049_, lean_object* v_b_2050_, lean_object* v_x_2051_){
_start:
{
if (!lean_is_scalar(v_x_2051_))
{
lean_object* v_key_2052_; lean_object* v_value_2053_; lean_object* v_tail_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2066_; 
v_key_2052_ = lean_ctor_get(v_x_2051_, 0);
v_value_2053_ = lean_ctor_get(v_x_2051_, 1);
v_tail_2054_ = lean_ctor_get(v_x_2051_, 2);
v_isSharedCheck_2066_ = !lean_is_exclusive(v_x_2051_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2056_ = v_x_2051_;
v_isShared_2057_ = v_isSharedCheck_2066_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_tail_2054_);
lean_inc(v_value_2053_);
lean_inc(v_key_2052_);
lean_dec(v_x_2051_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2066_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
uint8_t v___x_2058_; 
v___x_2058_ = lean_expr_equal(v_key_2052_, v_a_2049_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; lean_object* v___x_2061_; 
v___x_2059_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2049_, v_b_2050_, v_tail_2054_);
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 2, v___x_2059_);
v___x_2061_ = v___x_2056_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_key_2052_);
lean_ctor_set(v_reuseFailAlloc_2062_, 1, v_value_2053_);
lean_ctor_set(v_reuseFailAlloc_2062_, 2, v___x_2059_);
v___x_2061_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
return v___x_2061_;
}
}
else
{
lean_object* v___x_2064_; 
lean_dec(v_value_2053_);
lean_dec(v_key_2052_);
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 1, v_b_2050_);
lean_ctor_set(v___x_2056_, 0, v_a_2049_);
v___x_2064_ = v___x_2056_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_a_2049_);
lean_ctor_set(v_reuseFailAlloc_2065_, 1, v_b_2050_);
lean_ctor_set(v_reuseFailAlloc_2065_, 2, v_tail_2054_);
v___x_2064_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
return v___x_2064_;
}
}
}
}
else
{
lean_dec(v_b_2050_);
lean_dec_ref(v_a_2049_);
return v_x_2051_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_2067_, lean_object* v_x_2068_){
_start:
{
if (!lean_is_scalar(v_x_2068_))
{
lean_object* v_key_2069_; lean_object* v_value_2070_; lean_object* v_tail_2071_; lean_object* v___x_2073_; uint8_t v_isShared_2074_; uint8_t v_isSharedCheck_2094_; 
v_key_2069_ = lean_ctor_get(v_x_2068_, 0);
v_value_2070_ = lean_ctor_get(v_x_2068_, 1);
v_tail_2071_ = lean_ctor_get(v_x_2068_, 2);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_x_2068_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2073_ = v_x_2068_;
v_isShared_2074_ = v_isSharedCheck_2094_;
goto v_resetjp_2072_;
}
else
{
lean_inc(v_tail_2071_);
lean_inc(v_value_2070_);
lean_inc(v_key_2069_);
lean_dec(v_x_2068_);
v___x_2073_ = lean_box(0);
v_isShared_2074_ = v_isSharedCheck_2094_;
goto v_resetjp_2072_;
}
v_resetjp_2072_:
{
lean_object* v___x_2075_; uint64_t v___x_2076_; uint64_t v___x_2077_; uint64_t v___x_2078_; uint64_t v_fold_2079_; uint64_t v___x_2080_; uint64_t v___x_2081_; uint64_t v___x_2082_; size_t v___x_2083_; size_t v___x_2084_; size_t v___x_2085_; size_t v___x_2086_; size_t v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2075_ = lean_array_get_size(v_x_2067_);
v___x_2076_ = l_Lean_Expr_hash(v_key_2069_);
v___x_2077_ = 32ULL;
v___x_2078_ = lean_uint64_shift_right(v___x_2076_, v___x_2077_);
v_fold_2079_ = lean_uint64_xor(v___x_2076_, v___x_2078_);
v___x_2080_ = 16ULL;
v___x_2081_ = lean_uint64_shift_right(v_fold_2079_, v___x_2080_);
v___x_2082_ = lean_uint64_xor(v_fold_2079_, v___x_2081_);
v___x_2083_ = lean_uint64_to_usize(v___x_2082_);
v___x_2084_ = lean_usize_of_nat(v___x_2075_);
v___x_2085_ = ((size_t)1ULL);
v___x_2086_ = lean_usize_sub(v___x_2084_, v___x_2085_);
v___x_2087_ = lean_usize_land(v___x_2083_, v___x_2086_);
v___x_2088_ = lean_array_uget_borrowed(v_x_2067_, v___x_2087_);
lean_inc(v___x_2088_);
if (v_isShared_2074_ == 0)
{
lean_ctor_set(v___x_2073_, 2, v___x_2088_);
v___x_2090_ = v___x_2073_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_key_2069_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_value_2070_);
lean_ctor_set(v_reuseFailAlloc_2093_, 2, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_array_uset(v_x_2067_, v___x_2087_, v___x_2090_);
v_x_2067_ = v___x_2091_;
v_x_2068_ = v_tail_2071_;
goto _start;
}
}
}
else
{
return v_x_2067_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(lean_object* v_i_2095_, lean_object* v_source_2096_, lean_object* v_target_2097_){
_start:
{
lean_object* v___x_2098_; uint8_t v___x_2099_; 
v___x_2098_ = lean_array_get_size(v_source_2096_);
v___x_2099_ = lean_nat_dec_lt(v_i_2095_, v___x_2098_);
if (v___x_2099_ == 0)
{
lean_dec_ref(v_source_2096_);
lean_dec(v_i_2095_);
return v_target_2097_;
}
else
{
lean_object* v_xs_2100_; lean_object* v_es_2101_; lean_object* v___x_2102_; lean_object* v_source_2103_; lean_object* v_target_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v_xs_2100_ = lean_ensure_exclusive_array(v_source_2096_);
v_es_2101_ = lean_array_fget_borrowed(v_xs_2100_, v_i_2095_);
v___x_2102_ = lean_box(0);
v_source_2103_ = lean_array_fset_exclusive_no_dec(v_xs_2100_, v_i_2095_, v___x_2102_);
v_target_2104_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_target_2097_, v_es_2101_);
v___x_2105_ = lean_unsigned_to_nat(1u);
v___x_2106_ = lean_nat_add(v_i_2095_, v___x_2105_);
lean_dec(v_i_2095_);
v_i_2095_ = v___x_2106_;
v_source_2096_ = v_source_2103_;
v_target_2097_ = v_target_2104_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(lean_object* v_data_2108_){
_start:
{
lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v_nbuckets_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v___x_2109_ = lean_array_get_size(v_data_2108_);
v___x_2110_ = lean_unsigned_to_nat(2u);
v_nbuckets_2111_ = lean_nat_mul(v___x_2109_, v___x_2110_);
v___x_2112_ = lean_unsigned_to_nat(0u);
v___x_2113_ = lean_box(0);
v___x_2114_ = lean_mk_array(v_nbuckets_2111_, v___x_2113_);
v___x_2115_ = lean_array_propagate_mark(v_data_2108_, v___x_2114_);
v___x_2116_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v___x_2112_, v_data_2108_, v___x_2115_);
return v___x_2116_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(lean_object* v_a_2117_, lean_object* v_x_2118_){
_start:
{
if (!lean_is_scalar(v_x_2118_))
{
lean_object* v_key_2120_; lean_object* v_tail_2121_; uint8_t v___x_2122_; 
v_key_2120_ = lean_ctor_get(v_x_2118_, 0);
v_tail_2121_ = lean_ctor_get(v_x_2118_, 2);
v___x_2122_ = lean_expr_equal(v_key_2120_, v_a_2117_);
if (v___x_2122_ == 0)
{
v_x_2118_ = v_tail_2121_;
goto _start;
}
else
{
return v___x_2122_;
}
}
else
{
uint8_t v___x_2119_; 
v___x_2119_ = 0;
return v___x_2119_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg___boxed(lean_object* v_a_2124_, lean_object* v_x_2125_){
_start:
{
uint8_t v_res_2126_; lean_object* v_r_2127_; 
v_res_2126_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2124_, v_x_2125_);
lean_dec(v_x_2125_);
lean_dec_ref(v_a_2124_);
v_r_2127_ = lean_box(v_res_2126_);
return v_r_2127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(lean_object* v_m_2128_, lean_object* v_a_2129_, lean_object* v_b_2130_){
_start:
{
lean_object* v_size_2131_; lean_object* v_buckets_2132_; lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2175_; 
v_size_2131_ = lean_ctor_get(v_m_2128_, 0);
v_buckets_2132_ = lean_ctor_get(v_m_2128_, 1);
v_isSharedCheck_2175_ = !lean_is_exclusive(v_m_2128_);
if (v_isSharedCheck_2175_ == 0)
{
v___x_2134_ = v_m_2128_;
v_isShared_2135_ = v_isSharedCheck_2175_;
goto v_resetjp_2133_;
}
else
{
lean_inc(v_buckets_2132_);
lean_inc(v_size_2131_);
lean_dec(v_m_2128_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2175_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
lean_object* v___x_2136_; uint64_t v___x_2137_; uint64_t v___x_2138_; uint64_t v___x_2139_; uint64_t v_fold_2140_; uint64_t v___x_2141_; uint64_t v___x_2142_; uint64_t v___x_2143_; size_t v___x_2144_; size_t v___x_2145_; size_t v___x_2146_; size_t v___x_2147_; size_t v___x_2148_; lean_object* v_bkt_2149_; uint8_t v___x_2150_; 
v___x_2136_ = lean_array_get_size(v_buckets_2132_);
v___x_2137_ = l_Lean_Expr_hash(v_a_2129_);
v___x_2138_ = 32ULL;
v___x_2139_ = lean_uint64_shift_right(v___x_2137_, v___x_2138_);
v_fold_2140_ = lean_uint64_xor(v___x_2137_, v___x_2139_);
v___x_2141_ = 16ULL;
v___x_2142_ = lean_uint64_shift_right(v_fold_2140_, v___x_2141_);
v___x_2143_ = lean_uint64_xor(v_fold_2140_, v___x_2142_);
v___x_2144_ = lean_uint64_to_usize(v___x_2143_);
v___x_2145_ = lean_usize_of_nat(v___x_2136_);
v___x_2146_ = ((size_t)1ULL);
v___x_2147_ = lean_usize_sub(v___x_2145_, v___x_2146_);
v___x_2148_ = lean_usize_land(v___x_2144_, v___x_2147_);
v_bkt_2149_ = lean_array_uget_borrowed(v_buckets_2132_, v___x_2148_);
v___x_2150_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2129_, v_bkt_2149_);
if (v___x_2150_ == 0)
{
lean_object* v___x_2151_; lean_object* v_size_x27_2152_; lean_object* v___x_2153_; lean_object* v_buckets_x27_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; uint8_t v___x_2160_; 
v___x_2151_ = lean_unsigned_to_nat(1u);
v_size_x27_2152_ = lean_nat_add(v_size_2131_, v___x_2151_);
lean_dec(v_size_2131_);
lean_inc(v_bkt_2149_);
v___x_2153_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2153_, 0, v_a_2129_);
lean_ctor_set(v___x_2153_, 1, v_b_2130_);
lean_ctor_set(v___x_2153_, 2, v_bkt_2149_);
v_buckets_x27_2154_ = lean_array_uset(v_buckets_2132_, v___x_2148_, v___x_2153_);
v___x_2155_ = lean_unsigned_to_nat(4u);
v___x_2156_ = lean_nat_mul(v_size_x27_2152_, v___x_2155_);
v___x_2157_ = lean_unsigned_to_nat(3u);
v___x_2158_ = lean_nat_div(v___x_2156_, v___x_2157_);
lean_dec(v___x_2156_);
v___x_2159_ = lean_array_get_size(v_buckets_x27_2154_);
v___x_2160_ = lean_nat_dec_le(v___x_2158_, v___x_2159_);
lean_dec(v___x_2158_);
if (v___x_2160_ == 0)
{
lean_object* v_val_2161_; lean_object* v___x_2163_; 
v_val_2161_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_buckets_x27_2154_);
if (v_isShared_2135_ == 0)
{
lean_ctor_set(v___x_2134_, 1, v_val_2161_);
lean_ctor_set(v___x_2134_, 0, v_size_x27_2152_);
v___x_2163_ = v___x_2134_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v_size_x27_2152_);
lean_ctor_set(v_reuseFailAlloc_2164_, 1, v_val_2161_);
v___x_2163_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
return v___x_2163_;
}
}
else
{
lean_object* v___x_2166_; 
if (v_isShared_2135_ == 0)
{
lean_ctor_set(v___x_2134_, 1, v_buckets_x27_2154_);
lean_ctor_set(v___x_2134_, 0, v_size_x27_2152_);
v___x_2166_ = v___x_2134_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_size_x27_2152_);
lean_ctor_set(v_reuseFailAlloc_2167_, 1, v_buckets_x27_2154_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
else
{
lean_object* v___x_2168_; lean_object* v_buckets_x27_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2173_; 
lean_inc(v_bkt_2149_);
v___x_2168_ = lean_box(0);
v_buckets_x27_2169_ = lean_array_uset(v_buckets_2132_, v___x_2148_, v___x_2168_);
v___x_2170_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2129_, v_b_2130_, v_bkt_2149_);
v___x_2171_ = lean_array_uset(v_buckets_x27_2169_, v___x_2148_, v___x_2170_);
if (v_isShared_2135_ == 0)
{
lean_ctor_set(v___x_2134_, 1, v___x_2171_);
v___x_2173_ = v___x_2134_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v_size_2131_);
lean_ctor_set(v_reuseFailAlloc_2174_, 1, v___x_2171_);
v___x_2173_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
return v___x_2173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(lean_object* v_a_2176_, lean_object* v_x_2177_){
_start:
{
if (!lean_is_scalar(v_x_2177_))
{
lean_object* v_key_2179_; lean_object* v_value_2180_; lean_object* v_tail_2181_; uint8_t v___x_2182_; 
v_key_2179_ = lean_ctor_get(v_x_2177_, 0);
v_value_2180_ = lean_ctor_get(v_x_2177_, 1);
v_tail_2181_ = lean_ctor_get(v_x_2177_, 2);
v___x_2182_ = lean_expr_equal(v_key_2179_, v_a_2176_);
if (v___x_2182_ == 0)
{
v_x_2177_ = v_tail_2181_;
goto _start;
}
else
{
lean_object* v___x_2184_; 
lean_inc(v_value_2180_);
v___x_2184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2184_, 0, v_value_2180_);
return v___x_2184_;
}
}
else
{
lean_object* v___x_2178_; 
v___x_2178_ = lean_box(0);
return v___x_2178_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg___boxed(lean_object* v_a_2185_, lean_object* v_x_2186_){
_start:
{
lean_object* v_res_2187_; 
v_res_2187_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2185_, v_x_2186_);
lean_dec(v_x_2186_);
lean_dec_ref(v_a_2185_);
return v_res_2187_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(lean_object* v_m_2188_, lean_object* v_a_2189_){
_start:
{
lean_object* v_buckets_2190_; lean_object* v___x_2191_; uint64_t v___x_2192_; uint64_t v___x_2193_; uint64_t v___x_2194_; uint64_t v_fold_2195_; uint64_t v___x_2196_; uint64_t v___x_2197_; uint64_t v___x_2198_; size_t v___x_2199_; size_t v___x_2200_; size_t v___x_2201_; size_t v___x_2202_; size_t v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
v_buckets_2190_ = lean_ctor_get(v_m_2188_, 1);
v___x_2191_ = lean_array_get_size(v_buckets_2190_);
v___x_2192_ = l_Lean_Expr_hash(v_a_2189_);
v___x_2193_ = 32ULL;
v___x_2194_ = lean_uint64_shift_right(v___x_2192_, v___x_2193_);
v_fold_2195_ = lean_uint64_xor(v___x_2192_, v___x_2194_);
v___x_2196_ = 16ULL;
v___x_2197_ = lean_uint64_shift_right(v_fold_2195_, v___x_2196_);
v___x_2198_ = lean_uint64_xor(v_fold_2195_, v___x_2197_);
v___x_2199_ = lean_uint64_to_usize(v___x_2198_);
v___x_2200_ = lean_usize_of_nat(v___x_2191_);
v___x_2201_ = ((size_t)1ULL);
v___x_2202_ = lean_usize_sub(v___x_2200_, v___x_2201_);
v___x_2203_ = lean_usize_land(v___x_2199_, v___x_2202_);
v___x_2204_ = lean_array_uget_borrowed(v_buckets_2190_, v___x_2203_);
v___x_2205_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2189_, v___x_2204_);
return v___x_2205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg___boxed(lean_object* v_m_2206_, lean_object* v_a_2207_){
_start:
{
lean_object* v_res_2208_; 
v_res_2208_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2206_, v_a_2207_);
lean_dec_ref(v_a_2207_);
lean_dec_ref(v_m_2206_);
return v_res_2208_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1(void){
_start:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2210_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_2211_ = lean_unsigned_to_nat(26u);
v___x_2212_ = lean_unsigned_to_nat(181u);
v___x_2213_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__0));
v___x_2214_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2215_ = l_mkPanicMessageWithDecl(v___x_2214_, v___x_2213_, v___x_2212_, v___x_2211_, v___x_2210_);
return v___x_2215_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_removeMData(lean_object* v_e_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_){
_start:
{
lean_object* v_e_x27_2221_; lean_object* v_visitedNames_2222_; lean_object* v_visitedLevels_2223_; lean_object* v_visitedExprs_2224_; lean_object* v_visitedConstants_2225_; lean_object* v_noMDataExprs_2226_; uint8_t v_exportMData_2227_; uint8_t v_exportUnsafe_2228_; uint8_t v_ignoreMissing_2229_; lean_object* v_recursorMap_2230_; lean_object* v_e_x27_2236_; lean_object* v___y_2237_; lean_object* v_visitedNames_2247_; lean_object* v_visitedLevels_2248_; lean_object* v_visitedExprs_2249_; lean_object* v_visitedConstants_2250_; lean_object* v_noMDataExprs_2251_; uint8_t v_exportMData_2252_; uint8_t v_exportUnsafe_2253_; uint8_t v_ignoreMissing_2254_; lean_object* v_recursorMap_2255_; lean_object* v___x_2256_; 
v_visitedNames_2247_ = lean_ctor_get(v_a_2218_, 0);
v_visitedLevels_2248_ = lean_ctor_get(v_a_2218_, 1);
v_visitedExprs_2249_ = lean_ctor_get(v_a_2218_, 2);
v_visitedConstants_2250_ = lean_ctor_get(v_a_2218_, 3);
v_noMDataExprs_2251_ = lean_ctor_get(v_a_2218_, 4);
v_exportMData_2252_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*6);
v_exportUnsafe_2253_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*6 + 1);
v_ignoreMissing_2254_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*6 + 2);
v_recursorMap_2255_ = lean_ctor_get(v_a_2218_, 5);
v___x_2256_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_noMDataExprs_2251_, v_e_2216_);
if (lean_obj_tag(v___x_2256_) == 1)
{
lean_object* v_val_2257_; lean_object* v___x_2258_; uint8_t v_tag_2259_; 
lean_dec_ref(v_e_2216_);
v_val_2257_ = lean_ctor_get(v___x_2256_, 0);
lean_inc(v_val_2257_);
lean_dec_ref_known(v___x_2256_, 1);
v___x_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2258_, 0, v_val_2257_);
lean_ctor_set(v___x_2258_, 1, v_a_2218_);
v_tag_2259_ = 0;
struct lean_results_1 _res = {v___x_2258_, v_tag_2259_};
return _res;
}
else
{
lean_dec(v___x_2256_);
switch(lean_ptr_tag(v_e_2216_))
{
case 1:
{
lean_object* v___x_2260_; lean_object* v___y_2261_; uint8_t v___y_2262_; 
v___x_2260_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2260_, v_a_2217_, v_a_2218_);
v___y_2261_ = _res.v0;
v___y_2262_ = _res.v1;
}
if (v___y_2262_ == 0)
{
lean_object* v_fst_2263_; lean_object* v_snd_2264_; 
v_fst_2263_ = lean_ctor_get(v___y_2261_, 0);
lean_inc(v_fst_2263_);
v_snd_2264_ = lean_ctor_get(v___y_2261_, 1);
lean_inc(v_snd_2264_);
lean_dec(v___y_2261_);
v_e_x27_2236_ = v_fst_2263_;
v___y_2237_ = v_snd_2264_;
goto v___jp_2235_;
}
else
{
lean_dec_ref_known(v_e_2216_, 1);
struct lean_results_1 _res = {v___y_2261_, v___y_2262_};
return _res;
}
}
case 2:
{
lean_object* v___x_2265_; lean_object* v___y_2266_; uint8_t v___y_2267_; 
v___x_2265_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2265_, v_a_2217_, v_a_2218_);
v___y_2266_ = _res.v0;
v___y_2267_ = _res.v1;
}
if (v___y_2267_ == 0)
{
lean_object* v_fst_2268_; lean_object* v_snd_2269_; 
v_fst_2268_ = lean_ctor_get(v___y_2266_, 0);
lean_inc(v_fst_2268_);
v_snd_2269_ = lean_ctor_get(v___y_2266_, 1);
lean_inc(v_snd_2269_);
lean_dec(v___y_2266_);
v_e_x27_2236_ = v_fst_2268_;
v___y_2237_ = v_snd_2269_;
goto v___jp_2235_;
}
else
{
lean_dec_ref_known(v_e_2216_, 1);
struct lean_results_1 _res = {v___y_2266_, v___y_2267_};
return _res;
}
}
case 5:
{
lean_object* v_fn_2270_; lean_object* v_arg_2271_; lean_object* v___y_2272_; uint8_t v___y_2273_; 
v_fn_2270_ = lean_ctor_get(v_e_2216_, 0);
v_arg_2271_ = lean_ctor_get(v_e_2216_, 1);
lean_inc_ref(v_fn_2270_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_fn_2270_, v_a_2217_, v_a_2218_);
v___y_2272_ = _res.v0;
v___y_2273_ = _res.v1;
}
if (v___y_2273_ == 0)
{
lean_object* v_fst_2274_; lean_object* v_snd_2275_; lean_object* v___y_2276_; uint8_t v___y_2277_; 
v_fst_2274_ = lean_ctor_get(v___y_2272_, 0);
lean_inc(v_fst_2274_);
v_snd_2275_ = lean_ctor_get(v___y_2272_, 1);
lean_inc(v_snd_2275_);
lean_dec(v___y_2272_);
lean_inc_ref(v_arg_2271_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_arg_2271_, v_a_2217_, v_snd_2275_);
v___y_2276_ = _res.v0;
v___y_2277_ = _res.v1;
}
if (v___y_2277_ == 0)
{
lean_object* v_fst_2278_; lean_object* v_snd_2279_; size_t v___x_2280_; size_t v___x_2281_; uint8_t v___x_2282_; 
v_fst_2278_ = lean_ctor_get(v___y_2276_, 0);
lean_inc(v_fst_2278_);
v_snd_2279_ = lean_ctor_get(v___y_2276_, 1);
lean_inc(v_snd_2279_);
lean_dec(v___y_2276_);
v___x_2280_ = lean_ptr_addr(v_fn_2270_);
v___x_2281_ = lean_ptr_addr(v_fst_2274_);
v___x_2282_ = lean_usize_dec_eq(v___x_2280_, v___x_2281_);
if (v___x_2282_ == 0)
{
lean_object* v___x_2283_; 
v___x_2283_ = l_Lean_Expr_app___override(v_fst_2274_, v_fst_2278_);
v_e_x27_2236_ = v___x_2283_;
v___y_2237_ = v_snd_2279_;
goto v___jp_2235_;
}
else
{
size_t v___x_2284_; size_t v___x_2285_; uint8_t v___x_2286_; 
v___x_2284_ = lean_ptr_addr(v_arg_2271_);
v___x_2285_ = lean_ptr_addr(v_fst_2278_);
v___x_2286_ = lean_usize_dec_eq(v___x_2284_, v___x_2285_);
if (v___x_2286_ == 0)
{
lean_object* v___x_2287_; 
v___x_2287_ = l_Lean_Expr_app___override(v_fst_2274_, v_fst_2278_);
v_e_x27_2236_ = v___x_2287_;
v___y_2237_ = v_snd_2279_;
goto v___jp_2235_;
}
else
{
lean_dec(v_fst_2278_);
lean_dec(v_fst_2274_);
lean_inc_ref(v_e_2216_);
v_e_x27_2236_ = v_e_2216_;
v___y_2237_ = v_snd_2279_;
goto v___jp_2235_;
}
}
}
else
{
lean_dec(v_fst_2274_);
lean_dec_ref_known(v_e_2216_, 2);
struct lean_results_1 _res = {v___y_2276_, v___y_2277_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2216_, 2);
struct lean_results_1 _res = {v___y_2272_, v___y_2273_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_2288_; lean_object* v_binderType_2289_; lean_object* v_body_2290_; uint8_t v_binderInfo_2291_; lean_object* v___y_2292_; uint8_t v___y_2293_; 
v_binderName_2288_ = lean_ctor_get(v_e_2216_, 0);
v_binderType_2289_ = lean_ctor_get(v_e_2216_, 1);
v_body_2290_ = lean_ctor_get(v_e_2216_, 2);
v_binderInfo_2291_ = lean_ctor_get_uint8(v_e_2216_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2289_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2289_, v_a_2217_, v_a_2218_);
v___y_2292_ = _res.v0;
v___y_2293_ = _res.v1;
}
if (v___y_2293_ == 0)
{
lean_object* v_fst_2294_; lean_object* v_snd_2295_; lean_object* v___y_2296_; uint8_t v___y_2297_; 
v_fst_2294_ = lean_ctor_get(v___y_2292_, 0);
lean_inc(v_fst_2294_);
v_snd_2295_ = lean_ctor_get(v___y_2292_, 1);
lean_inc(v_snd_2295_);
lean_dec(v___y_2292_);
lean_inc_ref(v_body_2290_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2290_, v_a_2217_, v_snd_2295_);
v___y_2296_ = _res.v0;
v___y_2297_ = _res.v1;
}
if (v___y_2297_ == 0)
{
lean_object* v_fst_2298_; lean_object* v_snd_2299_; size_t v___x_2300_; size_t v___x_2301_; uint8_t v___x_2302_; 
v_fst_2298_ = lean_ctor_get(v___y_2296_, 0);
lean_inc(v_fst_2298_);
v_snd_2299_ = lean_ctor_get(v___y_2296_, 1);
lean_inc(v_snd_2299_);
lean_dec(v___y_2296_);
v___x_2300_ = lean_ptr_addr(v_binderType_2289_);
v___x_2301_ = lean_ptr_addr(v_fst_2294_);
v___x_2302_ = lean_usize_dec_eq(v___x_2300_, v___x_2301_);
if (v___x_2302_ == 0)
{
lean_object* v___x_2303_; 
lean_inc(v_binderName_2288_);
v___x_2303_ = l_Lean_Expr_lam___override(v_binderName_2288_, v_fst_2294_, v_fst_2298_, v_binderInfo_2291_);
v_e_x27_2236_ = v___x_2303_;
v___y_2237_ = v_snd_2299_;
goto v___jp_2235_;
}
else
{
size_t v___x_2304_; size_t v___x_2305_; uint8_t v___x_2306_; 
v___x_2304_ = lean_ptr_addr(v_body_2290_);
v___x_2305_ = lean_ptr_addr(v_fst_2298_);
v___x_2306_ = lean_usize_dec_eq(v___x_2304_, v___x_2305_);
if (v___x_2306_ == 0)
{
lean_object* v___x_2307_; 
lean_inc(v_binderName_2288_);
v___x_2307_ = l_Lean_Expr_lam___override(v_binderName_2288_, v_fst_2294_, v_fst_2298_, v_binderInfo_2291_);
v_e_x27_2236_ = v___x_2307_;
v___y_2237_ = v_snd_2299_;
goto v___jp_2235_;
}
else
{
uint8_t v___x_2308_; 
v___x_2308_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2291_, v_binderInfo_2291_);
if (v___x_2308_ == 0)
{
lean_object* v___x_2309_; 
lean_inc(v_binderName_2288_);
v___x_2309_ = l_Lean_Expr_lam___override(v_binderName_2288_, v_fst_2294_, v_fst_2298_, v_binderInfo_2291_);
v_e_x27_2236_ = v___x_2309_;
v___y_2237_ = v_snd_2299_;
goto v___jp_2235_;
}
else
{
lean_dec(v_fst_2298_);
lean_dec(v_fst_2294_);
lean_inc_ref(v_e_2216_);
v_e_x27_2236_ = v_e_2216_;
v___y_2237_ = v_snd_2299_;
goto v___jp_2235_;
}
}
}
}
else
{
lean_dec(v_fst_2294_);
lean_dec_ref_known(v_e_2216_, 3);
struct lean_results_1 _res = {v___y_2296_, v___y_2297_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2216_, 3);
struct lean_results_1 _res = {v___y_2292_, v___y_2293_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_2310_; lean_object* v_binderType_2311_; lean_object* v_body_2312_; uint8_t v_binderInfo_2313_; lean_object* v___y_2314_; uint8_t v___y_2315_; 
v_binderName_2310_ = lean_ctor_get(v_e_2216_, 0);
v_binderType_2311_ = lean_ctor_get(v_e_2216_, 1);
v_body_2312_ = lean_ctor_get(v_e_2216_, 2);
v_binderInfo_2313_ = lean_ctor_get_uint8(v_e_2216_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2311_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2311_, v_a_2217_, v_a_2218_);
v___y_2314_ = _res.v0;
v___y_2315_ = _res.v1;
}
if (v___y_2315_ == 0)
{
lean_object* v_fst_2316_; lean_object* v_snd_2317_; lean_object* v___y_2318_; uint8_t v___y_2319_; 
v_fst_2316_ = lean_ctor_get(v___y_2314_, 0);
lean_inc(v_fst_2316_);
v_snd_2317_ = lean_ctor_get(v___y_2314_, 1);
lean_inc(v_snd_2317_);
lean_dec(v___y_2314_);
lean_inc_ref(v_body_2312_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2312_, v_a_2217_, v_snd_2317_);
v___y_2318_ = _res.v0;
v___y_2319_ = _res.v1;
}
if (v___y_2319_ == 0)
{
lean_object* v_fst_2320_; lean_object* v_snd_2321_; size_t v___x_2322_; size_t v___x_2323_; uint8_t v___x_2324_; 
v_fst_2320_ = lean_ctor_get(v___y_2318_, 0);
lean_inc(v_fst_2320_);
v_snd_2321_ = lean_ctor_get(v___y_2318_, 1);
lean_inc(v_snd_2321_);
lean_dec(v___y_2318_);
v___x_2322_ = lean_ptr_addr(v_binderType_2311_);
v___x_2323_ = lean_ptr_addr(v_fst_2316_);
v___x_2324_ = lean_usize_dec_eq(v___x_2322_, v___x_2323_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2325_; 
lean_inc(v_binderName_2310_);
v___x_2325_ = l_Lean_Expr_forallE___override(v_binderName_2310_, v_fst_2316_, v_fst_2320_, v_binderInfo_2313_);
v_e_x27_2236_ = v___x_2325_;
v___y_2237_ = v_snd_2321_;
goto v___jp_2235_;
}
else
{
size_t v___x_2326_; size_t v___x_2327_; uint8_t v___x_2328_; 
v___x_2326_ = lean_ptr_addr(v_body_2312_);
v___x_2327_ = lean_ptr_addr(v_fst_2320_);
v___x_2328_ = lean_usize_dec_eq(v___x_2326_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_object* v___x_2329_; 
lean_inc(v_binderName_2310_);
v___x_2329_ = l_Lean_Expr_forallE___override(v_binderName_2310_, v_fst_2316_, v_fst_2320_, v_binderInfo_2313_);
v_e_x27_2236_ = v___x_2329_;
v___y_2237_ = v_snd_2321_;
goto v___jp_2235_;
}
else
{
uint8_t v___x_2330_; 
v___x_2330_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2313_, v_binderInfo_2313_);
if (v___x_2330_ == 0)
{
lean_object* v___x_2331_; 
lean_inc(v_binderName_2310_);
v___x_2331_ = l_Lean_Expr_forallE___override(v_binderName_2310_, v_fst_2316_, v_fst_2320_, v_binderInfo_2313_);
v_e_x27_2236_ = v___x_2331_;
v___y_2237_ = v_snd_2321_;
goto v___jp_2235_;
}
else
{
lean_dec(v_fst_2320_);
lean_dec(v_fst_2316_);
lean_inc_ref(v_e_2216_);
v_e_x27_2236_ = v_e_2216_;
v___y_2237_ = v_snd_2321_;
goto v___jp_2235_;
}
}
}
}
else
{
lean_dec(v_fst_2316_);
lean_dec_ref_known(v_e_2216_, 3);
struct lean_results_1 _res = {v___y_2318_, v___y_2319_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2216_, 3);
struct lean_results_1 _res = {v___y_2314_, v___y_2315_};
return _res;
}
}
case 8:
{
lean_object* v_declName_2332_; lean_object* v_type_2333_; lean_object* v_value_2334_; lean_object* v_body_2335_; uint8_t v_nondep_2336_; lean_object* v___y_2337_; uint8_t v___y_2338_; 
v_declName_2332_ = lean_ctor_get(v_e_2216_, 0);
v_type_2333_ = lean_ctor_get(v_e_2216_, 1);
v_value_2334_ = lean_ctor_get(v_e_2216_, 2);
v_body_2335_ = lean_ctor_get(v_e_2216_, 3);
v_nondep_2336_ = lean_ctor_get_uint8(v_e_2216_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2333_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_type_2333_, v_a_2217_, v_a_2218_);
v___y_2337_ = _res.v0;
v___y_2338_ = _res.v1;
}
if (v___y_2338_ == 0)
{
lean_object* v_fst_2339_; lean_object* v_snd_2340_; lean_object* v___y_2341_; uint8_t v___y_2342_; 
v_fst_2339_ = lean_ctor_get(v___y_2337_, 0);
lean_inc(v_fst_2339_);
v_snd_2340_ = lean_ctor_get(v___y_2337_, 1);
lean_inc(v_snd_2340_);
lean_dec(v___y_2337_);
lean_inc_ref(v_value_2334_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_value_2334_, v_a_2217_, v_snd_2340_);
v___y_2341_ = _res.v0;
v___y_2342_ = _res.v1;
}
if (v___y_2342_ == 0)
{
lean_object* v_fst_2343_; lean_object* v_snd_2344_; lean_object* v___y_2345_; uint8_t v___y_2346_; 
v_fst_2343_ = lean_ctor_get(v___y_2341_, 0);
lean_inc(v_fst_2343_);
v_snd_2344_ = lean_ctor_get(v___y_2341_, 1);
lean_inc(v_snd_2344_);
lean_dec(v___y_2341_);
lean_inc_ref(v_body_2335_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2335_, v_a_2217_, v_snd_2344_);
v___y_2345_ = _res.v0;
v___y_2346_ = _res.v1;
}
if (v___y_2346_ == 0)
{
lean_object* v_fst_2347_; lean_object* v_snd_2348_; size_t v___x_2349_; size_t v___x_2350_; uint8_t v___x_2351_; 
v_fst_2347_ = lean_ctor_get(v___y_2345_, 0);
lean_inc(v_fst_2347_);
v_snd_2348_ = lean_ctor_get(v___y_2345_, 1);
lean_inc(v_snd_2348_);
lean_dec(v___y_2345_);
v___x_2349_ = lean_ptr_addr(v_type_2333_);
v___x_2350_ = lean_ptr_addr(v_fst_2339_);
v___x_2351_ = lean_usize_dec_eq(v___x_2349_, v___x_2350_);
if (v___x_2351_ == 0)
{
lean_object* v___x_2352_; 
lean_inc(v_declName_2332_);
v___x_2352_ = l_Lean_Expr_letE___override(v_declName_2332_, v_fst_2339_, v_fst_2343_, v_fst_2347_, v_nondep_2336_);
v_e_x27_2236_ = v___x_2352_;
v___y_2237_ = v_snd_2348_;
goto v___jp_2235_;
}
else
{
size_t v___x_2353_; size_t v___x_2354_; uint8_t v___x_2355_; 
v___x_2353_ = lean_ptr_addr(v_value_2334_);
v___x_2354_ = lean_ptr_addr(v_fst_2343_);
v___x_2355_ = lean_usize_dec_eq(v___x_2353_, v___x_2354_);
if (v___x_2355_ == 0)
{
lean_object* v___x_2356_; 
lean_inc(v_declName_2332_);
v___x_2356_ = l_Lean_Expr_letE___override(v_declName_2332_, v_fst_2339_, v_fst_2343_, v_fst_2347_, v_nondep_2336_);
v_e_x27_2236_ = v___x_2356_;
v___y_2237_ = v_snd_2348_;
goto v___jp_2235_;
}
else
{
size_t v___x_2357_; size_t v___x_2358_; uint8_t v___x_2359_; 
v___x_2357_ = lean_ptr_addr(v_body_2335_);
v___x_2358_ = lean_ptr_addr(v_fst_2347_);
v___x_2359_ = lean_usize_dec_eq(v___x_2357_, v___x_2358_);
if (v___x_2359_ == 0)
{
lean_object* v___x_2360_; 
lean_inc(v_declName_2332_);
v___x_2360_ = l_Lean_Expr_letE___override(v_declName_2332_, v_fst_2339_, v_fst_2343_, v_fst_2347_, v_nondep_2336_);
v_e_x27_2236_ = v___x_2360_;
v___y_2237_ = v_snd_2348_;
goto v___jp_2235_;
}
else
{
lean_dec(v_fst_2347_);
lean_dec(v_fst_2343_);
lean_dec(v_fst_2339_);
lean_inc_ref(v_e_2216_);
v_e_x27_2236_ = v_e_2216_;
v___y_2237_ = v_snd_2348_;
goto v___jp_2235_;
}
}
}
}
else
{
lean_dec(v_fst_2343_);
lean_dec(v_fst_2339_);
lean_dec_ref_known(v_e_2216_, 4);
struct lean_results_1 _res = {v___y_2345_, v___y_2346_};
return _res;
}
}
else
{
lean_dec(v_fst_2339_);
lean_dec_ref_known(v_e_2216_, 4);
struct lean_results_1 _res = {v___y_2341_, v___y_2342_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2216_, 4);
struct lean_results_1 _res = {v___y_2337_, v___y_2338_};
return _res;
}
}
case 10:
{
lean_object* v_expr_2361_; lean_object* v___y_2362_; uint8_t v___y_2363_; 
v_expr_2361_ = lean_ctor_get(v_e_2216_, 1);
lean_inc_ref(v_expr_2361_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_expr_2361_, v_a_2217_, v_a_2218_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_object* v_fst_2364_; lean_object* v_snd_2365_; 
v_fst_2364_ = lean_ctor_get(v___y_2362_, 0);
lean_inc(v_fst_2364_);
v_snd_2365_ = lean_ctor_get(v___y_2362_, 1);
lean_inc(v_snd_2365_);
lean_dec(v___y_2362_);
v_e_x27_2236_ = v_fst_2364_;
v___y_2237_ = v_snd_2365_;
goto v___jp_2235_;
}
else
{
lean_dec_ref_known(v_e_2216_, 2);
struct lean_results_1 _res = {v___y_2362_, v___y_2363_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2366_; lean_object* v_idx_2367_; lean_object* v_struct_2368_; lean_object* v___y_2369_; uint8_t v___y_2370_; 
v_typeName_2366_ = lean_ctor_get(v_e_2216_, 0);
v_idx_2367_ = lean_ctor_get(v_e_2216_, 1);
v_struct_2368_ = lean_ctor_get(v_e_2216_, 2);
lean_inc_ref(v_struct_2368_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_struct_2368_, v_a_2217_, v_a_2218_);
v___y_2369_ = _res.v0;
v___y_2370_ = _res.v1;
}
if (v___y_2370_ == 0)
{
lean_object* v_fst_2371_; lean_object* v_snd_2372_; size_t v___x_2373_; size_t v___x_2374_; uint8_t v___x_2375_; 
v_fst_2371_ = lean_ctor_get(v___y_2369_, 0);
lean_inc(v_fst_2371_);
v_snd_2372_ = lean_ctor_get(v___y_2369_, 1);
lean_inc(v_snd_2372_);
lean_dec(v___y_2369_);
v___x_2373_ = lean_ptr_addr(v_struct_2368_);
v___x_2374_ = lean_ptr_addr(v_fst_2371_);
v___x_2375_ = lean_usize_dec_eq(v___x_2373_, v___x_2374_);
if (v___x_2375_ == 0)
{
lean_object* v___x_2376_; 
lean_inc(v_idx_2367_);
lean_inc(v_typeName_2366_);
v___x_2376_ = l_Lean_Expr_proj___override(v_typeName_2366_, v_idx_2367_, v_fst_2371_);
v_e_x27_2236_ = v___x_2376_;
v___y_2237_ = v_snd_2372_;
goto v___jp_2235_;
}
else
{
lean_dec(v_fst_2371_);
lean_inc_ref(v_e_2216_);
v_e_x27_2236_ = v_e_2216_;
v___y_2237_ = v_snd_2372_;
goto v___jp_2235_;
}
}
else
{
lean_dec_ref_known(v_e_2216_, 3);
struct lean_results_1 _res = {v___y_2369_, v___y_2370_};
return _res;
}
}
default: 
{
lean_inc(v_recursorMap_2255_);
lean_inc_ref(v_noMDataExprs_2251_);
lean_inc_ref(v_visitedConstants_2250_);
lean_inc_ref(v_visitedExprs_2249_);
lean_inc_ref(v_visitedLevels_2248_);
lean_inc_ref(v_visitedNames_2247_);
lean_dec_ref(v_a_2218_);
lean_inc_ref(v_e_2216_);
v_e_x27_2221_ = v_e_2216_;
v_visitedNames_2222_ = v_visitedNames_2247_;
v_visitedLevels_2223_ = v_visitedLevels_2248_;
v_visitedExprs_2224_ = v_visitedExprs_2249_;
v_visitedConstants_2225_ = v_visitedConstants_2250_;
v_noMDataExprs_2226_ = v_noMDataExprs_2251_;
v_exportMData_2227_ = v_exportMData_2252_;
v_exportUnsafe_2228_ = v_exportUnsafe_2253_;
v_ignoreMissing_2229_ = v_ignoreMissing_2254_;
v_recursorMap_2230_ = v_recursorMap_2255_;
goto v___jp_2220_;
}
}
}
v___jp_2220_:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; uint8_t v_tag_2234_; 
lean_inc_ref(v_e_x27_2221_);
v___x_2231_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_noMDataExprs_2226_, v_e_2216_, v_e_x27_2221_);
v___x_2232_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2232_, 0, v_visitedNames_2222_);
lean_ctor_set(v___x_2232_, 1, v_visitedLevels_2223_);
lean_ctor_set(v___x_2232_, 2, v_visitedExprs_2224_);
lean_ctor_set(v___x_2232_, 3, v_visitedConstants_2225_);
lean_ctor_set(v___x_2232_, 4, v___x_2231_);
lean_ctor_set(v___x_2232_, 5, v_recursorMap_2230_);
lean_ctor_set_uint8(v___x_2232_, sizeof(void*)*6, v_exportMData_2227_);
lean_ctor_set_uint8(v___x_2232_, sizeof(void*)*6 + 1, v_exportUnsafe_2228_);
lean_ctor_set_uint8(v___x_2232_, sizeof(void*)*6 + 2, v_ignoreMissing_2229_);
v___x_2233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2233_, 0, v_e_x27_2221_);
lean_ctor_set(v___x_2233_, 1, v___x_2232_);
v_tag_2234_ = 0;
struct lean_results_1 _res = {v___x_2233_, v_tag_2234_};
return _res;
}
v___jp_2235_:
{
lean_object* v_visitedNames_2238_; lean_object* v_visitedLevels_2239_; lean_object* v_visitedExprs_2240_; lean_object* v_visitedConstants_2241_; lean_object* v_noMDataExprs_2242_; uint8_t v_exportMData_2243_; uint8_t v_exportUnsafe_2244_; uint8_t v_ignoreMissing_2245_; lean_object* v_recursorMap_2246_; 
v_visitedNames_2238_ = lean_ctor_get(v___y_2237_, 0);
lean_inc_ref(v_visitedNames_2238_);
v_visitedLevels_2239_ = lean_ctor_get(v___y_2237_, 1);
lean_inc_ref(v_visitedLevels_2239_);
v_visitedExprs_2240_ = lean_ctor_get(v___y_2237_, 2);
lean_inc_ref(v_visitedExprs_2240_);
v_visitedConstants_2241_ = lean_ctor_get(v___y_2237_, 3);
lean_inc_ref(v_visitedConstants_2241_);
v_noMDataExprs_2242_ = lean_ctor_get(v___y_2237_, 4);
lean_inc_ref(v_noMDataExprs_2242_);
v_exportMData_2243_ = lean_ctor_get_uint8(v___y_2237_, sizeof(void*)*6);
v_exportUnsafe_2244_ = lean_ctor_get_uint8(v___y_2237_, sizeof(void*)*6 + 1);
v_ignoreMissing_2245_ = lean_ctor_get_uint8(v___y_2237_, sizeof(void*)*6 + 2);
v_recursorMap_2246_ = lean_ctor_get(v___y_2237_, 5);
lean_inc(v_recursorMap_2246_);
lean_dec_ref(v___y_2237_);
v_e_x27_2221_ = v_e_x27_2236_;
v_visitedNames_2222_ = v_visitedNames_2238_;
v_visitedLevels_2223_ = v_visitedLevels_2239_;
v_visitedExprs_2224_ = v_visitedExprs_2240_;
v_visitedConstants_2225_ = v_visitedConstants_2241_;
v_noMDataExprs_2226_ = v_noMDataExprs_2242_;
v_exportMData_2227_ = v_exportMData_2243_;
v_exportUnsafe_2228_ = v_exportUnsafe_2244_;
v_ignoreMissing_2229_ = v_ignoreMissing_2245_;
v_recursorMap_2230_ = v_recursorMap_2246_;
goto v___jp_2220_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData___boxed(lean_object* v_e_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v_res_2381_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_2377_, v_a_2378_, v_a_2379_);
v_res_2381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2381_, 0, _res.v0);
}
lean_dec_ref(v_a_2378_);
return v_res_2381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0(lean_object* v_00_u03b2_2382_, lean_object* v_m_2383_, lean_object* v_a_2384_, lean_object* v_b_2385_){
_start:
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_m_2383_, v_a_2384_, v_b_2385_);
return v___x_2386_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(lean_object* v_00_u03b2_2387_, lean_object* v_m_2388_, lean_object* v_a_2389_){
_start:
{
lean_object* v___x_2390_; 
v___x_2390_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2388_, v_a_2389_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___boxed(lean_object* v_00_u03b2_2391_, lean_object* v_m_2392_, lean_object* v_a_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(v_00_u03b2_2391_, v_m_2392_, v_a_2393_);
lean_dec_ref(v_a_2393_);
lean_dec_ref(v_m_2392_);
return v_res_2394_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(lean_object* v_00_u03b2_2395_, lean_object* v_a_2396_, lean_object* v_x_2397_){
_start:
{
uint8_t v___x_2398_; 
v___x_2398_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2396_, v_x_2397_);
return v___x_2398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2399_, lean_object* v_a_2400_, lean_object* v_x_2401_){
_start:
{
uint8_t v_res_2402_; lean_object* v_r_2403_; 
v_res_2402_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(v_00_u03b2_2399_, v_a_2400_, v_x_2401_);
lean_dec(v_x_2401_);
lean_dec_ref(v_a_2400_);
v_r_2403_ = lean_box(v_res_2402_);
return v_r_2403_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1(lean_object* v_00_u03b2_2404_, lean_object* v_data_2405_){
_start:
{
lean_object* v___x_2406_; 
v___x_2406_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_data_2405_);
return v___x_2406_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2(lean_object* v_00_u03b2_2407_, lean_object* v_a_2408_, lean_object* v_b_2409_, lean_object* v_x_2410_){
_start:
{
lean_object* v___x_2411_; 
v___x_2411_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2408_, v_b_2409_, v_x_2410_);
return v___x_2411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(lean_object* v_00_u03b2_2412_, lean_object* v_a_2413_, lean_object* v_x_2414_){
_start:
{
lean_object* v___x_2415_; 
v___x_2415_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2413_, v_x_2414_);
return v___x_2415_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2416_, lean_object* v_a_2417_, lean_object* v_x_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(v_00_u03b2_2416_, v_a_2417_, v_x_2418_);
lean_dec(v_x_2418_);
lean_dec_ref(v_a_2417_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2420_, lean_object* v_i_2421_, lean_object* v_source_2422_, lean_object* v_target_2423_){
_start:
{
lean_object* v___x_2424_; 
v___x_2424_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v_i_2421_, v_source_2422_, v_target_2423_);
return v___x_2424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2425_, lean_object* v_x_2426_, lean_object* v_x_2427_){
_start:
{
lean_object* v___x_2428_; 
v___x_2428_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_x_2426_, v_x_2427_);
return v___x_2428_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(lean_object* v_d_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_){
_start:
{
lean_object* v_out_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; uint8_t v___x_2440_; 
v_out_2433_ = lean_ctor_get(v_a_2430_, 1);
v___x_2434_ = lean_st_ref_take(v_out_2433_);
v___x_2435_ = l_LeanExport_Scan_writeDeclLine(v_d_2429_, v___x_2434_);
v___x_2436_ = lean_st_ref_put(v_out_2433_, v___x_2435_);
v___x_2437_ = lean_st_ref_get(v_out_2433_);
v___x_2438_ = lean_unsigned_to_nat(1048576u);
v___x_2439_ = lean_byte_array_size(v___x_2437_);
lean_dec(v___x_2437_);
v___x_2440_ = lean_nat_dec_le(v___x_2438_, v___x_2439_);
if (v___x_2440_ == 0)
{
lean_object* v___x_2441_; lean_object* v___x_2442_; uint8_t v_tag_2443_; 
v___x_2441_ = lean_box(0);
v___x_2442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2441_);
lean_ctor_set(v___x_2442_, 1, v_a_2431_);
v_tag_2443_ = 0;
struct lean_results_1 _res = {v___x_2442_, v_tag_2443_};
return _res;
}
else
{
lean_object* v___y_2444_; uint8_t v___y_2445_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_2433_);
v___y_2444_ = _res.v0;
v___y_2445_ = _res.v1;
}
if (v___y_2445_ == 0)
{
lean_object* v___x_2446_; uint8_t v_tag_2447_; 
v___x_2446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2446_, 0, v___y_2444_);
lean_ctor_set(v___x_2446_, 1, v_a_2431_);
v_tag_2447_ = 0;
struct lean_results_1 _res = {v___x_2446_, v_tag_2447_};
return _res;
}
else
{
uint8_t v_tag_2448_; 
lean_dec_ref(v_a_2431_);
v_tag_2448_ = 1;
struct lean_results_1 _res = {v___y_2444_, v_tag_2448_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj___boxed(lean_object* v_d_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_){
_start:
{
lean_object* v_res_2453_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v_d_2449_, v_a_2450_, v_a_2451_);
v_res_2453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2453_, 0, _res.v0);
}
lean_dec_ref(v_a_2450_);
return v_res_2453_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpExprAux_spec__24(lean_object* v_msg_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_){
_start:
{
lean_object* v___x_2458_; lean_object* v___f_2459_; lean_object* v___f_2460_; lean_object* v___f_2461_; lean_object* v___f_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___f_2471_; lean_object* v___x_90441__overap_2472_; lean_object* v___x_2473_; 
v___x_2458_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2459_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2459_, 0, v___x_2458_);
v___f_2460_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2460_, 0, v___x_2458_);
v___f_2461_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2461_, 0, v___x_2458_);
v___f_2462_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2462_, 0, v___x_2458_);
v___x_2463_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2463_, 0, lean_box(0));
lean_closure_set(v___x_2463_, 1, lean_box(0));
lean_closure_set(v___x_2463_, 2, v___x_2458_);
v___x_2464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
lean_ctor_set(v___x_2464_, 1, v___f_2459_);
v___x_2465_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2465_, 0, lean_box(0));
lean_closure_set(v___x_2465_, 1, lean_box(0));
lean_closure_set(v___x_2465_, 2, v___x_2458_);
v___x_2466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2464_);
lean_ctor_set(v___x_2466_, 1, v___x_2465_);
lean_ctor_set(v___x_2466_, 2, v___f_2460_);
lean_ctor_set(v___x_2466_, 3, v___f_2461_);
lean_ctor_set(v___x_2466_, 4, v___f_2462_);
v___x_2467_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2467_, 0, lean_box(0));
lean_closure_set(v___x_2467_, 1, lean_box(0));
lean_closure_set(v___x_2467_, 2, v___x_2458_);
v___x_2468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2466_);
lean_ctor_set(v___x_2468_, 1, v___x_2467_);
v___x_2469_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedExprRec));
v___x_2470_ = l_instInhabitedOfMonad___redArg(v___x_2468_, v___x_2469_);
v___f_2471_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2471_, 0, v___x_2470_);
v___x_90441__overap_2472_ = lean_panic_fn_borrowed(v___f_2471_, v_msg_2454_);
lean_dec_ref(v___f_2471_);
lean_inc_ref(v___y_2455_);
v___x_2473_ = lean_apply_3(v___x_90441__overap_2472_, v___y_2455_, v___y_2456_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2473_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2473_);
lean_dec_ref(v___x_2473_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24___boxed(lean_object* v_msg_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_){
_start:
{
lean_object* v_res_2478_; 
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpExprAux_spec__24(v_msg_2474_, v___y_2475_, v___y_2476_);
v_res_2478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2478_, 0, _res.v0);
}
lean_dec_ref(v___y_2475_);
return v_res_2478_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__4(lean_object* v_msg_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_){
_start:
{
lean_object* v___x_2483_; lean_object* v___f_2484_; lean_object* v___f_2485_; lean_object* v___f_2486_; lean_object* v___f_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___f_2496_; lean_object* v___x_87417__overap_2497_; lean_object* v___x_2498_; 
v___x_2483_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2484_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2484_, 0, v___x_2483_);
v___f_2485_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2485_, 0, v___x_2483_);
v___f_2486_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2486_, 0, v___x_2483_);
v___f_2487_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2487_, 0, v___x_2483_);
v___x_2488_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2488_, 0, lean_box(0));
lean_closure_set(v___x_2488_, 1, lean_box(0));
lean_closure_set(v___x_2488_, 2, v___x_2483_);
v___x_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
lean_ctor_set(v___x_2489_, 1, v___f_2484_);
v___x_2490_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2490_, 0, lean_box(0));
lean_closure_set(v___x_2490_, 1, lean_box(0));
lean_closure_set(v___x_2490_, 2, v___x_2483_);
v___x_2491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2491_, 0, v___x_2489_);
lean_ctor_set(v___x_2491_, 1, v___x_2490_);
lean_ctor_set(v___x_2491_, 2, v___f_2485_);
lean_ctor_set(v___x_2491_, 3, v___f_2486_);
lean_ctor_set(v___x_2491_, 4, v___f_2487_);
v___x_2492_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2492_, 0, lean_box(0));
lean_closure_set(v___x_2492_, 1, lean_box(0));
lean_closure_set(v___x_2492_, 2, v___x_2483_);
v___x_2493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2491_);
lean_ctor_set(v___x_2493_, 1, v___x_2492_);
v___x_2494_ = lean_box(0);
v___x_2495_ = l_instInhabitedOfMonad___redArg(v___x_2493_, v___x_2494_);
v___f_2496_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2496_, 0, v___x_2495_);
v___x_87417__overap_2497_ = lean_panic_fn_borrowed(v___f_2496_, v_msg_2479_);
lean_dec_ref(v___f_2496_);
lean_inc_ref(v___y_2480_);
v___x_2498_ = lean_apply_3(v___x_87417__overap_2497_, v___y_2480_, v___y_2481_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2498_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2498_);
lean_dec_ref(v___x_2498_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4___boxed(lean_object* v_msg_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
lean_object* v_res_2503_; 
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__4(v_msg_2499_, v___y_2500_, v___y_2501_);
v_res_2503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2503_, 0, _res.v0);
}
lean_dec_ref(v___y_2500_);
return v_res_2503_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__5(lean_object* v_msg_2504_){
_start:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; 
v___x_2505_ = l_Lean_instInhabitedConstantInfo_default;
v___x_2506_ = lean_panic_fn_borrowed(v___x_2505_, v_msg_2504_);
return v___x_2506_;
}
}
static lean_object* _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2507_; 
v___x_2507_ = l_Array_instInhabited___redArg();
return v___x_2507_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__3(lean_object* v_msg_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_){
_start:
{
lean_object* v___x_2512_; lean_object* v___f_2513_; lean_object* v___f_2514_; lean_object* v___f_2515_; lean_object* v___f_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___f_2526_; lean_object* v___x_87405__overap_2527_; lean_object* v___x_2528_; 
v___x_2512_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2513_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2513_, 0, v___x_2512_);
v___f_2514_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2514_, 0, v___x_2512_);
v___f_2515_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2515_, 0, v___x_2512_);
v___f_2516_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2516_, 0, v___x_2512_);
v___x_2517_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2517_, 0, lean_box(0));
lean_closure_set(v___x_2517_, 1, lean_box(0));
lean_closure_set(v___x_2517_, 2, v___x_2512_);
v___x_2518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2517_);
lean_ctor_set(v___x_2518_, 1, v___f_2513_);
v___x_2519_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2519_, 0, lean_box(0));
lean_closure_set(v___x_2519_, 1, lean_box(0));
lean_closure_set(v___x_2519_, 2, v___x_2512_);
v___x_2520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2518_);
lean_ctor_set(v___x_2520_, 1, v___x_2519_);
lean_ctor_set(v___x_2520_, 2, v___f_2514_);
lean_ctor_set(v___x_2520_, 3, v___f_2515_);
lean_ctor_set(v___x_2520_, 4, v___f_2516_);
v___x_2521_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2521_, 0, lean_box(0));
lean_closure_set(v___x_2521_, 1, lean_box(0));
lean_closure_set(v___x_2521_, 2, v___x_2512_);
v___x_2522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2520_);
lean_ctor_set(v___x_2522_, 1, v___x_2521_);
v___x_2523_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2523_);
v___x_2525_ = l_instInhabitedOfMonad___redArg(v___x_2522_, v___x_2524_);
v___f_2526_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2526_, 0, v___x_2525_);
v___x_87405__overap_2527_ = lean_panic_fn_borrowed(v___f_2526_, v_msg_2508_);
lean_dec_ref(v___f_2526_);
lean_inc_ref(v___y_2509_);
v___x_2528_ = lean_apply_3(v___x_87405__overap_2527_, v___y_2509_, v___y_2510_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2528_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2528_);
lean_dec_ref(v___x_2528_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3___boxed(lean_object* v_msg_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_){
_start:
{
lean_object* v_res_2533_; 
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__3(v_msg_2529_, v___y_2530_, v___y_2531_);
v_res_2533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2533_, 0, _res.v0);
}
lean_dec_ref(v___y_2530_);
return v_res_2533_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2(void){
_start:
{
lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2536_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1));
v___x_2537_ = lean_unsigned_to_nat(8u);
v___x_2538_ = lean_unsigned_to_nat(330u);
v___x_2539_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2540_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2541_ = l_mkPanicMessageWithDecl(v___x_2540_, v___x_2539_, v___x_2538_, v___x_2537_, v___x_2536_);
return v___x_2541_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4(void){
_start:
{
lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2543_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__3));
v___x_2544_ = lean_unsigned_to_nat(13u);
v___x_2545_ = lean_unsigned_to_nat(332u);
v___x_2546_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2547_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2548_ = l_mkPanicMessageWithDecl(v___x_2547_, v___x_2546_, v___x_2545_, v___x_2544_, v___x_2543_);
return v___x_2548_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8(void){
_start:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2552_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__7));
v___x_2553_ = lean_unsigned_to_nat(14u);
v___x_2554_ = lean_unsigned_to_nat(22u);
v___x_2555_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__6));
v___x_2556_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__5));
v___x_2557_ = l_mkPanicMessageWithDecl(v___x_2556_, v___x_2555_, v___x_2554_, v___x_2553_, v___x_2552_);
return v___x_2557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(uint8_t v___x_2558_, lean_object* v_init_2559_, lean_object* v_x_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
lean_object* v_d_2565_; lean_object* v___y_2566_; 
if (!lean_is_scalar(v_x_2560_))
{
lean_object* v_k_2570_; lean_object* v_l_2571_; lean_object* v_r_2572_; lean_object* v___y_2573_; uint8_t v___y_2574_; 
v_k_2570_ = lean_ctor_get(v_x_2560_, 1);
v_l_2571_ = lean_ctor_get(v_x_2560_, 3);
v_r_2572_ = lean_ctor_get(v_x_2560_, 4);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_2558_, v_init_2559_, v_l_2571_, v___y_2561_, v___y_2562_);
v___y_2573_ = _res.v0;
v___y_2574_ = _res.v1;
}
if (v___y_2574_ == 0)
{
lean_object* v_fst_2575_; 
v_fst_2575_ = lean_ctor_get(v___y_2573_, 0);
lean_inc(v_fst_2575_);
if (lean_obj_tag(v_fst_2575_) == 0)
{
lean_object* v_snd_2576_; lean_object* v_a_2577_; 
v_snd_2576_ = lean_ctor_get(v___y_2573_, 1);
lean_inc(v_snd_2576_);
lean_dec(v___y_2573_);
v_a_2577_ = lean_ctor_get(v_fst_2575_, 0);
lean_inc(v_a_2577_);
lean_dec_ref_known(v_fst_2575_, 1);
v_d_2565_ = v_a_2577_;
v___y_2566_ = v_snd_2576_;
goto v___jp_2564_;
}
else
{
lean_object* v_snd_2578_; lean_object* v_a_2579_; lean_object* v___y_2581_; lean_object* v___y_2586_; lean_object* v_env_2607_; lean_object* v___x_2608_; 
v_snd_2578_ = lean_ctor_get(v___y_2573_, 1);
lean_inc(v_snd_2578_);
lean_dec(v___y_2573_);
v_a_2579_ = lean_ctor_get(v_fst_2575_, 0);
lean_inc(v_a_2579_);
lean_dec_ref_known(v_fst_2575_, 1);
v_env_2607_ = lean_ctor_get(v___y_2561_, 0);
v___x_2608_ = l_Lean_Environment_find_x3f(v_env_2607_, v_k_2570_, v___x_2558_);
if (!lean_is_scalar(v___x_2608_))
{
lean_object* v_val_2611_; 
v_val_2611_ = lean_ctor_get(v___x_2608_, 0);
lean_inc(v_val_2611_);
lean_dec_ref_known(v___x_2608_, 1);
v___y_2586_ = v_val_2611_;
goto v___jp_2585_;
}
else
{
lean_object* v___x_2609_; lean_object* v___x_2610_; 
v___x_2609_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2610_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2609_);
v___y_2586_ = v___x_2610_;
goto v___jp_2585_;
}
v___jp_2580_:
{
lean_object* v___x_2582_; 
v___x_2582_ = lean_array_push(v_a_2579_, v___y_2581_);
v_init_2559_ = v___x_2582_;
v_x_2560_ = v_r_2572_;
v___y_2562_ = v_snd_2578_;
goto _start;
}
v___jp_2585_:
{
if (lean_ptr_tag(v___y_2586_) == 7)
{
lean_object* v_val_2587_; uint8_t v_isUnsafe_2588_; 
v_val_2587_ = lean_ctor_get(v___y_2586_, 0);
lean_inc_ref(v_val_2587_);
lean_dec_ref_known(v___y_2586_, 1);
v_isUnsafe_2588_ = lean_ctor_get_uint8(v_val_2587_, sizeof(void*)*7 + 1);
if (v_isUnsafe_2588_ == 0)
{
v___y_2581_ = v_val_2587_;
goto v___jp_2580_;
}
else
{
if (v___x_2558_ == 0)
{
uint8_t v_exportUnsafe_2589_; 
v_exportUnsafe_2589_ = lean_ctor_get_uint8(v_snd_2578_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2589_ == 0)
{
lean_object* v___x_2590_; lean_object* v___y_2591_; uint8_t v___y_2592_; 
lean_dec_ref(v_val_2587_);
lean_dec(v_a_2579_);
v___x_2590_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__3(v___x_2590_, v___y_2561_, v_snd_2578_);
v___y_2591_ = _res.v0;
v___y_2592_ = _res.v1;
}
if (v___y_2592_ == 0)
{
lean_object* v_fst_2593_; 
v_fst_2593_ = lean_ctor_get(v___y_2591_, 0);
lean_inc(v_fst_2593_);
if (lean_obj_tag(v_fst_2593_) == 0)
{
lean_object* v_snd_2594_; lean_object* v_a_2595_; 
v_snd_2594_ = lean_ctor_get(v___y_2591_, 1);
lean_inc(v_snd_2594_);
lean_dec(v___y_2591_);
v_a_2595_ = lean_ctor_get(v_fst_2593_, 0);
lean_inc(v_a_2595_);
lean_dec_ref_known(v_fst_2593_, 1);
v_d_2565_ = v_a_2595_;
v___y_2566_ = v_snd_2594_;
goto v___jp_2564_;
}
else
{
lean_object* v_snd_2596_; lean_object* v_a_2597_; 
v_snd_2596_ = lean_ctor_get(v___y_2591_, 1);
lean_inc(v_snd_2596_);
lean_dec(v___y_2591_);
v_a_2597_ = lean_ctor_get(v_fst_2593_, 0);
lean_inc(v_a_2597_);
lean_dec_ref_known(v_fst_2593_, 1);
v_init_2559_ = v_a_2597_;
v_x_2560_ = v_r_2572_;
v___y_2562_ = v_snd_2596_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_2591_, v___y_2592_};
return _res;
}
}
else
{
v___y_2581_ = v_val_2587_;
goto v___jp_2580_;
}
}
else
{
v___y_2581_ = v_val_2587_;
goto v___jp_2580_;
}
}
}
else
{
lean_object* v___x_2600_; lean_object* v___y_2601_; uint8_t v___y_2602_; 
lean_dec_ref(v___y_2586_);
v___x_2600_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2600_, v___y_2561_, v_snd_2578_);
v___y_2601_ = _res.v0;
v___y_2602_ = _res.v1;
}
if (v___y_2602_ == 0)
{
lean_object* v_snd_2603_; 
v_snd_2603_ = lean_ctor_get(v___y_2601_, 1);
lean_inc(v_snd_2603_);
lean_dec(v___y_2601_);
v_init_2559_ = v_a_2579_;
v_x_2560_ = v_r_2572_;
v___y_2562_ = v_snd_2603_;
goto _start;
}
else
{
uint8_t v_tag_2606_; 
lean_dec(v_a_2579_);
v_tag_2606_ = 1;
struct lean_results_1 _res = {v___y_2601_, v_tag_2606_};
return _res;
}
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_2573_, v___y_2574_};
return _res;
}
}
else
{
lean_object* v___x_2612_; lean_object* v___x_2613_; uint8_t v_tag_2614_; 
v___x_2612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2612_, 0, v_init_2559_);
v___x_2613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2613_, 0, v___x_2612_);
lean_ctor_set(v___x_2613_, 1, v___y_2562_);
v_tag_2614_ = 0;
struct lean_results_1 _res = {v___x_2613_, v_tag_2614_};
return _res;
}
v___jp_2564_:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; uint8_t v_tag_2569_; 
v___x_2567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2567_, 0, v_d_2565_);
v___x_2568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2568_, 0, v___x_2567_);
lean_ctor_set(v___x_2568_, 1, v___y_2566_);
v_tag_2569_ = 0;
struct lean_results_1 _res = {v___x_2568_, v_tag_2569_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___boxed(lean_object* v___x_2615_, lean_object* v_init_2616_, lean_object* v_x_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
uint8_t v___x_92049__boxed_2621_; lean_object* v_res_2622_; 
v___x_92049__boxed_2621_ = lean_unbox(v___x_2615_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_92049__boxed_2621_, v_init_2616_, v_x_2617_, v___y_2618_, v___y_2619_);
v_res_2622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2622_, 0, _res.v0);
}
lean_dec_ref(v___y_2618_);
lean_dec(v_x_2617_);
return v_res_2622_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__7(lean_object* v_msg_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v___x_2627_; lean_object* v___f_2628_; lean_object* v___f_2629_; lean_object* v___f_2630_; lean_object* v___f_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___f_2641_; lean_object* v___x_87690__overap_2642_; lean_object* v___x_2643_; 
v___x_2627_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2628_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2628_, 0, v___x_2627_);
v___f_2629_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2629_, 0, v___x_2627_);
v___f_2630_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2630_, 0, v___x_2627_);
v___f_2631_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2631_, 0, v___x_2627_);
v___x_2632_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2632_, 0, lean_box(0));
lean_closure_set(v___x_2632_, 1, lean_box(0));
lean_closure_set(v___x_2632_, 2, v___x_2627_);
v___x_2633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2633_, 0, v___x_2632_);
lean_ctor_set(v___x_2633_, 1, v___f_2628_);
v___x_2634_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2634_, 0, lean_box(0));
lean_closure_set(v___x_2634_, 1, lean_box(0));
lean_closure_set(v___x_2634_, 2, v___x_2627_);
v___x_2635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2633_);
lean_ctor_set(v___x_2635_, 1, v___x_2634_);
lean_ctor_set(v___x_2635_, 2, v___f_2629_);
lean_ctor_set(v___x_2635_, 3, v___f_2630_);
lean_ctor_set(v___x_2635_, 4, v___f_2631_);
v___x_2636_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2636_, 0, lean_box(0));
lean_closure_set(v___x_2636_, 1, lean_box(0));
lean_closure_set(v___x_2636_, 2, v___x_2627_);
v___x_2637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2635_);
lean_ctor_set(v___x_2637_, 1, v___x_2636_);
v___x_2638_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2638_);
v___x_2640_ = l_instInhabitedOfMonad___redArg(v___x_2637_, v___x_2639_);
v___f_2641_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2641_, 0, v___x_2640_);
v___x_87690__overap_2642_ = lean_panic_fn_borrowed(v___f_2641_, v_msg_2623_);
lean_dec_ref(v___f_2641_);
lean_inc_ref(v___y_2624_);
v___x_2643_ = lean_apply_3(v___x_87690__overap_2642_, v___y_2624_, v___y_2625_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2643_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2643_);
lean_dec_ref(v___x_2643_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7___boxed(lean_object* v_msg_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_){
_start:
{
lean_object* v_res_2648_; 
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__7(v_msg_2644_, v___y_2645_, v___y_2646_);
v_res_2648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2648_, 0, _res.v0);
}
lean_dec_ref(v___y_2645_);
return v_res_2648_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; 
v___x_2650_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0));
v___x_2651_ = lean_unsigned_to_nat(10u);
v___x_2652_ = lean_unsigned_to_nat(310u);
v___x_2653_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2654_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2655_ = l_mkPanicMessageWithDecl(v___x_2654_, v___x_2653_, v___x_2652_, v___x_2651_, v___x_2650_);
return v___x_2655_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; 
v___x_2657_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2));
v___x_2658_ = lean_unsigned_to_nat(15u);
v___x_2659_ = lean_unsigned_to_nat(312u);
v___x_2660_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2661_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2662_ = l_mkPanicMessageWithDecl(v___x_2661_, v___x_2660_, v___x_2659_, v___x_2658_, v___x_2657_);
return v___x_2662_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(uint8_t v___y_2663_, uint8_t v___x_2664_, lean_object* v_as_x27_2665_, lean_object* v_b_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_){
_start:
{
if (!lean_is_scalar(v_as_x27_2665_))
{
lean_object* v_head_2672_; lean_object* v_tail_2673_; lean_object* v___y_2675_; lean_object* v___y_2680_; lean_object* v___y_2703_; lean_object* v_env_2713_; lean_object* v___x_2714_; 
v_head_2672_ = lean_ctor_get(v_as_x27_2665_, 0);
v_tail_2673_ = lean_ctor_get(v_as_x27_2665_, 1);
v_env_2713_ = lean_ctor_get(v___y_2667_, 0);
v___x_2714_ = l_Lean_Environment_find_x3f(v_env_2713_, v_head_2672_, v___x_2664_);
if (!lean_is_scalar(v___x_2714_))
{
lean_object* v_val_2717_; 
v_val_2717_ = lean_ctor_get(v___x_2714_, 0);
lean_inc(v_val_2717_);
lean_dec_ref_known(v___x_2714_, 1);
v___y_2703_ = v_val_2717_;
goto v___jp_2702_;
}
else
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2716_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2715_);
v___y_2703_ = v___x_2716_;
goto v___jp_2702_;
}
v___jp_2674_:
{
lean_object* v___x_2676_; 
v___x_2676_ = lean_array_push(v_b_2666_, v___y_2675_);
v_as_x27_2665_ = v_tail_2673_;
v_b_2666_ = v___x_2676_;
goto _start;
}
v___jp_2679_:
{
uint8_t v_exportUnsafe_2681_; 
v_exportUnsafe_2681_ = lean_ctor_get_uint8(v___y_2668_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2681_ == 0)
{
lean_object* v___x_2682_; lean_object* v___y_2683_; uint8_t v___y_2684_; 
lean_dec_ref(v___y_2680_);
lean_dec_ref(v_b_2666_);
v___x_2682_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__7(v___x_2682_, v___y_2667_, v___y_2668_);
v___y_2683_ = _res.v0;
v___y_2684_ = _res.v1;
}
if (v___y_2684_ == 0)
{
lean_object* v_fst_2685_; 
v_fst_2685_ = lean_ctor_get(v___y_2683_, 0);
lean_inc(v_fst_2685_);
if (lean_obj_tag(v_fst_2685_) == 0)
{
lean_object* v_snd_2686_; lean_object* v___x_2688_; uint8_t v_isShared_2689_; uint8_t v_isSharedCheck_2695_; 
v_snd_2686_ = lean_ctor_get(v___y_2683_, 1);
v_isSharedCheck_2695_ = !lean_is_exclusive(v___y_2683_);
if (v_isSharedCheck_2695_ == 0)
{
lean_object* v_unused_2696_; 
v_unused_2696_ = lean_ctor_get(v___y_2683_, 0);
lean_dec(v_unused_2696_);
v___x_2688_ = v___y_2683_;
v_isShared_2689_ = v_isSharedCheck_2695_;
goto v_resetjp_2687_;
}
else
{
lean_inc(v_snd_2686_);
lean_dec(v___y_2683_);
v___x_2688_ = lean_box(0);
v_isShared_2689_ = v_isSharedCheck_2695_;
goto v_resetjp_2687_;
}
v_resetjp_2687_:
{
lean_object* v_a_2690_; lean_object* v___x_2692_; 
v_a_2690_ = lean_ctor_get(v_fst_2685_, 0);
lean_inc(v_a_2690_);
lean_dec_ref_known(v_fst_2685_, 1);
if (v_isShared_2689_ == 0)
{
lean_ctor_set(v___x_2688_, 0, v_a_2690_);
v___x_2692_ = v___x_2688_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v_a_2690_);
lean_ctor_set(v_reuseFailAlloc_2694_, 1, v_snd_2686_);
v___x_2692_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
uint8_t v_tag_2693_; 
v_tag_2693_ = 0;
struct lean_results_1 _res = {v___x_2692_, v_tag_2693_};
return _res;
}
}
}
else
{
lean_object* v_snd_2697_; lean_object* v_a_2698_; 
v_snd_2697_ = lean_ctor_get(v___y_2683_, 1);
lean_inc(v_snd_2697_);
lean_dec(v___y_2683_);
v_a_2698_ = lean_ctor_get(v_fst_2685_, 0);
lean_inc(v_a_2698_);
lean_dec_ref_known(v_fst_2685_, 1);
v_as_x27_2665_ = v_tail_2673_;
v_b_2666_ = v_a_2698_;
v___y_2668_ = v_snd_2697_;
goto _start;
}
}
else
{
uint8_t v_tag_2701_; 
v_tag_2701_ = 1;
struct lean_results_1 _res = {v___y_2683_, v_tag_2701_};
return _res;
}
}
else
{
v___y_2675_ = v___y_2680_;
goto v___jp_2674_;
}
}
v___jp_2702_:
{
if (lean_ptr_tag(v___y_2703_) == 6)
{
lean_object* v_val_2704_; uint8_t v_isUnsafe_2705_; 
v_val_2704_ = lean_ctor_get(v___y_2703_, 0);
lean_inc_ref(v_val_2704_);
lean_dec_ref_known(v___y_2703_, 1);
v_isUnsafe_2705_ = lean_ctor_get_uint8(v_val_2704_, sizeof(void*)*5);
if (v_isUnsafe_2705_ == 0)
{
if (v___y_2663_ == 0)
{
v___y_2680_ = v_val_2704_;
goto v___jp_2679_;
}
else
{
v___y_2675_ = v_val_2704_;
goto v___jp_2674_;
}
}
else
{
v___y_2680_ = v_val_2704_;
goto v___jp_2679_;
}
}
else
{
lean_object* v___x_2706_; lean_object* v___y_2707_; uint8_t v___y_2708_; 
lean_dec_ref(v___y_2703_);
v___x_2706_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2706_, v___y_2667_, v___y_2668_);
v___y_2707_ = _res.v0;
v___y_2708_ = _res.v1;
}
if (v___y_2708_ == 0)
{
lean_object* v_snd_2709_; 
v_snd_2709_ = lean_ctor_get(v___y_2707_, 1);
lean_inc(v_snd_2709_);
lean_dec(v___y_2707_);
v_as_x27_2665_ = v_tail_2673_;
v___y_2668_ = v_snd_2709_;
goto _start;
}
else
{
uint8_t v_tag_2712_; 
lean_dec_ref(v_b_2666_);
v_tag_2712_ = 1;
struct lean_results_1 _res = {v___y_2707_, v_tag_2712_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2670_; uint8_t v_tag_2671_; 
v___x_2670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2670_, 0, v_b_2666_);
lean_ctor_set(v___x_2670_, 1, v___y_2668_);
v_tag_2671_ = 0;
struct lean_results_1 _res = {v___x_2670_, v_tag_2671_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___boxed(lean_object* v___y_2718_, lean_object* v___x_2719_, lean_object* v_as_x27_2720_, lean_object* v_b_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
uint8_t v___y_92283__boxed_2725_; uint8_t v___x_92284__boxed_2726_; lean_object* v_res_2727_; 
v___y_92283__boxed_2725_ = lean_unbox(v___y_2718_);
v___x_92284__boxed_2726_ = lean_unbox(v___x_2719_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_92283__boxed_2725_, v___x_92284__boxed_2726_, v_as_x27_2720_, v_b_2721_, v___y_2722_, v___y_2723_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec_ref(v___y_2722_);
lean_dec(v_as_x27_2720_);
return v_res_2727_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00LeanExport_dumpConstant_spec__10(lean_object* v_msg_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
lean_object* v___x_2732_; lean_object* v___f_2733_; lean_object* v___f_2734_; lean_object* v___f_2735_; lean_object* v___f_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___f_2749_; lean_object* v___x_87976__overap_2750_; lean_object* v___x_2751_; 
v___x_2732_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2733_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2733_, 0, v___x_2732_);
v___f_2734_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2734_, 0, v___x_2732_);
v___f_2735_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2735_, 0, v___x_2732_);
v___f_2736_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2736_, 0, v___x_2732_);
v___x_2737_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2737_, 0, lean_box(0));
lean_closure_set(v___x_2737_, 1, lean_box(0));
lean_closure_set(v___x_2737_, 2, v___x_2732_);
v___x_2738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2738_, 0, v___x_2737_);
lean_ctor_set(v___x_2738_, 1, v___f_2733_);
v___x_2739_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2739_, 0, lean_box(0));
lean_closure_set(v___x_2739_, 1, lean_box(0));
lean_closure_set(v___x_2739_, 2, v___x_2732_);
v___x_2740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2738_);
lean_ctor_set(v___x_2740_, 1, v___x_2739_);
lean_ctor_set(v___x_2740_, 2, v___f_2734_);
lean_ctor_set(v___x_2740_, 3, v___f_2735_);
lean_ctor_set(v___x_2740_, 4, v___f_2736_);
v___x_2741_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2741_, 0, lean_box(0));
lean_closure_set(v___x_2741_, 1, lean_box(0));
lean_closure_set(v___x_2741_, 2, v___x_2732_);
v___x_2742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2740_);
lean_ctor_set(v___x_2742_, 1, v___x_2741_);
v___x_2743_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2744_ = lean_box(1);
v___x_2745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2743_);
lean_ctor_set(v___x_2745_, 1, v___x_2744_);
v___x_2746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2746_, 0, v___x_2743_);
lean_ctor_set(v___x_2746_, 1, v___x_2745_);
v___x_2747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
v___x_2748_ = l_instInhabitedOfMonad___redArg(v___x_2742_, v___x_2747_);
v___f_2749_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2749_, 0, v___x_2748_);
v___x_87976__overap_2750_ = lean_panic_fn_borrowed(v___f_2749_, v_msg_2728_);
lean_dec_ref(v___f_2749_);
lean_inc_ref(v___y_2729_);
v___x_2751_ = lean_apply_3(v___x_87976__overap_2750_, v___y_2729_, v___y_2730_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2751_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2751_);
lean_dec_ref(v___x_2751_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10___boxed(lean_object* v_msg_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_){
_start:
{
lean_object* v_res_2756_; 
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__10(v_msg_2752_, v___y_2753_, v___y_2754_);
v_res_2756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2756_, 0, _res.v0);
}
lean_dec_ref(v___y_2753_);
return v_res_2756_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(lean_object* v_t_2757_, lean_object* v_k_2758_){
_start:
{
if (!lean_is_scalar(v_t_2757_))
{
lean_object* v_k_2759_; lean_object* v_v_2760_; lean_object* v_l_2761_; lean_object* v_r_2762_; uint8_t v___x_2763_; 
v_k_2759_ = lean_ctor_get(v_t_2757_, 1);
v_v_2760_ = lean_ctor_get(v_t_2757_, 2);
v_l_2761_ = lean_ctor_get(v_t_2757_, 3);
v_r_2762_ = lean_ctor_get(v_t_2757_, 4);
v___x_2763_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2758_, v_k_2759_);
switch(v___x_2763_)
{
case 0:
{
v_t_2757_ = v_l_2761_;
goto _start;
}
case 1:
{
lean_object* v___x_2765_; 
lean_inc(v_v_2760_);
v___x_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2765_, 0, v_v_2760_);
return v___x_2765_;
}
case 2:
{
v_t_2757_ = v_r_2762_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2767_; 
v___x_2767_ = lean_box(0);
return v___x_2767_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg___boxed(lean_object* v_t_2768_, lean_object* v_k_2769_){
_start:
{
lean_object* v_res_2770_; 
v_res_2770_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_2768_, v_k_2769_);
lean_dec(v_k_2769_);
lean_dec(v_t_2768_);
return v_res_2770_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(lean_object* v_as_2785_, size_t v_sz_2786_, size_t v_i_2787_, lean_object* v_b_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_){
_start:
{
uint8_t v___x_2792_; 
v___x_2792_ = lean_usize_dec_lt(v_i_2787_, v_sz_2786_);
if (v___x_2792_ == 0)
{
lean_object* v___x_2793_; uint8_t v_tag_2794_; 
v___x_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2793_, 0, v_b_2788_);
lean_ctor_set(v___x_2793_, 1, v___y_2790_);
v_tag_2794_ = 0;
struct lean_results_1 _res = {v___x_2793_, v_tag_2794_};
return _res;
}
else
{
lean_object* v___x_2795_; lean_object* v_a_2796_; lean_object* v___y_2797_; uint8_t v___y_2798_; 
v___x_2795_ = lean_box(0);
v_a_2796_ = lean_array_uget_borrowed(v_as_2785_, v_i_2787_);
lean_inc(v_a_2796_);
{
struct lean_results_1 _res = l_LeanExport_dumpConstant(v_a_2796_, v___y_2789_, v___y_2790_);
v___y_2797_ = _res.v0;
v___y_2798_ = _res.v1;
}
if (v___y_2798_ == 0)
{
lean_object* v_snd_2799_; size_t v___x_2800_; size_t v___x_2801_; 
v_snd_2799_ = lean_ctor_get(v___y_2797_, 1);
lean_inc(v_snd_2799_);
lean_dec(v___y_2797_);
v___x_2800_ = ((size_t)1ULL);
v___x_2801_ = lean_usize_add(v_i_2787_, v___x_2800_);
v_i_2787_ = v___x_2801_;
v_b_2788_ = v___x_2795_;
v___y_2790_ = v_snd_2799_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2797_, v___y_2798_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(lean_object* v_e_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; size_t v_sz_2810_; size_t v___x_2811_; lean_object* v___y_2812_; uint8_t v___y_2813_; 
v___x_2808_ = l_Lean_Expr_getUsedConstants(v_e_2804_);
v___x_2809_ = lean_box(0);
v_sz_2810_ = lean_array_size(v___x_2808_);
v___x_2811_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v___x_2808_, v_sz_2810_, v___x_2811_, v___x_2809_, v_a_2805_, v_a_2806_);
v___y_2812_ = _res.v0;
v___y_2813_ = _res.v1;
}
lean_dec_ref(v___x_2808_);
if (v___y_2813_ == 0)
{
lean_object* v_snd_2814_; lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2822_; 
v_snd_2814_ = lean_ctor_get(v___y_2812_, 1);
v_isSharedCheck_2822_ = !lean_is_exclusive(v___y_2812_);
if (v_isSharedCheck_2822_ == 0)
{
lean_object* v_unused_2823_; 
v_unused_2823_ = lean_ctor_get(v___y_2812_, 0);
lean_dec(v_unused_2823_);
v___x_2816_ = v___y_2812_;
v_isShared_2817_ = v_isSharedCheck_2822_;
goto v_resetjp_2815_;
}
else
{
lean_inc(v_snd_2814_);
lean_dec(v___y_2812_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2822_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___x_2819_; 
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 0, v___x_2809_);
v___x_2819_ = v___x_2816_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2809_);
lean_ctor_set(v_reuseFailAlloc_2821_, 1, v_snd_2814_);
v___x_2819_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
uint8_t v_tag_2820_; 
v_tag_2820_ = 0;
struct lean_results_1 _res = {v___x_2819_, v_tag_2820_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2812_, v___y_2813_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(lean_object* v_as_2824_, size_t v_sz_2825_, size_t v_i_2826_, lean_object* v_b_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_){
_start:
{
uint8_t v___x_2831_; 
v___x_2831_ = lean_usize_dec_lt(v_i_2826_, v_sz_2825_);
if (v___x_2831_ == 0)
{
lean_object* v___x_2832_; uint8_t v_tag_2833_; 
v___x_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2832_, 0, v_b_2827_);
lean_ctor_set(v___x_2832_, 1, v___y_2829_);
v_tag_2833_ = 0;
struct lean_results_1 _res = {v___x_2832_, v_tag_2833_};
return _res;
}
else
{
lean_object* v_visitedNames_2834_; lean_object* v_visitedLevels_2835_; lean_object* v_visitedExprs_2836_; lean_object* v_visitedConstants_2837_; lean_object* v_noMDataExprs_2838_; uint8_t v_exportMData_2839_; uint8_t v_exportUnsafe_2840_; uint8_t v_ignoreMissing_2841_; lean_object* v_recursorMap_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2862_; 
v_visitedNames_2834_ = lean_ctor_get(v___y_2829_, 0);
v_visitedLevels_2835_ = lean_ctor_get(v___y_2829_, 1);
v_visitedExprs_2836_ = lean_ctor_get(v___y_2829_, 2);
v_visitedConstants_2837_ = lean_ctor_get(v___y_2829_, 3);
v_noMDataExprs_2838_ = lean_ctor_get(v___y_2829_, 4);
v_exportMData_2839_ = lean_ctor_get_uint8(v___y_2829_, sizeof(void*)*6);
v_exportUnsafe_2840_ = lean_ctor_get_uint8(v___y_2829_, sizeof(void*)*6 + 1);
v_ignoreMissing_2841_ = lean_ctor_get_uint8(v___y_2829_, sizeof(void*)*6 + 2);
v_recursorMap_2842_ = lean_ctor_get(v___y_2829_, 5);
v_isSharedCheck_2862_ = !lean_is_exclusive(v___y_2829_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2844_ = v___y_2829_;
v_isShared_2845_ = v_isSharedCheck_2862_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_recursorMap_2842_);
lean_inc(v_noMDataExprs_2838_);
lean_inc(v_visitedConstants_2837_);
lean_inc(v_visitedExprs_2836_);
lean_inc(v_visitedLevels_2835_);
lean_inc(v_visitedNames_2834_);
lean_dec(v___y_2829_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2862_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v_a_2846_; lean_object* v_toConstantVal_2847_; lean_object* v_name_2848_; lean_object* v_type_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2853_; 
v_a_2846_ = lean_array_uget_borrowed(v_as_2824_, v_i_2826_);
v_toConstantVal_2847_ = lean_ctor_get(v_a_2846_, 0);
v_name_2848_ = lean_ctor_get(v_toConstantVal_2847_, 0);
v_type_2849_ = lean_ctor_get(v_toConstantVal_2847_, 2);
v___x_2850_ = lean_box(0);
lean_inc(v_name_2848_);
v___x_2851_ = l_Lean_NameHashSet_insert(v_visitedConstants_2837_, v_name_2848_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 3, v___x_2851_);
v___x_2853_ = v___x_2844_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_visitedNames_2834_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_visitedLevels_2835_);
lean_ctor_set(v_reuseFailAlloc_2861_, 2, v_visitedExprs_2836_);
lean_ctor_set(v_reuseFailAlloc_2861_, 3, v___x_2851_);
lean_ctor_set(v_reuseFailAlloc_2861_, 4, v_noMDataExprs_2838_);
lean_ctor_set(v_reuseFailAlloc_2861_, 5, v_recursorMap_2842_);
lean_ctor_set_uint8(v_reuseFailAlloc_2861_, sizeof(void*)*6, v_exportMData_2839_);
lean_ctor_set_uint8(v_reuseFailAlloc_2861_, sizeof(void*)*6 + 1, v_exportUnsafe_2840_);
lean_ctor_set_uint8(v_reuseFailAlloc_2861_, sizeof(void*)*6 + 2, v_ignoreMissing_2841_);
v___x_2853_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
lean_object* v___y_2854_; uint8_t v___y_2855_; 
lean_inc_ref(v_type_2849_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_2849_, v___y_2828_, v___x_2853_);
v___y_2854_ = _res.v0;
v___y_2855_ = _res.v1;
}
if (v___y_2855_ == 0)
{
lean_object* v_snd_2856_; size_t v___x_2857_; size_t v___x_2858_; 
v_snd_2856_ = lean_ctor_get(v___y_2854_, 1);
lean_inc(v_snd_2856_);
lean_dec(v___y_2854_);
v___x_2857_ = ((size_t)1ULL);
v___x_2858_ = lean_usize_add(v_i_2826_, v___x_2857_);
v_i_2826_ = v___x_2858_;
v_b_2827_ = v___x_2850_;
v___y_2829_ = v_snd_2856_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2854_, v___y_2855_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(lean_object* v_as_x27_2863_, lean_object* v_b_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_){
_start:
{
if (!lean_is_scalar(v_as_x27_2863_))
{
lean_object* v_head_2870_; lean_object* v_tail_2871_; lean_object* v_rhs_2872_; lean_object* v___x_2873_; lean_object* v___y_2874_; uint8_t v___y_2875_; 
v_head_2870_ = lean_ctor_get(v_as_x27_2863_, 0);
v_tail_2871_ = lean_ctor_get(v_as_x27_2863_, 1);
v_rhs_2872_ = lean_ctor_get(v_head_2870_, 2);
v___x_2873_ = lean_box(0);
lean_inc_ref(v_rhs_2872_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_rhs_2872_, v___y_2865_, v___y_2866_);
v___y_2874_ = _res.v0;
v___y_2875_ = _res.v1;
}
if (v___y_2875_ == 0)
{
lean_object* v_snd_2876_; 
v_snd_2876_ = lean_ctor_get(v___y_2874_, 1);
lean_inc(v_snd_2876_);
lean_dec(v___y_2874_);
v_as_x27_2863_ = v_tail_2871_;
v_b_2864_ = v___x_2873_;
v___y_2866_ = v_snd_2876_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2874_, v___y_2875_};
return _res;
}
}
else
{
lean_object* v___x_2868_; uint8_t v_tag_2869_; 
v___x_2868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2868_, 0, v_b_2864_);
lean_ctor_set(v___x_2868_, 1, v___y_2866_);
v_tag_2869_ = 0;
struct lean_results_1 _res = {v___x_2868_, v_tag_2869_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(lean_object* v_as_2879_, size_t v_sz_2880_, size_t v_i_2881_, lean_object* v_b_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
uint8_t v___x_2886_; 
v___x_2886_ = lean_usize_dec_lt(v_i_2881_, v_sz_2880_);
if (v___x_2886_ == 0)
{
lean_object* v___x_2887_; uint8_t v_tag_2888_; 
v___x_2887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2887_, 0, v_b_2882_);
lean_ctor_set(v___x_2887_, 1, v___y_2884_);
v_tag_2888_ = 0;
struct lean_results_1 _res = {v___x_2887_, v_tag_2888_};
return _res;
}
else
{
lean_object* v_a_2889_; lean_object* v_rules_2890_; lean_object* v___x_2891_; lean_object* v___y_2892_; uint8_t v___y_2893_; 
v_a_2889_ = lean_array_uget_borrowed(v_as_2879_, v_i_2881_);
v_rules_2890_ = lean_ctor_get(v_a_2889_, 6);
v___x_2891_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_rules_2890_, v___x_2891_, v___y_2883_, v___y_2884_);
v___y_2892_ = _res.v0;
v___y_2893_ = _res.v1;
}
if (v___y_2893_ == 0)
{
lean_object* v_snd_2894_; size_t v___x_2895_; size_t v___x_2896_; 
v_snd_2894_ = lean_ctor_get(v___y_2892_, 1);
lean_inc(v_snd_2894_);
lean_dec(v___y_2892_);
v___x_2895_ = ((size_t)1ULL);
v___x_2896_ = lean_usize_add(v_i_2881_, v___x_2895_);
v_i_2881_ = v___x_2896_;
v_b_2882_ = v___x_2891_;
v___y_2884_ = v_snd_2894_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2892_, v___y_2893_};
return _res;
}
}
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__0(void){
_start:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; 
v___x_2899_ = lean_box(0);
v___x_2900_ = lean_unsigned_to_nat(16u);
v___x_2901_ = lean_mk_array(v___x_2900_, v___x_2899_);
return v___x_2901_;
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__1(void){
_start:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2902_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__0, &l_LeanExport_dumpExpr___closed__0_once, _init_l_LeanExport_dumpExpr___closed__0);
v___x_2903_ = lean_unsigned_to_nat(0u);
v___x_2904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2903_);
lean_ctor_set(v___x_2904_, 1, v___x_2902_);
return v___x_2904_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(lean_object* v_a_2908_, lean_object* v_a_2909_){
_start:
{
lean_object* v_visitedConstants_2915_; lean_object* v_nat_2916_; uint8_t v___x_2917_; 
v_visitedConstants_2915_ = lean_ctor_get(v_a_2909_, 3);
v_nat_2916_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1));
v___x_2917_ = l_Lean_NameHashSet_contains(v_visitedConstants_2915_, v_nat_2916_);
if (v___x_2917_ == 0)
{
lean_object* v_env_2918_; lean_object* v___x_2919_; 
v_env_2918_ = lean_ctor_get(v_a_2908_, 0);
v___x_2919_ = l_Lean_Environment_find_x3f(v_env_2918_, v_nat_2916_, v___x_2917_);
if (!lean_is_scalar(v___x_2919_))
{
lean_dec_ref_known(v___x_2919_, 1);
return l_LeanExport_dumpConstant(v_nat_2916_, v_a_2908_, v_a_2909_);
}
else
{
goto v___jp_2911_;
}
}
else
{
goto v___jp_2911_;
}
v___jp_2911_:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; uint8_t v_tag_2914_; 
v___x_2912_ = lean_box(0);
v___x_2913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2913_, 0, v___x_2912_);
lean_ctor_set(v___x_2913_, 1, v_a_2909_);
v_tag_2914_ = 0;
struct lean_results_1 _res = {v___x_2913_, v_tag_2914_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(lean_object* v_a_2942_, lean_object* v_a_2943_){
_start:
{
lean_object* v___x_2945_; lean_object* v___y_2946_; uint8_t v___y_2947_; 
v___x_2945_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__8));
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_2945_, v_a_2942_, v_a_2943_);
v___y_2946_ = _res.v0;
v___y_2947_ = _res.v1;
}
if (v___y_2947_ == 0)
{
lean_object* v_snd_2948_; 
v_snd_2948_ = lean_ctor_get(v___y_2946_, 1);
lean_inc(v_snd_2948_);
lean_dec(v___y_2946_);
return l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_2942_, v_snd_2948_);
}
else
{
struct lean_results_1 _res = {v___y_2946_, v___y_2947_};
return _res;
}
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__1(void){
_start:
{
lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; 
v___x_2952_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_2953_ = lean_unsigned_to_nat(19u);
v___x_2954_ = lean_unsigned_to_nat(211u);
v___x_2955_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_2956_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2957_ = l_mkPanicMessageWithDecl(v___x_2956_, v___x_2955_, v___x_2954_, v___x_2953_, v___x_2952_);
return v___x_2957_;
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__3(void){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2959_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__2));
v___x_2960_ = lean_unsigned_to_nat(29u);
v___x_2961_ = lean_unsigned_to_nat(210u);
v___x_2962_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_2963_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2964_ = l_mkPanicMessageWithDecl(v___x_2963_, v___x_2962_, v___x_2961_, v___x_2960_, v___x_2959_);
return v___x_2964_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpExprAux(lean_object* v_e_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_){
_start:
{
lean_object* v___y_2970_; lean_object* v_visitedNames_2971_; lean_object* v_visitedLevels_2972_; lean_object* v_visitedExprs_2973_; lean_object* v_visitedConstants_2974_; lean_object* v_noMDataExprs_2975_; uint8_t v_exportMData_2976_; uint8_t v_exportUnsafe_2977_; uint8_t v_ignoreMissing_2978_; lean_object* v_recursorMap_2979_; lean_object* v_fst_2985_; lean_object* v_visitedNames_2986_; lean_object* v_visitedLevels_2987_; lean_object* v_visitedExprs_2988_; lean_object* v_visitedConstants_2989_; lean_object* v_noMDataExprs_2990_; uint8_t v_exportMData_2991_; uint8_t v_exportUnsafe_2992_; uint8_t v_ignoreMissing_2993_; lean_object* v_recursorMap_2994_; lean_object* v_fst_3008_; lean_object* v_snd_3009_; lean_object* v___y_3020_; 
if (lean_ptr_tag(v_e_2965_) == 10)
{
lean_object* v_data_3026_; lean_object* v_expr_3027_; lean_object* v_visitedExprs_3028_; lean_object* v___x_3029_; 
v_data_3026_ = lean_ctor_get(v_e_2965_, 0);
v_expr_3027_ = lean_ctor_get(v_e_2965_, 1);
v_visitedExprs_3028_ = lean_ctor_get(v_a_2967_, 2);
v___x_3029_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3028_, v_e_2965_);
if (lean_obj_tag(v___x_3029_) == 1)
{
lean_object* v_val_3030_; lean_object* v___x_3031_; uint8_t v_tag_3032_; 
lean_dec_ref_known(v_e_2965_, 2);
v_val_3030_ = lean_ctor_get(v___x_3029_, 0);
lean_inc(v_val_3030_);
lean_dec_ref_known(v___x_3029_, 1);
v___x_3031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3031_, 0, v_val_3030_);
lean_ctor_set(v___x_3031_, 1, v_a_2967_);
v_tag_3032_ = 0;
struct lean_results_1 _res = {v___x_3031_, v_tag_3032_};
return _res;
}
else
{
lean_object* v___y_3033_; uint8_t v___y_3034_; 
lean_dec(v___x_3029_);
lean_inc_ref(v_expr_3027_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_expr_3027_, v_a_2966_, v_a_2967_);
v___y_3033_ = _res.v0;
v___y_3034_ = _res.v1;
}
if (v___y_3034_ == 0)
{
lean_object* v_snd_3035_; lean_object* v_visitedExprs_3036_; lean_object* v_fst_3037_; lean_object* v___x_3039_; uint8_t v_isShared_3040_; uint8_t v_isSharedCheck_3086_; 
v_snd_3035_ = lean_ctor_get(v___y_3033_, 1);
lean_inc(v_snd_3035_);
v_visitedExprs_3036_ = lean_ctor_get(v_snd_3035_, 2);
lean_inc_ref(v_visitedExprs_3036_);
v_fst_3037_ = lean_ctor_get(v___y_3033_, 0);
v_isSharedCheck_3086_ = !lean_is_exclusive(v___y_3033_);
if (v_isSharedCheck_3086_ == 0)
{
lean_object* v_unused_3087_; 
v_unused_3087_ = lean_ctor_get(v___y_3033_, 1);
lean_dec(v_unused_3087_);
v___x_3039_ = v___y_3033_;
v_isShared_3040_ = v_isSharedCheck_3086_;
goto v_resetjp_3038_;
}
else
{
lean_inc(v_fst_3037_);
lean_dec(v___y_3033_);
v___x_3039_ = lean_box(0);
v_isShared_3040_ = v_isSharedCheck_3086_;
goto v_resetjp_3038_;
}
v_resetjp_3038_:
{
lean_object* v_visitedNames_3041_; lean_object* v_visitedLevels_3042_; lean_object* v_visitedConstants_3043_; lean_object* v_noMDataExprs_3044_; uint8_t v_exportMData_3045_; uint8_t v_exportUnsafe_3046_; uint8_t v_ignoreMissing_3047_; lean_object* v_recursorMap_3048_; lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3084_; 
v_visitedNames_3041_ = lean_ctor_get(v_snd_3035_, 0);
v_visitedLevels_3042_ = lean_ctor_get(v_snd_3035_, 1);
v_visitedConstants_3043_ = lean_ctor_get(v_snd_3035_, 3);
v_noMDataExprs_3044_ = lean_ctor_get(v_snd_3035_, 4);
v_exportMData_3045_ = lean_ctor_get_uint8(v_snd_3035_, sizeof(void*)*6);
v_exportUnsafe_3046_ = lean_ctor_get_uint8(v_snd_3035_, sizeof(void*)*6 + 1);
v_ignoreMissing_3047_ = lean_ctor_get_uint8(v_snd_3035_, sizeof(void*)*6 + 2);
v_recursorMap_3048_ = lean_ctor_get(v_snd_3035_, 5);
v_isSharedCheck_3084_ = !lean_is_exclusive(v_snd_3035_);
if (v_isSharedCheck_3084_ == 0)
{
lean_object* v_unused_3085_; 
v_unused_3085_ = lean_ctor_get(v_snd_3035_, 2);
lean_dec(v_unused_3085_);
v___x_3050_ = v_snd_3035_;
v_isShared_3051_ = v_isSharedCheck_3084_;
goto v_resetjp_3049_;
}
else
{
lean_inc(v_recursorMap_3048_);
lean_inc(v_noMDataExprs_3044_);
lean_inc(v_visitedConstants_3043_);
lean_inc(v_visitedLevels_3042_);
lean_inc(v_visitedNames_3041_);
lean_dec(v_snd_3035_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3084_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v_size_3052_; lean_object* v_visitedNames_3054_; lean_object* v_visitedLevels_3055_; lean_object* v_visitedExprs_3056_; lean_object* v_visitedConstants_3057_; lean_object* v_noMDataExprs_3058_; uint8_t v_exportMData_3059_; uint8_t v_exportUnsafe_3060_; uint8_t v_ignoreMissing_3061_; lean_object* v_recursorMap_3062_; lean_object* v_out_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; uint8_t v___x_3080_; 
v_size_3052_ = lean_ctor_get(v_visitedExprs_3036_, 0);
lean_inc(v_size_3052_);
v_out_3071_ = lean_ctor_get(v_a_2966_, 1);
lean_inc(v_data_3026_);
v___x_3072_ = l___private_LeanExport_Basic_0__Lean_KVMap_toJson(v_data_3026_);
v___x_3073_ = l_Lean_Json_compress(v___x_3072_);
v___x_3074_ = lean_st_ref_take(v_out_3071_);
v___x_3075_ = l_LeanExport_Scan_writeMdataLine(v_size_3052_, v___x_3073_, v_fst_3037_, v___x_3074_);
lean_dec(v_fst_3037_);
lean_dec_ref(v___x_3073_);
v___x_3076_ = lean_st_ref_put(v_out_3071_, v___x_3075_);
v___x_3077_ = lean_st_ref_get(v_out_3071_);
v___x_3078_ = lean_unsigned_to_nat(1048576u);
v___x_3079_ = lean_byte_array_size(v___x_3077_);
lean_dec(v___x_3077_);
v___x_3080_ = lean_nat_dec_le(v___x_3078_, v___x_3079_);
if (v___x_3080_ == 0)
{
v_visitedNames_3054_ = v_visitedNames_3041_;
v_visitedLevels_3055_ = v_visitedLevels_3042_;
v_visitedExprs_3056_ = v_visitedExprs_3036_;
v_visitedConstants_3057_ = v_visitedConstants_3043_;
v_noMDataExprs_3058_ = v_noMDataExprs_3044_;
v_exportMData_3059_ = v_exportMData_3045_;
v_exportUnsafe_3060_ = v_exportUnsafe_3046_;
v_ignoreMissing_3061_ = v_ignoreMissing_3047_;
v_recursorMap_3062_ = v_recursorMap_3048_;
goto v___jp_3053_;
}
else
{
lean_object* v___y_3081_; uint8_t v___y_3082_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_3071_);
v___y_3081_ = _res.v0;
v___y_3082_ = _res.v1;
}
if (v___y_3082_ == 0)
{
lean_dec(v___y_3081_);
v_visitedNames_3054_ = v_visitedNames_3041_;
v_visitedLevels_3055_ = v_visitedLevels_3042_;
v_visitedExprs_3056_ = v_visitedExprs_3036_;
v_visitedConstants_3057_ = v_visitedConstants_3043_;
v_noMDataExprs_3058_ = v_noMDataExprs_3044_;
v_exportMData_3059_ = v_exportMData_3045_;
v_exportUnsafe_3060_ = v_exportUnsafe_3046_;
v_ignoreMissing_3061_ = v_ignoreMissing_3047_;
v_recursorMap_3062_ = v_recursorMap_3048_;
goto v___jp_3053_;
}
else
{
uint8_t v_tag_3083_; 
lean_dec(v_size_3052_);
lean_del_object(v___x_3050_);
lean_dec(v_recursorMap_3048_);
lean_dec_ref(v_noMDataExprs_3044_);
lean_dec_ref(v_visitedConstants_3043_);
lean_dec_ref(v_visitedLevels_3042_);
lean_dec_ref(v_visitedNames_3041_);
lean_del_object(v___x_3039_);
lean_dec_ref(v_visitedExprs_3036_);
lean_dec_ref_known(v_e_2965_, 2);
v_tag_3083_ = 1;
struct lean_results_1 _res = {v___y_3081_, v_tag_3083_};
return _res;
}
}
v___jp_3053_:
{
lean_object* v___x_3063_; lean_object* v___x_3065_; 
lean_inc(v_size_3052_);
v___x_3063_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_3056_, v_e_2965_, v_size_3052_);
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 5, v_recursorMap_3062_);
lean_ctor_set(v___x_3050_, 4, v_noMDataExprs_3058_);
lean_ctor_set(v___x_3050_, 3, v_visitedConstants_3057_);
lean_ctor_set(v___x_3050_, 2, v___x_3063_);
lean_ctor_set(v___x_3050_, 1, v_visitedLevels_3055_);
lean_ctor_set(v___x_3050_, 0, v_visitedNames_3054_);
v___x_3065_ = v___x_3050_;
goto v_reusejp_3064_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v_visitedNames_3054_);
lean_ctor_set(v_reuseFailAlloc_3070_, 1, v_visitedLevels_3055_);
lean_ctor_set(v_reuseFailAlloc_3070_, 2, v___x_3063_);
lean_ctor_set(v_reuseFailAlloc_3070_, 3, v_visitedConstants_3057_);
lean_ctor_set(v_reuseFailAlloc_3070_, 4, v_noMDataExprs_3058_);
lean_ctor_set(v_reuseFailAlloc_3070_, 5, v_recursorMap_3062_);
v___x_3065_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3064_;
}
v_reusejp_3064_:
{
lean_object* v___x_3067_; 
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*6, v_exportMData_3059_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*6 + 1, v_exportUnsafe_3060_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*6 + 2, v_ignoreMissing_3061_);
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 1, v___x_3065_);
lean_ctor_set(v___x_3039_, 0, v_size_3052_);
v___x_3067_ = v___x_3039_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_size_3052_);
lean_ctor_set(v_reuseFailAlloc_3069_, 1, v___x_3065_);
v___x_3067_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
uint8_t v_tag_3068_; 
v_tag_3068_ = 0;
struct lean_results_1 _res = {v___x_3067_, v_tag_3068_};
return _res;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2965_, 2);
struct lean_results_1 _res = {v___y_3033_, v___y_3034_};
return _res;
}
}
}
else
{
lean_object* v_visitedNames_3088_; lean_object* v_visitedLevels_3089_; lean_object* v_visitedExprs_3090_; lean_object* v_visitedConstants_3091_; lean_object* v_noMDataExprs_3092_; uint8_t v_exportMData_3093_; uint8_t v_exportUnsafe_3094_; uint8_t v_ignoreMissing_3095_; lean_object* v_recursorMap_3096_; lean_object* v___x_3097_; 
v_visitedNames_3088_ = lean_ctor_get(v_a_2967_, 0);
v_visitedLevels_3089_ = lean_ctor_get(v_a_2967_, 1);
v_visitedExprs_3090_ = lean_ctor_get(v_a_2967_, 2);
v_visitedConstants_3091_ = lean_ctor_get(v_a_2967_, 3);
v_noMDataExprs_3092_ = lean_ctor_get(v_a_2967_, 4);
v_exportMData_3093_ = lean_ctor_get_uint8(v_a_2967_, sizeof(void*)*6);
v_exportUnsafe_3094_ = lean_ctor_get_uint8(v_a_2967_, sizeof(void*)*6 + 1);
v_ignoreMissing_3095_ = lean_ctor_get_uint8(v_a_2967_, sizeof(void*)*6 + 2);
v_recursorMap_3096_ = lean_ctor_get(v_a_2967_, 5);
v___x_3097_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3090_, v_e_2965_);
if (lean_obj_tag(v___x_3097_) == 1)
{
lean_object* v_val_3098_; lean_object* v___x_3099_; uint8_t v_tag_3100_; 
lean_dec_ref(v_e_2965_);
v_val_3098_ = lean_ctor_get(v___x_3097_, 0);
lean_inc(v_val_3098_);
lean_dec_ref_known(v___x_3097_, 1);
v___x_3099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3099_, 0, v_val_3098_);
lean_ctor_set(v___x_3099_, 1, v_a_2967_);
v_tag_3100_ = 0;
struct lean_results_1 _res = {v___x_3099_, v_tag_3100_};
return _res;
}
else
{
lean_dec(v___x_3097_);
switch(lean_ptr_tag(v_e_2965_))
{
case 0:
{
lean_object* v_deBruijnIndex_3101_; lean_object* v___x_3102_; 
lean_inc(v_recursorMap_3096_);
lean_inc_ref(v_noMDataExprs_3092_);
lean_inc_ref(v_visitedConstants_3091_);
lean_inc_ref(v_visitedExprs_3090_);
lean_inc_ref(v_visitedLevels_3089_);
lean_inc_ref(v_visitedNames_3088_);
lean_dec_ref(v_a_2967_);
v_deBruijnIndex_3101_ = lean_ctor_get(v_e_2965_, 0);
lean_inc(v_deBruijnIndex_3101_);
v___x_3102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3102_, 0, v_deBruijnIndex_3101_);
v_fst_2985_ = v___x_3102_;
v_visitedNames_2986_ = v_visitedNames_3088_;
v_visitedLevels_2987_ = v_visitedLevels_3089_;
v_visitedExprs_2988_ = v_visitedExprs_3090_;
v_visitedConstants_2989_ = v_visitedConstants_3091_;
v_noMDataExprs_2990_ = v_noMDataExprs_3092_;
v_exportMData_2991_ = v_exportMData_3093_;
v_exportUnsafe_2992_ = v_exportUnsafe_3094_;
v_ignoreMissing_2993_ = v_ignoreMissing_3095_;
v_recursorMap_2994_ = v_recursorMap_3096_;
goto v___jp_2984_;
}
case 3:
{
lean_object* v_u_3103_; lean_object* v___y_3104_; uint8_t v___y_3105_; 
v_u_3103_ = lean_ctor_get(v_e_2965_, 0);
lean_inc(v_u_3103_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_u_3103_, v_a_2966_, v_a_2967_);
v___y_3104_ = _res.v0;
v___y_3105_ = _res.v1;
}
if (v___y_3105_ == 0)
{
lean_object* v_fst_3106_; lean_object* v_snd_3107_; lean_object* v___x_3108_; 
v_fst_3106_ = lean_ctor_get(v___y_3104_, 0);
lean_inc(v_fst_3106_);
v_snd_3107_ = lean_ctor_get(v___y_3104_, 1);
lean_inc(v_snd_3107_);
lean_dec(v___y_3104_);
v___x_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3108_, 0, v_fst_3106_);
v_fst_3008_ = v___x_3108_;
v_snd_3009_ = v_snd_3107_;
goto v___jp_3007_;
}
else
{
lean_dec_ref_known(v_e_2965_, 1);
struct lean_results_1 _res = {v___y_3104_, v___y_3105_};
return _res;
}
}
case 4:
{
lean_object* v_declName_3109_; lean_object* v_us_3110_; lean_object* v___y_3111_; uint8_t v___y_3112_; 
v_declName_3109_ = lean_ctor_get(v_e_2965_, 0);
v_us_3110_ = lean_ctor_get(v_e_2965_, 1);
lean_inc(v_declName_3109_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3109_, v_a_2966_, v_a_2967_);
v___y_3111_ = _res.v0;
v___y_3112_ = _res.v1;
}
if (v___y_3112_ == 0)
{
lean_object* v_fst_3113_; lean_object* v_snd_3114_; lean_object* v___x_3115_; lean_object* v___y_3116_; uint8_t v___y_3117_; 
v_fst_3113_ = lean_ctor_get(v___y_3111_, 0);
lean_inc(v_fst_3113_);
v_snd_3114_ = lean_ctor_get(v___y_3111_, 1);
lean_inc(v_snd_3114_);
lean_dec(v___y_3111_);
v___x_3115_ = lean_box(0);
lean_inc(v_us_3110_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_us_3110_, v___x_3115_, v_a_2966_, v_snd_3114_);
v___y_3116_ = _res.v0;
v___y_3117_ = _res.v1;
}
if (v___y_3117_ == 0)
{
lean_object* v_fst_3118_; lean_object* v_snd_3119_; lean_object* v___x_3121_; uint8_t v_isShared_3122_; uint8_t v_isSharedCheck_3126_; 
v_fst_3118_ = lean_ctor_get(v___y_3116_, 0);
v_snd_3119_ = lean_ctor_get(v___y_3116_, 1);
v_isSharedCheck_3126_ = !lean_is_exclusive(v___y_3116_);
if (v_isSharedCheck_3126_ == 0)
{
v___x_3121_ = v___y_3116_;
v_isShared_3122_ = v_isSharedCheck_3126_;
goto v_resetjp_3120_;
}
else
{
lean_inc(v_snd_3119_);
lean_inc(v_fst_3118_);
lean_dec(v___y_3116_);
v___x_3121_ = lean_box(0);
v_isShared_3122_ = v_isSharedCheck_3126_;
goto v_resetjp_3120_;
}
v_resetjp_3120_:
{
lean_object* v___x_3124_; 
if (v_isShared_3122_ == 0)
{
lean_ctor_set_tag(v___x_3121_, 2);
lean_ctor_set(v___x_3121_, 1, v_fst_3118_);
lean_ctor_set(v___x_3121_, 0, v_fst_3113_);
v___x_3124_ = v___x_3121_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v_fst_3113_);
lean_ctor_set(v_reuseFailAlloc_3125_, 1, v_fst_3118_);
v___x_3124_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
v_fst_3008_ = v___x_3124_;
v_snd_3009_ = v_snd_3119_;
goto v___jp_3007_;
}
}
}
else
{
uint8_t v_tag_3127_; 
lean_dec(v_fst_3113_);
lean_dec_ref_known(v_e_2965_, 2);
v_tag_3127_ = 1;
struct lean_results_1 _res = {v___y_3116_, v_tag_3127_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2965_, 2);
struct lean_results_1 _res = {v___y_3111_, v___y_3112_};
return _res;
}
}
case 5:
{
lean_object* v_fn_3128_; lean_object* v_arg_3129_; lean_object* v___y_3130_; uint8_t v___y_3131_; 
v_fn_3128_ = lean_ctor_get(v_e_2965_, 0);
v_arg_3129_ = lean_ctor_get(v_e_2965_, 1);
lean_inc_ref(v_fn_3128_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_fn_3128_, v_a_2966_, v_a_2967_);
v___y_3130_ = _res.v0;
v___y_3131_ = _res.v1;
}
if (v___y_3131_ == 0)
{
lean_object* v_fst_3132_; lean_object* v_snd_3133_; lean_object* v___y_3134_; uint8_t v___y_3135_; 
v_fst_3132_ = lean_ctor_get(v___y_3130_, 0);
lean_inc(v_fst_3132_);
v_snd_3133_ = lean_ctor_get(v___y_3130_, 1);
lean_inc(v_snd_3133_);
lean_dec(v___y_3130_);
lean_inc_ref(v_arg_3129_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_arg_3129_, v_a_2966_, v_snd_3133_);
v___y_3134_ = _res.v0;
v___y_3135_ = _res.v1;
}
if (v___y_3135_ == 0)
{
lean_object* v_fst_3136_; lean_object* v_snd_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3144_; 
v_fst_3136_ = lean_ctor_get(v___y_3134_, 0);
v_snd_3137_ = lean_ctor_get(v___y_3134_, 1);
v_isSharedCheck_3144_ = !lean_is_exclusive(v___y_3134_);
if (v_isSharedCheck_3144_ == 0)
{
v___x_3139_ = v___y_3134_;
v_isShared_3140_ = v_isSharedCheck_3144_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_snd_3137_);
lean_inc(v_fst_3136_);
lean_dec(v___y_3134_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3144_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v___x_3142_; 
if (v_isShared_3140_ == 0)
{
lean_ctor_set_tag(v___x_3139_, 3);
lean_ctor_set(v___x_3139_, 1, v_fst_3136_);
lean_ctor_set(v___x_3139_, 0, v_fst_3132_);
v___x_3142_ = v___x_3139_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v_fst_3132_);
lean_ctor_set(v_reuseFailAlloc_3143_, 1, v_fst_3136_);
v___x_3142_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
v_fst_3008_ = v___x_3142_;
v_snd_3009_ = v_snd_3137_;
goto v___jp_3007_;
}
}
}
else
{
lean_dec(v_fst_3132_);
lean_dec_ref_known(v_e_2965_, 2);
struct lean_results_1 _res = {v___y_3134_, v___y_3135_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2965_, 2);
struct lean_results_1 _res = {v___y_3130_, v___y_3131_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_3145_; lean_object* v_binderType_3146_; lean_object* v_body_3147_; uint8_t v_binderInfo_3148_; lean_object* v___y_3149_; uint8_t v___y_3150_; 
v_binderName_3145_ = lean_ctor_get(v_e_2965_, 0);
v_binderType_3146_ = lean_ctor_get(v_e_2965_, 1);
v_body_3147_ = lean_ctor_get(v_e_2965_, 2);
v_binderInfo_3148_ = lean_ctor_get_uint8(v_e_2965_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3145_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3145_, v_a_2966_, v_a_2967_);
v___y_3149_ = _res.v0;
v___y_3150_ = _res.v1;
}
if (v___y_3150_ == 0)
{
lean_object* v_fst_3151_; lean_object* v_snd_3152_; lean_object* v___y_3153_; uint8_t v___y_3154_; 
v_fst_3151_ = lean_ctor_get(v___y_3149_, 0);
lean_inc(v_fst_3151_);
v_snd_3152_ = lean_ctor_get(v___y_3149_, 1);
lean_inc(v_snd_3152_);
lean_dec(v___y_3149_);
lean_inc_ref(v_binderType_3146_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_binderType_3146_, v_a_2966_, v_snd_3152_);
v___y_3153_ = _res.v0;
v___y_3154_ = _res.v1;
}
if (v___y_3154_ == 0)
{
lean_object* v_fst_3155_; lean_object* v_snd_3156_; lean_object* v___y_3157_; uint8_t v___y_3158_; 
v_fst_3155_ = lean_ctor_get(v___y_3153_, 0);
lean_inc(v_fst_3155_);
v_snd_3156_ = lean_ctor_get(v___y_3153_, 1);
lean_inc(v_snd_3156_);
lean_dec(v___y_3153_);
lean_inc_ref(v_body_3147_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_body_3147_, v_a_2966_, v_snd_3156_);
v___y_3157_ = _res.v0;
v___y_3158_ = _res.v1;
}
if (v___y_3158_ == 0)
{
lean_object* v_fst_3159_; lean_object* v_snd_3160_; uint8_t v___x_3161_; lean_object* v___x_3162_; 
v_fst_3159_ = lean_ctor_get(v___y_3157_, 0);
lean_inc(v_fst_3159_);
v_snd_3160_ = lean_ctor_get(v___y_3157_, 1);
lean_inc(v_snd_3160_);
lean_dec(v___y_3157_);
v___x_3161_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3148_);
v___x_3162_ = lean_alloc_ctor(4, 3, 1);
lean_ctor_set(v___x_3162_, 0, v_fst_3151_);
lean_ctor_set(v___x_3162_, 1, v_fst_3155_);
lean_ctor_set(v___x_3162_, 2, v_fst_3159_);
lean_ctor_set_uint8(v___x_3162_, sizeof(void*)*3, v___x_3161_);
v_fst_3008_ = v___x_3162_;
v_snd_3009_ = v_snd_3160_;
goto v___jp_3007_;
}
else
{
lean_dec(v_fst_3155_);
lean_dec(v_fst_3151_);
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3157_, v___y_3158_};
return _res;
}
}
else
{
lean_dec(v_fst_3151_);
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3153_, v___y_3154_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3149_, v___y_3150_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_3163_; lean_object* v_binderType_3164_; lean_object* v_body_3165_; uint8_t v_binderInfo_3166_; lean_object* v___y_3167_; uint8_t v___y_3168_; 
v_binderName_3163_ = lean_ctor_get(v_e_2965_, 0);
v_binderType_3164_ = lean_ctor_get(v_e_2965_, 1);
v_body_3165_ = lean_ctor_get(v_e_2965_, 2);
v_binderInfo_3166_ = lean_ctor_get_uint8(v_e_2965_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3163_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3163_, v_a_2966_, v_a_2967_);
v___y_3167_ = _res.v0;
v___y_3168_ = _res.v1;
}
if (v___y_3168_ == 0)
{
lean_object* v_fst_3169_; lean_object* v_snd_3170_; lean_object* v___y_3171_; uint8_t v___y_3172_; 
v_fst_3169_ = lean_ctor_get(v___y_3167_, 0);
lean_inc(v_fst_3169_);
v_snd_3170_ = lean_ctor_get(v___y_3167_, 1);
lean_inc(v_snd_3170_);
lean_dec(v___y_3167_);
lean_inc_ref(v_binderType_3164_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_binderType_3164_, v_a_2966_, v_snd_3170_);
v___y_3171_ = _res.v0;
v___y_3172_ = _res.v1;
}
if (v___y_3172_ == 0)
{
lean_object* v_fst_3173_; lean_object* v_snd_3174_; lean_object* v___y_3175_; uint8_t v___y_3176_; 
v_fst_3173_ = lean_ctor_get(v___y_3171_, 0);
lean_inc(v_fst_3173_);
v_snd_3174_ = lean_ctor_get(v___y_3171_, 1);
lean_inc(v_snd_3174_);
lean_dec(v___y_3171_);
lean_inc_ref(v_body_3165_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_body_3165_, v_a_2966_, v_snd_3174_);
v___y_3175_ = _res.v0;
v___y_3176_ = _res.v1;
}
if (v___y_3176_ == 0)
{
lean_object* v_fst_3177_; lean_object* v_snd_3178_; uint8_t v___x_3179_; lean_object* v___x_3180_; 
v_fst_3177_ = lean_ctor_get(v___y_3175_, 0);
lean_inc(v_fst_3177_);
v_snd_3178_ = lean_ctor_get(v___y_3175_, 1);
lean_inc(v_snd_3178_);
lean_dec(v___y_3175_);
v___x_3179_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3166_);
v___x_3180_ = lean_alloc_ctor(5, 3, 1);
lean_ctor_set(v___x_3180_, 0, v_fst_3169_);
lean_ctor_set(v___x_3180_, 1, v_fst_3173_);
lean_ctor_set(v___x_3180_, 2, v_fst_3177_);
lean_ctor_set_uint8(v___x_3180_, sizeof(void*)*3, v___x_3179_);
v_fst_3008_ = v___x_3180_;
v_snd_3009_ = v_snd_3178_;
goto v___jp_3007_;
}
else
{
lean_dec(v_fst_3173_);
lean_dec(v_fst_3169_);
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3175_, v___y_3176_};
return _res;
}
}
else
{
lean_dec(v_fst_3169_);
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3171_, v___y_3172_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3167_, v___y_3168_};
return _res;
}
}
case 8:
{
lean_object* v_declName_3181_; lean_object* v_type_3182_; lean_object* v_value_3183_; lean_object* v_body_3184_; uint8_t v_nondep_3185_; lean_object* v___y_3186_; uint8_t v___y_3187_; 
v_declName_3181_ = lean_ctor_get(v_e_2965_, 0);
v_type_3182_ = lean_ctor_get(v_e_2965_, 1);
v_value_3183_ = lean_ctor_get(v_e_2965_, 2);
v_body_3184_ = lean_ctor_get(v_e_2965_, 3);
v_nondep_3185_ = lean_ctor_get_uint8(v_e_2965_, sizeof(void*)*4 + 8);
lean_inc(v_declName_3181_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3181_, v_a_2966_, v_a_2967_);
v___y_3186_ = _res.v0;
v___y_3187_ = _res.v1;
}
if (v___y_3187_ == 0)
{
lean_object* v_fst_3188_; lean_object* v_snd_3189_; lean_object* v___y_3190_; uint8_t v___y_3191_; 
v_fst_3188_ = lean_ctor_get(v___y_3186_, 0);
lean_inc(v_fst_3188_);
v_snd_3189_ = lean_ctor_get(v___y_3186_, 1);
lean_inc(v_snd_3189_);
lean_dec(v___y_3186_);
lean_inc_ref(v_type_3182_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_type_3182_, v_a_2966_, v_snd_3189_);
v___y_3190_ = _res.v0;
v___y_3191_ = _res.v1;
}
if (v___y_3191_ == 0)
{
lean_object* v_fst_3192_; lean_object* v_snd_3193_; lean_object* v___y_3194_; uint8_t v___y_3195_; 
v_fst_3192_ = lean_ctor_get(v___y_3190_, 0);
lean_inc(v_fst_3192_);
v_snd_3193_ = lean_ctor_get(v___y_3190_, 1);
lean_inc(v_snd_3193_);
lean_dec(v___y_3190_);
lean_inc_ref(v_value_3183_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_value_3183_, v_a_2966_, v_snd_3193_);
v___y_3194_ = _res.v0;
v___y_3195_ = _res.v1;
}
if (v___y_3195_ == 0)
{
lean_object* v_fst_3196_; lean_object* v_snd_3197_; lean_object* v___y_3198_; uint8_t v___y_3199_; 
v_fst_3196_ = lean_ctor_get(v___y_3194_, 0);
lean_inc(v_fst_3196_);
v_snd_3197_ = lean_ctor_get(v___y_3194_, 1);
lean_inc(v_snd_3197_);
lean_dec(v___y_3194_);
lean_inc_ref(v_body_3184_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_body_3184_, v_a_2966_, v_snd_3197_);
v___y_3198_ = _res.v0;
v___y_3199_ = _res.v1;
}
if (v___y_3199_ == 0)
{
lean_object* v_fst_3200_; lean_object* v_snd_3201_; lean_object* v___x_3202_; 
v_fst_3200_ = lean_ctor_get(v___y_3198_, 0);
lean_inc(v_fst_3200_);
v_snd_3201_ = lean_ctor_get(v___y_3198_, 1);
lean_inc(v_snd_3201_);
lean_dec(v___y_3198_);
v___x_3202_ = lean_alloc_ctor(6, 4, 1);
lean_ctor_set(v___x_3202_, 0, v_fst_3188_);
lean_ctor_set(v___x_3202_, 1, v_fst_3192_);
lean_ctor_set(v___x_3202_, 2, v_fst_3196_);
lean_ctor_set(v___x_3202_, 3, v_fst_3200_);
lean_ctor_set_uint8(v___x_3202_, sizeof(void*)*4, v_nondep_3185_);
v_fst_3008_ = v___x_3202_;
v_snd_3009_ = v_snd_3201_;
goto v___jp_3007_;
}
else
{
lean_dec(v_fst_3196_);
lean_dec(v_fst_3192_);
lean_dec(v_fst_3188_);
lean_dec_ref_known(v_e_2965_, 4);
struct lean_results_1 _res = {v___y_3198_, v___y_3199_};
return _res;
}
}
else
{
lean_dec(v_fst_3192_);
lean_dec(v_fst_3188_);
lean_dec_ref_known(v_e_2965_, 4);
struct lean_results_1 _res = {v___y_3194_, v___y_3195_};
return _res;
}
}
else
{
lean_dec(v_fst_3188_);
lean_dec_ref_known(v_e_2965_, 4);
struct lean_results_1 _res = {v___y_3190_, v___y_3191_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2965_, 4);
struct lean_results_1 _res = {v___y_3186_, v___y_3187_};
return _res;
}
}
case 9:
{
lean_object* v_a_3203_; 
v_a_3203_ = lean_ctor_get(v_e_2965_, 0);
lean_inc_ref(v_a_3203_);
switch(lean_ptr_tag(v_a_3203_))
{
case 0:
{
lean_object* v_val_3204_; lean_object* v___x_3206_; uint8_t v_isShared_3207_; uint8_t v_isSharedCheck_3215_; 
v_val_3204_ = lean_ctor_get(v_a_3203_, 0);
v_isSharedCheck_3215_ = !lean_is_exclusive(v_a_3203_);
if (v_isSharedCheck_3215_ == 0)
{
v___x_3206_ = v_a_3203_;
v_isShared_3207_ = v_isSharedCheck_3215_;
goto v_resetjp_3205_;
}
else
{
lean_inc(v_val_3204_);
lean_dec(v_a_3203_);
v___x_3206_ = lean_box(0);
v_isShared_3207_ = v_isSharedCheck_3215_;
goto v_resetjp_3205_;
}
v_resetjp_3205_:
{
lean_object* v___y_3208_; uint8_t v___y_3209_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_2966_, v_a_2967_);
v___y_3208_ = _res.v0;
v___y_3209_ = _res.v1;
}
if (v___y_3209_ == 0)
{
lean_object* v_snd_3210_; lean_object* v___x_3212_; 
v_snd_3210_ = lean_ctor_get(v___y_3208_, 1);
lean_inc(v_snd_3210_);
lean_dec(v___y_3208_);
if (v_isShared_3207_ == 0)
{
lean_ctor_set_tag(v___x_3206_, 8);
v___x_3212_ = v___x_3206_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v_val_3204_);
v___x_3212_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
v_fst_3008_ = v___x_3212_;
v_snd_3009_ = v_snd_3210_;
goto v___jp_3007_;
}
}
else
{
uint8_t v_tag_3214_; 
lean_del_object(v___x_3206_);
lean_dec(v_val_3204_);
lean_dec_ref_known(v_e_2965_, 1);
v_tag_3214_ = 1;
struct lean_results_1 _res = {v___y_3208_, v_tag_3214_};
return _res;
}
}
}
case 1:
{
lean_object* v_val_3216_; lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3227_; 
v_val_3216_ = lean_ctor_get(v_a_3203_, 0);
v_isSharedCheck_3227_ = !lean_is_exclusive(v_a_3203_);
if (v_isSharedCheck_3227_ == 0)
{
v___x_3218_ = v_a_3203_;
v_isShared_3219_ = v_isSharedCheck_3227_;
goto v_resetjp_3217_;
}
else
{
lean_inc(v_val_3216_);
lean_dec(v_a_3203_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3227_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
lean_object* v___y_3220_; uint8_t v___y_3221_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_2966_, v_a_2967_);
v___y_3220_ = _res.v0;
v___y_3221_ = _res.v1;
}
if (v___y_3221_ == 0)
{
lean_object* v_snd_3222_; lean_object* v___x_3224_; 
v_snd_3222_ = lean_ctor_get(v___y_3220_, 1);
lean_inc(v_snd_3222_);
lean_dec(v___y_3220_);
if (v_isShared_3219_ == 0)
{
lean_ctor_set_tag(v___x_3218_, 9);
v___x_3224_ = v___x_3218_;
goto v_reusejp_3223_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v_val_3216_);
v___x_3224_ = v_reuseFailAlloc_3225_;
goto v_reusejp_3223_;
}
v_reusejp_3223_:
{
v_fst_3008_ = v___x_3224_;
v_snd_3009_ = v_snd_3222_;
goto v___jp_3007_;
}
}
else
{
uint8_t v_tag_3226_; 
lean_del_object(v___x_3218_);
lean_dec_ref(v_val_3216_);
lean_dec_ref_known(v_e_2965_, 1);
v_tag_3226_ = 1;
struct lean_results_1 _res = {v___y_3220_, v_tag_3226_};
return _res;
}
}
}
case 2:
{
lean_object* v_val_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3239_; 
v_val_3228_ = lean_ctor_get(v_a_3203_, 0);
v_isSharedCheck_3239_ = !lean_is_exclusive(v_a_3203_);
if (v_isSharedCheck_3239_ == 0)
{
v___x_3230_ = v_a_3203_;
v_isShared_3231_ = v_isSharedCheck_3239_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_val_3228_);
lean_dec(v_a_3203_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3239_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v___y_3232_; uint8_t v___y_3233_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_2966_, v_a_2967_);
v___y_3232_ = _res.v0;
v___y_3233_ = _res.v1;
}
if (v___y_3233_ == 0)
{
lean_object* v_snd_3234_; lean_object* v___x_3236_; 
v_snd_3234_ = lean_ctor_get(v___y_3232_, 1);
lean_inc(v_snd_3234_);
lean_dec(v___y_3232_);
if (v_isShared_3231_ == 0)
{
lean_ctor_set_tag(v___x_3230_, 10);
v___x_3236_ = v___x_3230_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3237_; 
v_reuseFailAlloc_3237_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3237_, 0, v_val_3228_);
v___x_3236_ = v_reuseFailAlloc_3237_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
v_fst_3008_ = v___x_3236_;
v_snd_3009_ = v_snd_3234_;
goto v___jp_3007_;
}
}
else
{
uint8_t v_tag_3238_; 
lean_del_object(v___x_3230_);
lean_dec_ref(v_val_3228_);
lean_dec_ref_known(v_e_2965_, 1);
v_tag_3238_ = 1;
struct lean_results_1 _res = {v___y_3232_, v_tag_3238_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 10:
{
lean_object* v___x_3240_; lean_object* v___x_3241_; 
v___x_3240_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__1, &l_LeanExport_dumpExprAux___closed__1_once, _init_l_LeanExport_dumpExprAux___closed__1);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3240_, v_a_2966_, v_a_2967_);
v___x_3241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3241_, 0, _res.v0);
}
v___y_3020_ = v___x_3241_;
goto v___jp_3019_;
}
case 11:
{
lean_object* v_typeName_3242_; lean_object* v_idx_3243_; lean_object* v_struct_3244_; lean_object* v___y_3245_; uint8_t v___y_3246_; 
v_typeName_3242_ = lean_ctor_get(v_e_2965_, 0);
v_idx_3243_ = lean_ctor_get(v_e_2965_, 1);
v_struct_3244_ = lean_ctor_get(v_e_2965_, 2);
lean_inc(v_typeName_3242_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_typeName_3242_, v_a_2966_, v_a_2967_);
v___y_3245_ = _res.v0;
v___y_3246_ = _res.v1;
}
if (v___y_3246_ == 0)
{
lean_object* v_fst_3247_; lean_object* v_snd_3248_; lean_object* v___y_3249_; uint8_t v___y_3250_; 
v_fst_3247_ = lean_ctor_get(v___y_3245_, 0);
lean_inc(v_fst_3247_);
v_snd_3248_ = lean_ctor_get(v___y_3245_, 1);
lean_inc(v_snd_3248_);
lean_dec(v___y_3245_);
lean_inc_ref(v_struct_3244_);
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_struct_3244_, v_a_2966_, v_snd_3248_);
v___y_3249_ = _res.v0;
v___y_3250_ = _res.v1;
}
if (v___y_3250_ == 0)
{
lean_object* v_fst_3251_; lean_object* v_snd_3252_; lean_object* v___x_3253_; 
v_fst_3251_ = lean_ctor_get(v___y_3249_, 0);
lean_inc(v_fst_3251_);
v_snd_3252_ = lean_ctor_get(v___y_3249_, 1);
lean_inc(v_snd_3252_);
lean_dec(v___y_3249_);
lean_inc(v_idx_3243_);
v___x_3253_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_3253_, 0, v_fst_3247_);
lean_ctor_set(v___x_3253_, 1, v_idx_3243_);
lean_ctor_set(v___x_3253_, 2, v_fst_3251_);
v_fst_3008_ = v___x_3253_;
v_snd_3009_ = v_snd_3252_;
goto v___jp_3007_;
}
else
{
lean_dec(v_fst_3247_);
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3249_, v___y_3250_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2965_, 3);
struct lean_results_1 _res = {v___y_3245_, v___y_3246_};
return _res;
}
}
default: 
{
lean_object* v___x_3254_; lean_object* v___x_3255_; 
v___x_3254_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__3, &l_LeanExport_dumpExprAux___closed__3_once, _init_l_LeanExport_dumpExprAux___closed__3);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3254_, v_a_2966_, v_a_2967_);
v___x_3255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3255_, 0, _res.v0);
}
v___y_3020_ = v___x_3255_;
goto v___jp_3019_;
}
}
}
}
v___jp_2969_:
{
lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; uint8_t v_tag_2983_; 
lean_inc(v___y_2970_);
v___x_2980_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_2973_, v_e_2965_, v___y_2970_);
v___x_2981_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2981_, 0, v_visitedNames_2971_);
lean_ctor_set(v___x_2981_, 1, v_visitedLevels_2972_);
lean_ctor_set(v___x_2981_, 2, v___x_2980_);
lean_ctor_set(v___x_2981_, 3, v_visitedConstants_2974_);
lean_ctor_set(v___x_2981_, 4, v_noMDataExprs_2975_);
lean_ctor_set(v___x_2981_, 5, v_recursorMap_2979_);
lean_ctor_set_uint8(v___x_2981_, sizeof(void*)*6, v_exportMData_2976_);
lean_ctor_set_uint8(v___x_2981_, sizeof(void*)*6 + 1, v_exportUnsafe_2977_);
lean_ctor_set_uint8(v___x_2981_, sizeof(void*)*6 + 2, v_ignoreMissing_2978_);
v___x_2982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2982_, 0, v___y_2970_);
lean_ctor_set(v___x_2982_, 1, v___x_2981_);
v_tag_2983_ = 0;
struct lean_results_1 _res = {v___x_2982_, v_tag_2983_};
return _res;
}
v___jp_2984_:
{
lean_object* v_size_2995_; lean_object* v_out_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; uint8_t v___x_3003_; 
v_size_2995_ = lean_ctor_get(v_visitedExprs_2988_, 0);
lean_inc(v_size_2995_);
v_out_2996_ = lean_ctor_get(v_a_2966_, 1);
v___x_2997_ = lean_st_ref_take(v_out_2996_);
v___x_2998_ = l_LeanExport_Scan_writeExprLine(v_size_2995_, v_fst_2985_, v___x_2997_);
lean_dec_ref(v_fst_2985_);
v___x_2999_ = lean_st_ref_put(v_out_2996_, v___x_2998_);
v___x_3000_ = lean_st_ref_get(v_out_2996_);
v___x_3001_ = lean_unsigned_to_nat(1048576u);
v___x_3002_ = lean_byte_array_size(v___x_3000_);
lean_dec(v___x_3000_);
v___x_3003_ = lean_nat_dec_le(v___x_3001_, v___x_3002_);
if (v___x_3003_ == 0)
{
v___y_2970_ = v_size_2995_;
v_visitedNames_2971_ = v_visitedNames_2986_;
v_visitedLevels_2972_ = v_visitedLevels_2987_;
v_visitedExprs_2973_ = v_visitedExprs_2988_;
v_visitedConstants_2974_ = v_visitedConstants_2989_;
v_noMDataExprs_2975_ = v_noMDataExprs_2990_;
v_exportMData_2976_ = v_exportMData_2991_;
v_exportUnsafe_2977_ = v_exportUnsafe_2992_;
v_ignoreMissing_2978_ = v_ignoreMissing_2993_;
v_recursorMap_2979_ = v_recursorMap_2994_;
goto v___jp_2969_;
}
else
{
lean_object* v___y_3004_; uint8_t v___y_3005_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_2996_);
v___y_3004_ = _res.v0;
v___y_3005_ = _res.v1;
}
if (v___y_3005_ == 0)
{
lean_dec(v___y_3004_);
v___y_2970_ = v_size_2995_;
v_visitedNames_2971_ = v_visitedNames_2986_;
v_visitedLevels_2972_ = v_visitedLevels_2987_;
v_visitedExprs_2973_ = v_visitedExprs_2988_;
v_visitedConstants_2974_ = v_visitedConstants_2989_;
v_noMDataExprs_2975_ = v_noMDataExprs_2990_;
v_exportMData_2976_ = v_exportMData_2991_;
v_exportUnsafe_2977_ = v_exportUnsafe_2992_;
v_ignoreMissing_2978_ = v_ignoreMissing_2993_;
v_recursorMap_2979_ = v_recursorMap_2994_;
goto v___jp_2969_;
}
else
{
uint8_t v_tag_3006_; 
lean_dec(v_size_2995_);
lean_dec(v_recursorMap_2994_);
lean_dec_ref(v_noMDataExprs_2990_);
lean_dec_ref(v_visitedConstants_2989_);
lean_dec_ref(v_visitedExprs_2988_);
lean_dec_ref(v_visitedLevels_2987_);
lean_dec_ref(v_visitedNames_2986_);
lean_dec_ref(v_e_2965_);
v_tag_3006_ = 1;
struct lean_results_1 _res = {v___y_3004_, v_tag_3006_};
return _res;
}
}
}
v___jp_3007_:
{
lean_object* v_visitedNames_3010_; lean_object* v_visitedLevels_3011_; lean_object* v_visitedExprs_3012_; lean_object* v_visitedConstants_3013_; lean_object* v_noMDataExprs_3014_; uint8_t v_exportMData_3015_; uint8_t v_exportUnsafe_3016_; uint8_t v_ignoreMissing_3017_; lean_object* v_recursorMap_3018_; 
v_visitedNames_3010_ = lean_ctor_get(v_snd_3009_, 0);
lean_inc_ref(v_visitedNames_3010_);
v_visitedLevels_3011_ = lean_ctor_get(v_snd_3009_, 1);
lean_inc_ref(v_visitedLevels_3011_);
v_visitedExprs_3012_ = lean_ctor_get(v_snd_3009_, 2);
lean_inc_ref(v_visitedExprs_3012_);
v_visitedConstants_3013_ = lean_ctor_get(v_snd_3009_, 3);
lean_inc_ref(v_visitedConstants_3013_);
v_noMDataExprs_3014_ = lean_ctor_get(v_snd_3009_, 4);
lean_inc_ref(v_noMDataExprs_3014_);
v_exportMData_3015_ = lean_ctor_get_uint8(v_snd_3009_, sizeof(void*)*6);
v_exportUnsafe_3016_ = lean_ctor_get_uint8(v_snd_3009_, sizeof(void*)*6 + 1);
v_ignoreMissing_3017_ = lean_ctor_get_uint8(v_snd_3009_, sizeof(void*)*6 + 2);
v_recursorMap_3018_ = lean_ctor_get(v_snd_3009_, 5);
lean_inc(v_recursorMap_3018_);
lean_dec_ref(v_snd_3009_);
v_fst_2985_ = v_fst_3008_;
v_visitedNames_2986_ = v_visitedNames_3010_;
v_visitedLevels_2987_ = v_visitedLevels_3011_;
v_visitedExprs_2988_ = v_visitedExprs_3012_;
v_visitedConstants_2989_ = v_visitedConstants_3013_;
v_noMDataExprs_2990_ = v_noMDataExprs_3014_;
v_exportMData_2991_ = v_exportMData_3015_;
v_exportUnsafe_2992_ = v_exportUnsafe_3016_;
v_ignoreMissing_2993_ = v_ignoreMissing_3017_;
v_recursorMap_2994_ = v_recursorMap_3018_;
goto v___jp_2984_;
}
v___jp_3019_:
{
if (lean_ptr_tag(v___y_3020_) == 0)
{
lean_object* v_a_3021_; lean_object* v_fst_3022_; lean_object* v_snd_3023_; 
v_a_3021_ = lean_ctor_get(v___y_3020_, 0);
lean_inc(v_a_3021_);
lean_dec_ref_known(v___y_3020_, 1);
v_fst_3022_ = lean_ctor_get(v_a_3021_, 0);
lean_inc(v_fst_3022_);
v_snd_3023_ = lean_ctor_get(v_a_3021_, 1);
lean_inc(v_snd_3023_);
lean_dec(v_a_3021_);
v_fst_3008_ = v_fst_3022_;
v_snd_3009_ = v_snd_3023_;
goto v___jp_3007_;
}
else
{
lean_object* v_a_3024_; uint8_t v_tag_3025_; 
lean_dec_ref(v_e_2965_);
v_a_3024_ = lean_ctor_get(v___y_3020_, 0);
lean_inc(v_a_3024_);
lean_dec_ref_known(v___y_3020_, 1);
v_tag_3025_ = 1;
struct lean_results_1 _res = {v_a_3024_, v_tag_3025_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpExpr(lean_object* v_e_3256_, lean_object* v_a_3257_, lean_object* v_a_3258_){
_start:
{
uint8_t v_exportMData_3260_; 
v_exportMData_3260_ = lean_ctor_get_uint8(v_a_3258_, sizeof(void*)*6);
if (v_exportMData_3260_ == 0)
{
lean_object* v_visitedNames_3261_; lean_object* v_visitedLevels_3262_; lean_object* v_visitedExprs_3263_; lean_object* v_visitedConstants_3264_; uint8_t v_exportUnsafe_3265_; uint8_t v_ignoreMissing_3266_; lean_object* v_recursorMap_3267_; lean_object* v___x_3269_; uint8_t v_isShared_3270_; uint8_t v_isSharedCheck_3282_; 
v_visitedNames_3261_ = lean_ctor_get(v_a_3258_, 0);
v_visitedLevels_3262_ = lean_ctor_get(v_a_3258_, 1);
v_visitedExprs_3263_ = lean_ctor_get(v_a_3258_, 2);
v_visitedConstants_3264_ = lean_ctor_get(v_a_3258_, 3);
v_exportUnsafe_3265_ = lean_ctor_get_uint8(v_a_3258_, sizeof(void*)*6 + 1);
v_ignoreMissing_3266_ = lean_ctor_get_uint8(v_a_3258_, sizeof(void*)*6 + 2);
v_recursorMap_3267_ = lean_ctor_get(v_a_3258_, 5);
v_isSharedCheck_3282_ = !lean_is_exclusive(v_a_3258_);
if (v_isSharedCheck_3282_ == 0)
{
lean_object* v_unused_3283_; 
v_unused_3283_ = lean_ctor_get(v_a_3258_, 4);
lean_dec(v_unused_3283_);
v___x_3269_ = v_a_3258_;
v_isShared_3270_ = v_isSharedCheck_3282_;
goto v_resetjp_3268_;
}
else
{
lean_inc(v_recursorMap_3267_);
lean_inc(v_visitedConstants_3264_);
lean_inc(v_visitedExprs_3263_);
lean_inc(v_visitedLevels_3262_);
lean_inc(v_visitedNames_3261_);
lean_dec(v_a_3258_);
v___x_3269_ = lean_box(0);
v_isShared_3270_ = v_isSharedCheck_3282_;
goto v_resetjp_3268_;
}
v_resetjp_3268_:
{
lean_object* v___x_3271_; lean_object* v___x_3273_; 
v___x_3271_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_3270_ == 0)
{
lean_ctor_set(v___x_3269_, 4, v___x_3271_);
v___x_3273_ = v___x_3269_;
goto v_reusejp_3272_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v_visitedNames_3261_);
lean_ctor_set(v_reuseFailAlloc_3281_, 1, v_visitedLevels_3262_);
lean_ctor_set(v_reuseFailAlloc_3281_, 2, v_visitedExprs_3263_);
lean_ctor_set(v_reuseFailAlloc_3281_, 3, v_visitedConstants_3264_);
lean_ctor_set(v_reuseFailAlloc_3281_, 4, v___x_3271_);
lean_ctor_set(v_reuseFailAlloc_3281_, 5, v_recursorMap_3267_);
lean_ctor_set_uint8(v_reuseFailAlloc_3281_, sizeof(void*)*6, v_exportMData_3260_);
lean_ctor_set_uint8(v_reuseFailAlloc_3281_, sizeof(void*)*6 + 1, v_exportUnsafe_3265_);
lean_ctor_set_uint8(v_reuseFailAlloc_3281_, sizeof(void*)*6 + 2, v_ignoreMissing_3266_);
v___x_3273_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3272_;
}
v_reusejp_3272_:
{
lean_object* v___y_3274_; uint8_t v___y_3275_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_3256_, v_a_3257_, v___x_3273_);
v___y_3274_ = _res.v0;
v___y_3275_ = _res.v1;
}
if (v___y_3275_ == 0)
{
lean_object* v_fst_3276_; lean_object* v_snd_3277_; 
v_fst_3276_ = lean_ctor_get(v___y_3274_, 0);
lean_inc(v_fst_3276_);
v_snd_3277_ = lean_ctor_get(v___y_3274_, 1);
lean_inc(v_snd_3277_);
lean_dec(v___y_3274_);
return l_LeanExport_dumpExprAux(v_fst_3276_, v_a_3257_, v_snd_3277_);
}
else
{
uint8_t v_tag_3280_; 
v_tag_3280_ = 1;
struct lean_results_1 _res = {v___y_3274_, v_tag_3280_};
return _res;
}
}
}
}
else
{
return l_LeanExport_dumpExprAux(v_e_3256_, v_a_3257_, v_a_3258_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(lean_object* v_cv_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_){
_start:
{
lean_object* v_name_3290_; lean_object* v_levelParams_3291_; lean_object* v_type_3292_; lean_object* v___x_3294_; uint8_t v_isShared_3295_; uint8_t v_isSharedCheck_3322_; 
v_name_3290_ = lean_ctor_get(v_cv_3286_, 0);
v_levelParams_3291_ = lean_ctor_get(v_cv_3286_, 1);
v_type_3292_ = lean_ctor_get(v_cv_3286_, 2);
v_isSharedCheck_3322_ = !lean_is_exclusive(v_cv_3286_);
if (v_isSharedCheck_3322_ == 0)
{
v___x_3294_ = v_cv_3286_;
v_isShared_3295_ = v_isSharedCheck_3322_;
goto v_resetjp_3293_;
}
else
{
lean_inc(v_type_3292_);
lean_inc(v_levelParams_3291_);
lean_inc(v_name_3290_);
lean_dec(v_cv_3286_);
v___x_3294_ = lean_box(0);
v_isShared_3295_ = v_isSharedCheck_3322_;
goto v_resetjp_3293_;
}
v_resetjp_3293_:
{
lean_object* v___y_3296_; uint8_t v___y_3297_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_name_3290_, v_a_3287_, v_a_3288_);
v___y_3296_ = _res.v0;
v___y_3297_ = _res.v1;
}
if (v___y_3297_ == 0)
{
lean_object* v_fst_3298_; lean_object* v_snd_3299_; lean_object* v___y_3300_; uint8_t v___y_3301_; 
v_fst_3298_ = lean_ctor_get(v___y_3296_, 0);
lean_inc(v_fst_3298_);
v_snd_3299_ = lean_ctor_get(v___y_3296_, 1);
lean_inc(v_snd_3299_);
lean_dec(v___y_3296_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_levelParams_3291_, v_a_3287_, v_snd_3299_);
v___y_3300_ = _res.v0;
v___y_3301_ = _res.v1;
}
if (v___y_3301_ == 0)
{
lean_object* v_fst_3302_; lean_object* v_snd_3303_; lean_object* v___y_3304_; uint8_t v___y_3305_; 
v_fst_3302_ = lean_ctor_get(v___y_3300_, 0);
lean_inc(v_fst_3302_);
v_snd_3303_ = lean_ctor_get(v___y_3300_, 1);
lean_inc(v_snd_3303_);
lean_dec(v___y_3300_);
{
struct lean_results_1 _res = l_LeanExport_dumpExpr(v_type_3292_, v_a_3287_, v_snd_3303_);
v___y_3304_ = _res.v0;
v___y_3305_ = _res.v1;
}
if (v___y_3305_ == 0)
{
lean_object* v_fst_3306_; lean_object* v_snd_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3318_; 
v_fst_3306_ = lean_ctor_get(v___y_3304_, 0);
v_snd_3307_ = lean_ctor_get(v___y_3304_, 1);
v_isSharedCheck_3318_ = !lean_is_exclusive(v___y_3304_);
if (v_isSharedCheck_3318_ == 0)
{
v___x_3309_ = v___y_3304_;
v_isShared_3310_ = v_isSharedCheck_3318_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_snd_3307_);
lean_inc(v_fst_3306_);
lean_dec(v___y_3304_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3318_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___x_3312_; 
if (v_isShared_3295_ == 0)
{
lean_ctor_set(v___x_3294_, 2, v_fst_3306_);
lean_ctor_set(v___x_3294_, 1, v_fst_3302_);
lean_ctor_set(v___x_3294_, 0, v_fst_3298_);
v___x_3312_ = v___x_3294_;
goto v_reusejp_3311_;
}
else
{
lean_object* v_reuseFailAlloc_3317_; 
v_reuseFailAlloc_3317_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3317_, 0, v_fst_3298_);
lean_ctor_set(v_reuseFailAlloc_3317_, 1, v_fst_3302_);
lean_ctor_set(v_reuseFailAlloc_3317_, 2, v_fst_3306_);
v___x_3312_ = v_reuseFailAlloc_3317_;
goto v_reusejp_3311_;
}
v_reusejp_3311_:
{
lean_object* v___x_3314_; 
if (v_isShared_3310_ == 0)
{
lean_ctor_set(v___x_3309_, 0, v___x_3312_);
v___x_3314_ = v___x_3309_;
goto v_reusejp_3313_;
}
else
{
lean_object* v_reuseFailAlloc_3316_; 
v_reuseFailAlloc_3316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3316_, 0, v___x_3312_);
lean_ctor_set(v_reuseFailAlloc_3316_, 1, v_snd_3307_);
v___x_3314_ = v_reuseFailAlloc_3316_;
goto v_reusejp_3313_;
}
v_reusejp_3313_:
{
uint8_t v_tag_3315_; 
v_tag_3315_ = 0;
struct lean_results_1 _res = {v___x_3314_, v_tag_3315_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3319_; 
lean_dec(v_fst_3302_);
lean_dec(v_fst_3298_);
lean_del_object(v___x_3294_);
v_tag_3319_ = 1;
struct lean_results_1 _res = {v___y_3304_, v_tag_3319_};
return _res;
}
}
else
{
uint8_t v_tag_3320_; 
lean_dec(v_fst_3298_);
lean_del_object(v___x_3294_);
lean_dec_ref(v_type_3292_);
v_tag_3320_ = 1;
struct lean_results_1 _res = {v___y_3300_, v_tag_3320_};
return _res;
}
}
else
{
uint8_t v_tag_3321_; 
lean_del_object(v___x_3294_);
lean_dec_ref(v_type_3292_);
lean_dec(v_levelParams_3291_);
v_tag_3321_ = 1;
struct lean_results_1 _res = {v___y_3296_, v_tag_3321_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(lean_object* v_x_3323_, lean_object* v_x_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_){
_start:
{
if (!lean_is_scalar(v_x_3323_))
{
lean_object* v_head_3331_; lean_object* v_tail_3332_; lean_object* v___x_3334_; uint8_t v_isShared_3335_; uint8_t v_isSharedCheck_3376_; 
v_head_3331_ = lean_ctor_get(v_x_3323_, 0);
v_tail_3332_ = lean_ctor_get(v_x_3323_, 1);
v_isSharedCheck_3376_ = !lean_is_exclusive(v_x_3323_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_3334_ = v_x_3323_;
v_isShared_3335_ = v_isSharedCheck_3376_;
goto v_resetjp_3333_;
}
else
{
lean_inc(v_tail_3332_);
lean_inc(v_head_3331_);
lean_dec(v_x_3323_);
v___x_3334_ = lean_box(0);
v_isShared_3335_ = v_isSharedCheck_3376_;
goto v_resetjp_3333_;
}
v_resetjp_3333_:
{
lean_object* v_toConstantVal_3336_; lean_object* v_numParams_3337_; lean_object* v_numIndices_3338_; lean_object* v_all_3339_; lean_object* v_ctors_3340_; lean_object* v_numNested_3341_; uint8_t v_isRec_3342_; uint8_t v_isUnsafe_3343_; uint8_t v_isImpredicative_3344_; uint8_t v_isK_3345_; uint8_t v_hasProjections_3346_; uint8_t v_hasEta_3347_; uint8_t v_hasLargeElim_3348_; lean_object* v___x_3350_; uint8_t v_isShared_3351_; uint8_t v_isSharedCheck_3375_; 
v_toConstantVal_3336_ = lean_ctor_get(v_head_3331_, 0);
v_numParams_3337_ = lean_ctor_get(v_head_3331_, 1);
v_numIndices_3338_ = lean_ctor_get(v_head_3331_, 2);
v_all_3339_ = lean_ctor_get(v_head_3331_, 3);
v_ctors_3340_ = lean_ctor_get(v_head_3331_, 4);
v_numNested_3341_ = lean_ctor_get(v_head_3331_, 5);
v_isRec_3342_ = lean_ctor_get_uint8(v_head_3331_, sizeof(void*)*6);
v_isUnsafe_3343_ = lean_ctor_get_uint8(v_head_3331_, sizeof(void*)*6 + 1);
v_isImpredicative_3344_ = lean_ctor_get_uint8(v_head_3331_, sizeof(void*)*6 + 2);
v_isK_3345_ = lean_ctor_get_uint8(v_head_3331_, sizeof(void*)*6 + 3);
v_hasProjections_3346_ = lean_ctor_get_uint8(v_head_3331_, sizeof(void*)*6 + 4);
v_hasEta_3347_ = lean_ctor_get_uint8(v_head_3331_, sizeof(void*)*6 + 5);
v_hasLargeElim_3348_ = lean_ctor_get_uint8(v_head_3331_, sizeof(void*)*6 + 6);
v_isSharedCheck_3375_ = !lean_is_exclusive(v_head_3331_);
if (v_isSharedCheck_3375_ == 0)
{
v___x_3350_ = v_head_3331_;
v_isShared_3351_ = v_isSharedCheck_3375_;
goto v_resetjp_3349_;
}
else
{
lean_inc(v_numNested_3341_);
lean_inc(v_ctors_3340_);
lean_inc(v_all_3339_);
lean_inc(v_numIndices_3338_);
lean_inc(v_numParams_3337_);
lean_inc(v_toConstantVal_3336_);
lean_dec(v_head_3331_);
v___x_3350_ = lean_box(0);
v_isShared_3351_ = v_isSharedCheck_3375_;
goto v_resetjp_3349_;
}
v_resetjp_3349_:
{
lean_object* v___y_3352_; uint8_t v___y_3353_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3336_, v___y_3325_, v___y_3326_);
v___y_3352_ = _res.v0;
v___y_3353_ = _res.v1;
}
if (v___y_3353_ == 0)
{
lean_object* v_fst_3354_; lean_object* v_snd_3355_; lean_object* v___y_3356_; uint8_t v___y_3357_; 
v_fst_3354_ = lean_ctor_get(v___y_3352_, 0);
lean_inc(v_fst_3354_);
v_snd_3355_ = lean_ctor_get(v___y_3352_, 1);
lean_inc(v_snd_3355_);
lean_dec(v___y_3352_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3339_, v___y_3325_, v_snd_3355_);
v___y_3356_ = _res.v0;
v___y_3357_ = _res.v1;
}
if (v___y_3357_ == 0)
{
lean_object* v_fst_3358_; lean_object* v_snd_3359_; lean_object* v___y_3360_; uint8_t v___y_3361_; 
v_fst_3358_ = lean_ctor_get(v___y_3356_, 0);
lean_inc(v_fst_3358_);
v_snd_3359_ = lean_ctor_get(v___y_3356_, 1);
lean_inc(v_snd_3359_);
lean_dec(v___y_3356_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_ctors_3340_, v___y_3325_, v_snd_3359_);
v___y_3360_ = _res.v0;
v___y_3361_ = _res.v1;
}
if (v___y_3361_ == 0)
{
lean_object* v_fst_3362_; lean_object* v_snd_3363_; lean_object* v___x_3365_; 
v_fst_3362_ = lean_ctor_get(v___y_3360_, 0);
lean_inc(v_fst_3362_);
v_snd_3363_ = lean_ctor_get(v___y_3360_, 1);
lean_inc(v_snd_3363_);
lean_dec(v___y_3360_);
if (v_isShared_3351_ == 0)
{
lean_ctor_set(v___x_3350_, 5, v_fst_3358_);
lean_ctor_set(v___x_3350_, 4, v_numParams_3337_);
lean_ctor_set(v___x_3350_, 3, v_numNested_3341_);
lean_ctor_set(v___x_3350_, 1, v_fst_3362_);
lean_ctor_set(v___x_3350_, 0, v_fst_3354_);
v___x_3365_ = v___x_3350_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3371_; 
v_reuseFailAlloc_3371_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_3371_, 0, v_fst_3354_);
lean_ctor_set(v_reuseFailAlloc_3371_, 1, v_fst_3362_);
lean_ctor_set(v_reuseFailAlloc_3371_, 2, v_numIndices_3338_);
lean_ctor_set(v_reuseFailAlloc_3371_, 3, v_numNested_3341_);
lean_ctor_set(v_reuseFailAlloc_3371_, 4, v_numParams_3337_);
lean_ctor_set(v_reuseFailAlloc_3371_, 5, v_fst_3358_);
lean_ctor_set_uint8(v_reuseFailAlloc_3371_, sizeof(void*)*6, v_isRec_3342_);
lean_ctor_set_uint8(v_reuseFailAlloc_3371_, sizeof(void*)*6 + 1, v_isUnsafe_3343_);
lean_ctor_set_uint8(v_reuseFailAlloc_3371_, sizeof(void*)*6 + 2, v_isImpredicative_3344_);
lean_ctor_set_uint8(v_reuseFailAlloc_3371_, sizeof(void*)*6 + 3, v_isK_3345_);
lean_ctor_set_uint8(v_reuseFailAlloc_3371_, sizeof(void*)*6 + 4, v_hasProjections_3346_);
lean_ctor_set_uint8(v_reuseFailAlloc_3371_, sizeof(void*)*6 + 5, v_hasEta_3347_);
lean_ctor_set_uint8(v_reuseFailAlloc_3371_, sizeof(void*)*6 + 6, v_hasLargeElim_3348_);
v___x_3365_ = v_reuseFailAlloc_3371_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
lean_object* v___x_3367_; 
if (v_isShared_3335_ == 0)
{
lean_ctor_set(v___x_3334_, 1, v_x_3324_);
lean_ctor_set(v___x_3334_, 0, v___x_3365_);
v___x_3367_ = v___x_3334_;
goto v_reusejp_3366_;
}
else
{
lean_object* v_reuseFailAlloc_3370_; 
v_reuseFailAlloc_3370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3370_, 0, v___x_3365_);
lean_ctor_set(v_reuseFailAlloc_3370_, 1, v_x_3324_);
v___x_3367_ = v_reuseFailAlloc_3370_;
goto v_reusejp_3366_;
}
v_reusejp_3366_:
{
v_x_3323_ = v_tail_3332_;
v_x_3324_ = v___x_3367_;
v___y_3326_ = v_snd_3363_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3372_; 
lean_dec(v_fst_3358_);
lean_dec(v_fst_3354_);
lean_del_object(v___x_3350_);
lean_dec(v_numNested_3341_);
lean_dec(v_numIndices_3338_);
lean_dec(v_numParams_3337_);
lean_del_object(v___x_3334_);
lean_dec(v_tail_3332_);
lean_dec(v_x_3324_);
v_tag_3372_ = 1;
struct lean_results_1 _res = {v___y_3360_, v_tag_3372_};
return _res;
}
}
else
{
uint8_t v_tag_3373_; 
lean_dec(v_fst_3354_);
lean_del_object(v___x_3350_);
lean_dec(v_numNested_3341_);
lean_dec(v_ctors_3340_);
lean_dec(v_numIndices_3338_);
lean_dec(v_numParams_3337_);
lean_del_object(v___x_3334_);
lean_dec(v_tail_3332_);
lean_dec(v_x_3324_);
v_tag_3373_ = 1;
struct lean_results_1 _res = {v___y_3356_, v_tag_3373_};
return _res;
}
}
else
{
uint8_t v_tag_3374_; 
lean_del_object(v___x_3350_);
lean_dec(v_numNested_3341_);
lean_dec(v_ctors_3340_);
lean_dec(v_all_3339_);
lean_dec(v_numIndices_3338_);
lean_dec(v_numParams_3337_);
lean_del_object(v___x_3334_);
lean_dec(v_tail_3332_);
lean_dec(v_x_3324_);
v_tag_3374_ = 1;
struct lean_results_1 _res = {v___y_3352_, v_tag_3374_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3328_; lean_object* v___x_3329_; uint8_t v_tag_3330_; 
v___x_3328_ = l_List_reverse___redArg(v_x_3324_);
v___x_3329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3328_);
lean_ctor_set(v___x_3329_, 1, v___y_3326_);
v_tag_3330_ = 0;
struct lean_results_1 _res = {v___x_3329_, v_tag_3330_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(lean_object* v_x_3377_, lean_object* v_x_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_){
_start:
{
if (!lean_is_scalar(v_x_3377_))
{
lean_object* v_head_3385_; lean_object* v_tail_3386_; lean_object* v___x_3388_; uint8_t v_isShared_3389_; uint8_t v_isSharedCheck_3418_; 
v_head_3385_ = lean_ctor_get(v_x_3377_, 0);
v_tail_3386_ = lean_ctor_get(v_x_3377_, 1);
v_isSharedCheck_3418_ = !lean_is_exclusive(v_x_3377_);
if (v_isSharedCheck_3418_ == 0)
{
v___x_3388_ = v_x_3377_;
v_isShared_3389_ = v_isSharedCheck_3418_;
goto v_resetjp_3387_;
}
else
{
lean_inc(v_tail_3386_);
lean_inc(v_head_3385_);
lean_dec(v_x_3377_);
v___x_3388_ = lean_box(0);
v_isShared_3389_ = v_isSharedCheck_3418_;
goto v_resetjp_3387_;
}
v_resetjp_3387_:
{
lean_object* v_toConstantVal_3390_; lean_object* v_induct_3391_; lean_object* v_cidx_3392_; lean_object* v_numParams_3393_; lean_object* v_numFields_3394_; uint8_t v_isUnsafe_3395_; lean_object* v___x_3397_; uint8_t v_isShared_3398_; uint8_t v_isSharedCheck_3417_; 
v_toConstantVal_3390_ = lean_ctor_get(v_head_3385_, 0);
v_induct_3391_ = lean_ctor_get(v_head_3385_, 1);
v_cidx_3392_ = lean_ctor_get(v_head_3385_, 2);
v_numParams_3393_ = lean_ctor_get(v_head_3385_, 3);
v_numFields_3394_ = lean_ctor_get(v_head_3385_, 4);
v_isUnsafe_3395_ = lean_ctor_get_uint8(v_head_3385_, sizeof(void*)*5);
v_isSharedCheck_3417_ = !lean_is_exclusive(v_head_3385_);
if (v_isSharedCheck_3417_ == 0)
{
v___x_3397_ = v_head_3385_;
v_isShared_3398_ = v_isSharedCheck_3417_;
goto v_resetjp_3396_;
}
else
{
lean_inc(v_numFields_3394_);
lean_inc(v_numParams_3393_);
lean_inc(v_cidx_3392_);
lean_inc(v_induct_3391_);
lean_inc(v_toConstantVal_3390_);
lean_dec(v_head_3385_);
v___x_3397_ = lean_box(0);
v_isShared_3398_ = v_isSharedCheck_3417_;
goto v_resetjp_3396_;
}
v_resetjp_3396_:
{
lean_object* v___y_3399_; uint8_t v___y_3400_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3390_, v___y_3379_, v___y_3380_);
v___y_3399_ = _res.v0;
v___y_3400_ = _res.v1;
}
if (v___y_3400_ == 0)
{
lean_object* v_fst_3401_; lean_object* v_snd_3402_; lean_object* v___y_3403_; uint8_t v___y_3404_; 
v_fst_3401_ = lean_ctor_get(v___y_3399_, 0);
lean_inc(v_fst_3401_);
v_snd_3402_ = lean_ctor_get(v___y_3399_, 1);
lean_inc(v_snd_3402_);
lean_dec(v___y_3399_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_induct_3391_, v___y_3379_, v_snd_3402_);
v___y_3403_ = _res.v0;
v___y_3404_ = _res.v1;
}
if (v___y_3404_ == 0)
{
lean_object* v_fst_3405_; lean_object* v_snd_3406_; lean_object* v___x_3408_; 
v_fst_3405_ = lean_ctor_get(v___y_3403_, 0);
lean_inc(v_fst_3405_);
v_snd_3406_ = lean_ctor_get(v___y_3403_, 1);
lean_inc(v_snd_3406_);
lean_dec(v___y_3403_);
if (v_isShared_3398_ == 0)
{
lean_ctor_set(v___x_3397_, 4, v_fst_3405_);
lean_ctor_set(v___x_3397_, 3, v_cidx_3392_);
lean_ctor_set(v___x_3397_, 2, v_numParams_3393_);
lean_ctor_set(v___x_3397_, 1, v_numFields_3394_);
lean_ctor_set(v___x_3397_, 0, v_fst_3401_);
v___x_3408_ = v___x_3397_;
goto v_reusejp_3407_;
}
else
{
lean_object* v_reuseFailAlloc_3414_; 
v_reuseFailAlloc_3414_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3414_, 0, v_fst_3401_);
lean_ctor_set(v_reuseFailAlloc_3414_, 1, v_numFields_3394_);
lean_ctor_set(v_reuseFailAlloc_3414_, 2, v_numParams_3393_);
lean_ctor_set(v_reuseFailAlloc_3414_, 3, v_cidx_3392_);
lean_ctor_set(v_reuseFailAlloc_3414_, 4, v_fst_3405_);
lean_ctor_set_uint8(v_reuseFailAlloc_3414_, sizeof(void*)*5, v_isUnsafe_3395_);
v___x_3408_ = v_reuseFailAlloc_3414_;
goto v_reusejp_3407_;
}
v_reusejp_3407_:
{
lean_object* v___x_3410_; 
if (v_isShared_3389_ == 0)
{
lean_ctor_set(v___x_3388_, 1, v_x_3378_);
lean_ctor_set(v___x_3388_, 0, v___x_3408_);
v___x_3410_ = v___x_3388_;
goto v_reusejp_3409_;
}
else
{
lean_object* v_reuseFailAlloc_3413_; 
v_reuseFailAlloc_3413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3413_, 0, v___x_3408_);
lean_ctor_set(v_reuseFailAlloc_3413_, 1, v_x_3378_);
v___x_3410_ = v_reuseFailAlloc_3413_;
goto v_reusejp_3409_;
}
v_reusejp_3409_:
{
v_x_3377_ = v_tail_3386_;
v_x_3378_ = v___x_3410_;
v___y_3380_ = v_snd_3406_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3415_; 
lean_dec(v_fst_3401_);
lean_del_object(v___x_3397_);
lean_dec(v_numFields_3394_);
lean_dec(v_numParams_3393_);
lean_dec(v_cidx_3392_);
lean_del_object(v___x_3388_);
lean_dec(v_tail_3386_);
lean_dec(v_x_3378_);
v_tag_3415_ = 1;
struct lean_results_1 _res = {v___y_3403_, v_tag_3415_};
return _res;
}
}
else
{
uint8_t v_tag_3416_; 
lean_del_object(v___x_3397_);
lean_dec(v_numFields_3394_);
lean_dec(v_numParams_3393_);
lean_dec(v_cidx_3392_);
lean_dec(v_induct_3391_);
lean_del_object(v___x_3388_);
lean_dec(v_tail_3386_);
lean_dec(v_x_3378_);
v_tag_3416_ = 1;
struct lean_results_1 _res = {v___y_3399_, v_tag_3416_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3382_; lean_object* v___x_3383_; uint8_t v_tag_3384_; 
v___x_3382_ = l_List_reverse___redArg(v_x_3378_);
v___x_3383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3383_, 0, v___x_3382_);
lean_ctor_set(v___x_3383_, 1, v___y_3380_);
v_tag_3384_ = 0;
struct lean_results_1 _res = {v___x_3383_, v_tag_3384_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(lean_object* v_rule_3419_, lean_object* v_a_3420_, lean_object* v_a_3421_){
_start:
{
lean_object* v_ctor_3423_; lean_object* v_nfields_3424_; lean_object* v_rhs_3425_; lean_object* v___x_3427_; uint8_t v_isShared_3428_; uint8_t v_isSharedCheck_3450_; 
v_ctor_3423_ = lean_ctor_get(v_rule_3419_, 0);
v_nfields_3424_ = lean_ctor_get(v_rule_3419_, 1);
v_rhs_3425_ = lean_ctor_get(v_rule_3419_, 2);
v_isSharedCheck_3450_ = !lean_is_exclusive(v_rule_3419_);
if (v_isSharedCheck_3450_ == 0)
{
v___x_3427_ = v_rule_3419_;
v_isShared_3428_ = v_isSharedCheck_3450_;
goto v_resetjp_3426_;
}
else
{
lean_inc(v_rhs_3425_);
lean_inc(v_nfields_3424_);
lean_inc(v_ctor_3423_);
lean_dec(v_rule_3419_);
v___x_3427_ = lean_box(0);
v_isShared_3428_ = v_isSharedCheck_3450_;
goto v_resetjp_3426_;
}
v_resetjp_3426_:
{
lean_object* v___y_3429_; uint8_t v___y_3430_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_ctor_3423_, v_a_3420_, v_a_3421_);
v___y_3429_ = _res.v0;
v___y_3430_ = _res.v1;
}
if (v___y_3430_ == 0)
{
lean_object* v_fst_3431_; lean_object* v_snd_3432_; lean_object* v___y_3433_; uint8_t v___y_3434_; 
v_fst_3431_ = lean_ctor_get(v___y_3429_, 0);
lean_inc(v_fst_3431_);
v_snd_3432_ = lean_ctor_get(v___y_3429_, 1);
lean_inc(v_snd_3432_);
lean_dec(v___y_3429_);
{
struct lean_results_1 _res = l_LeanExport_dumpExpr(v_rhs_3425_, v_a_3420_, v_snd_3432_);
v___y_3433_ = _res.v0;
v___y_3434_ = _res.v1;
}
if (v___y_3434_ == 0)
{
lean_object* v_fst_3435_; lean_object* v_snd_3436_; lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3447_; 
v_fst_3435_ = lean_ctor_get(v___y_3433_, 0);
v_snd_3436_ = lean_ctor_get(v___y_3433_, 1);
v_isSharedCheck_3447_ = !lean_is_exclusive(v___y_3433_);
if (v_isSharedCheck_3447_ == 0)
{
v___x_3438_ = v___y_3433_;
v_isShared_3439_ = v_isSharedCheck_3447_;
goto v_resetjp_3437_;
}
else
{
lean_inc(v_snd_3436_);
lean_inc(v_fst_3435_);
lean_dec(v___y_3433_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3447_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
lean_object* v___x_3441_; 
if (v_isShared_3428_ == 0)
{
lean_ctor_set(v___x_3427_, 2, v_fst_3435_);
lean_ctor_set(v___x_3427_, 0, v_fst_3431_);
v___x_3441_ = v___x_3427_;
goto v_reusejp_3440_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v_fst_3431_);
lean_ctor_set(v_reuseFailAlloc_3446_, 1, v_nfields_3424_);
lean_ctor_set(v_reuseFailAlloc_3446_, 2, v_fst_3435_);
v___x_3441_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3440_;
}
v_reusejp_3440_:
{
lean_object* v___x_3443_; 
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 0, v___x_3441_);
v___x_3443_ = v___x_3438_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3445_; 
v_reuseFailAlloc_3445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3445_, 0, v___x_3441_);
lean_ctor_set(v_reuseFailAlloc_3445_, 1, v_snd_3436_);
v___x_3443_ = v_reuseFailAlloc_3445_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
uint8_t v_tag_3444_; 
v_tag_3444_ = 0;
struct lean_results_1 _res = {v___x_3443_, v_tag_3444_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3448_; 
lean_dec(v_fst_3431_);
lean_del_object(v___x_3427_);
lean_dec(v_nfields_3424_);
v_tag_3448_ = 1;
struct lean_results_1 _res = {v___y_3433_, v_tag_3448_};
return _res;
}
}
else
{
uint8_t v_tag_3449_; 
lean_del_object(v___x_3427_);
lean_dec_ref(v_rhs_3425_);
lean_dec(v_nfields_3424_);
v_tag_3449_ = 1;
struct lean_results_1 _res = {v___y_3429_, v_tag_3449_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(lean_object* v_x_3451_, lean_object* v_x_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_){
_start:
{
if (!lean_is_scalar(v_x_3451_))
{
lean_object* v_head_3459_; lean_object* v_tail_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3474_; 
v_head_3459_ = lean_ctor_get(v_x_3451_, 0);
v_tail_3460_ = lean_ctor_get(v_x_3451_, 1);
v_isSharedCheck_3474_ = !lean_is_exclusive(v_x_3451_);
if (v_isSharedCheck_3474_ == 0)
{
v___x_3462_ = v_x_3451_;
v_isShared_3463_ = v_isSharedCheck_3474_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_tail_3460_);
lean_inc(v_head_3459_);
lean_dec(v_x_3451_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3474_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___y_3464_; uint8_t v___y_3465_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_head_3459_, v___y_3453_, v___y_3454_);
v___y_3464_ = _res.v0;
v___y_3465_ = _res.v1;
}
if (v___y_3465_ == 0)
{
lean_object* v_fst_3466_; lean_object* v_snd_3467_; lean_object* v___x_3469_; 
v_fst_3466_ = lean_ctor_get(v___y_3464_, 0);
lean_inc(v_fst_3466_);
v_snd_3467_ = lean_ctor_get(v___y_3464_, 1);
lean_inc(v_snd_3467_);
lean_dec(v___y_3464_);
if (v_isShared_3463_ == 0)
{
lean_ctor_set(v___x_3462_, 1, v_x_3452_);
lean_ctor_set(v___x_3462_, 0, v_fst_3466_);
v___x_3469_ = v___x_3462_;
goto v_reusejp_3468_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v_fst_3466_);
lean_ctor_set(v_reuseFailAlloc_3472_, 1, v_x_3452_);
v___x_3469_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3468_;
}
v_reusejp_3468_:
{
v_x_3451_ = v_tail_3460_;
v_x_3452_ = v___x_3469_;
v___y_3454_ = v_snd_3467_;
goto _start;
}
}
else
{
uint8_t v_tag_3473_; 
lean_del_object(v___x_3462_);
lean_dec(v_tail_3460_);
lean_dec(v_x_3452_);
v_tag_3473_ = 1;
struct lean_results_1 _res = {v___y_3464_, v_tag_3473_};
return _res;
}
}
}
else
{
lean_object* v___x_3456_; lean_object* v___x_3457_; uint8_t v_tag_3458_; 
v___x_3456_ = l_List_reverse___redArg(v_x_3452_);
v___x_3457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3457_, 0, v___x_3456_);
lean_ctor_set(v___x_3457_, 1, v___y_3454_);
v_tag_3458_ = 0;
struct lean_results_1 _res = {v___x_3457_, v_tag_3458_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(lean_object* v_x_3475_, lean_object* v_x_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_){
_start:
{
if (!lean_is_scalar(v_x_3475_))
{
lean_object* v_head_3483_; lean_object* v_tail_3484_; lean_object* v___x_3486_; uint8_t v_isShared_3487_; uint8_t v_isSharedCheck_3525_; 
v_head_3483_ = lean_ctor_get(v_x_3475_, 0);
v_tail_3484_ = lean_ctor_get(v_x_3475_, 1);
v_isSharedCheck_3525_ = !lean_is_exclusive(v_x_3475_);
if (v_isSharedCheck_3525_ == 0)
{
v___x_3486_ = v_x_3475_;
v_isShared_3487_ = v_isSharedCheck_3525_;
goto v_resetjp_3485_;
}
else
{
lean_inc(v_tail_3484_);
lean_inc(v_head_3483_);
lean_dec(v_x_3475_);
v___x_3486_ = lean_box(0);
v_isShared_3487_ = v_isSharedCheck_3525_;
goto v_resetjp_3485_;
}
v_resetjp_3485_:
{
lean_object* v_toConstantVal_3488_; lean_object* v_all_3489_; lean_object* v_numParams_3490_; lean_object* v_numIndices_3491_; lean_object* v_numMotives_3492_; lean_object* v_numMinors_3493_; lean_object* v_rules_3494_; uint8_t v_k_3495_; uint8_t v_isUnsafe_3496_; lean_object* v___x_3498_; uint8_t v_isShared_3499_; uint8_t v_isSharedCheck_3524_; 
v_toConstantVal_3488_ = lean_ctor_get(v_head_3483_, 0);
v_all_3489_ = lean_ctor_get(v_head_3483_, 1);
v_numParams_3490_ = lean_ctor_get(v_head_3483_, 2);
v_numIndices_3491_ = lean_ctor_get(v_head_3483_, 3);
v_numMotives_3492_ = lean_ctor_get(v_head_3483_, 4);
v_numMinors_3493_ = lean_ctor_get(v_head_3483_, 5);
v_rules_3494_ = lean_ctor_get(v_head_3483_, 6);
v_k_3495_ = lean_ctor_get_uint8(v_head_3483_, sizeof(void*)*7);
v_isUnsafe_3496_ = lean_ctor_get_uint8(v_head_3483_, sizeof(void*)*7 + 1);
v_isSharedCheck_3524_ = !lean_is_exclusive(v_head_3483_);
if (v_isSharedCheck_3524_ == 0)
{
v___x_3498_ = v_head_3483_;
v_isShared_3499_ = v_isSharedCheck_3524_;
goto v_resetjp_3497_;
}
else
{
lean_inc(v_rules_3494_);
lean_inc(v_numMinors_3493_);
lean_inc(v_numMotives_3492_);
lean_inc(v_numIndices_3491_);
lean_inc(v_numParams_3490_);
lean_inc(v_all_3489_);
lean_inc(v_toConstantVal_3488_);
lean_dec(v_head_3483_);
v___x_3498_ = lean_box(0);
v_isShared_3499_ = v_isSharedCheck_3524_;
goto v_resetjp_3497_;
}
v_resetjp_3497_:
{
lean_object* v___y_3500_; uint8_t v___y_3501_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3488_, v___y_3477_, v___y_3478_);
v___y_3500_ = _res.v0;
v___y_3501_ = _res.v1;
}
if (v___y_3501_ == 0)
{
lean_object* v_fst_3502_; lean_object* v_snd_3503_; lean_object* v___y_3504_; uint8_t v___y_3505_; 
v_fst_3502_ = lean_ctor_get(v___y_3500_, 0);
lean_inc(v_fst_3502_);
v_snd_3503_ = lean_ctor_get(v___y_3500_, 1);
lean_inc(v_snd_3503_);
lean_dec(v___y_3500_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3489_, v___y_3477_, v_snd_3503_);
v___y_3504_ = _res.v0;
v___y_3505_ = _res.v1;
}
if (v___y_3505_ == 0)
{
lean_object* v_fst_3506_; lean_object* v_snd_3507_; lean_object* v___x_3508_; lean_object* v___y_3509_; uint8_t v___y_3510_; 
v_fst_3506_ = lean_ctor_get(v___y_3504_, 0);
lean_inc(v_fst_3506_);
v_snd_3507_ = lean_ctor_get(v___y_3504_, 1);
lean_inc(v_snd_3507_);
lean_dec(v___y_3504_);
v___x_3508_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_rules_3494_, v___x_3508_, v___y_3477_, v_snd_3507_);
v___y_3509_ = _res.v0;
v___y_3510_ = _res.v1;
}
if (v___y_3510_ == 0)
{
lean_object* v_fst_3511_; lean_object* v_snd_3512_; lean_object* v___x_3514_; 
v_fst_3511_ = lean_ctor_get(v___y_3509_, 0);
lean_inc(v_fst_3511_);
v_snd_3512_ = lean_ctor_get(v___y_3509_, 1);
lean_inc(v_snd_3512_);
lean_dec(v___y_3509_);
if (v_isShared_3499_ == 0)
{
lean_ctor_set(v___x_3498_, 6, v_fst_3506_);
lean_ctor_set(v___x_3498_, 5, v_fst_3511_);
lean_ctor_set(v___x_3498_, 4, v_numParams_3490_);
lean_ctor_set(v___x_3498_, 3, v_numMotives_3492_);
lean_ctor_set(v___x_3498_, 2, v_numMinors_3493_);
lean_ctor_set(v___x_3498_, 1, v_numIndices_3491_);
lean_ctor_set(v___x_3498_, 0, v_fst_3502_);
v___x_3514_ = v___x_3498_;
goto v_reusejp_3513_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v_fst_3502_);
lean_ctor_set(v_reuseFailAlloc_3520_, 1, v_numIndices_3491_);
lean_ctor_set(v_reuseFailAlloc_3520_, 2, v_numMinors_3493_);
lean_ctor_set(v_reuseFailAlloc_3520_, 3, v_numMotives_3492_);
lean_ctor_set(v_reuseFailAlloc_3520_, 4, v_numParams_3490_);
lean_ctor_set(v_reuseFailAlloc_3520_, 5, v_fst_3511_);
lean_ctor_set(v_reuseFailAlloc_3520_, 6, v_fst_3506_);
v___x_3514_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3513_;
}
v_reusejp_3513_:
{
lean_object* v___x_3516_; 
lean_ctor_set_uint8(v___x_3514_, sizeof(void*)*7, v_isUnsafe_3496_);
lean_ctor_set_uint8(v___x_3514_, sizeof(void*)*7 + 1, v_k_3495_);
if (v_isShared_3487_ == 0)
{
lean_ctor_set(v___x_3486_, 1, v_x_3476_);
lean_ctor_set(v___x_3486_, 0, v___x_3514_);
v___x_3516_ = v___x_3486_;
goto v_reusejp_3515_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v___x_3514_);
lean_ctor_set(v_reuseFailAlloc_3519_, 1, v_x_3476_);
v___x_3516_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3515_;
}
v_reusejp_3515_:
{
v_x_3475_ = v_tail_3484_;
v_x_3476_ = v___x_3516_;
v___y_3478_ = v_snd_3512_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3521_; 
lean_dec(v_fst_3506_);
lean_dec(v_fst_3502_);
lean_del_object(v___x_3498_);
lean_dec(v_numMinors_3493_);
lean_dec(v_numMotives_3492_);
lean_dec(v_numIndices_3491_);
lean_dec(v_numParams_3490_);
lean_del_object(v___x_3486_);
lean_dec(v_tail_3484_);
lean_dec(v_x_3476_);
v_tag_3521_ = 1;
struct lean_results_1 _res = {v___y_3509_, v_tag_3521_};
return _res;
}
}
else
{
uint8_t v_tag_3522_; 
lean_dec(v_fst_3502_);
lean_del_object(v___x_3498_);
lean_dec(v_rules_3494_);
lean_dec(v_numMinors_3493_);
lean_dec(v_numMotives_3492_);
lean_dec(v_numIndices_3491_);
lean_dec(v_numParams_3490_);
lean_del_object(v___x_3486_);
lean_dec(v_tail_3484_);
lean_dec(v_x_3476_);
v_tag_3522_ = 1;
struct lean_results_1 _res = {v___y_3504_, v_tag_3522_};
return _res;
}
}
else
{
uint8_t v_tag_3523_; 
lean_del_object(v___x_3498_);
lean_dec(v_rules_3494_);
lean_dec(v_numMinors_3493_);
lean_dec(v_numMotives_3492_);
lean_dec(v_numIndices_3491_);
lean_dec(v_numParams_3490_);
lean_dec(v_all_3489_);
lean_del_object(v___x_3486_);
lean_dec(v_tail_3484_);
lean_dec(v_x_3476_);
v_tag_3523_ = 1;
struct lean_results_1 _res = {v___y_3500_, v_tag_3523_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3480_; lean_object* v___x_3481_; uint8_t v_tag_3482_; 
v___x_3480_ = l_List_reverse___redArg(v_x_3476_);
v___x_3481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3481_, 0, v___x_3480_);
lean_ctor_set(v___x_3481_, 1, v___y_3478_);
v_tag_3482_ = 0;
struct lean_results_1 _res = {v___x_3481_, v_tag_3482_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(uint8_t v___x_3564_, lean_object* v_as_x27_3565_, lean_object* v_b_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_){
_start:
{
if (!lean_is_scalar(v_as_x27_3565_))
{
lean_object* v_head_3572_; lean_object* v_tail_3573_; lean_object* v_env_3574_; lean_object* v___y_3576_; lean_object* v___x_3589_; 
lean_dec_ref(v_b_3566_);
v_head_3572_ = lean_ctor_get(v_as_x27_3565_, 0);
v_tail_3573_ = lean_ctor_get(v_as_x27_3565_, 1);
v_env_3574_ = lean_ctor_get(v___y_3567_, 0);
v___x_3589_ = l_Lean_Environment_find_x3f(v_env_3574_, v_head_3572_, v___x_3564_);
if (lean_obj_tag(v___x_3589_) == 1)
{
lean_object* v_val_3590_; 
v_val_3590_ = lean_ctor_get(v___x_3589_, 0);
lean_inc(v_val_3590_);
lean_dec_ref_known(v___x_3589_, 1);
if (lean_obj_tag(v_val_3590_) == 4)
{
lean_object* v_val_3591_; lean_object* v_visitedNames_3592_; lean_object* v_visitedLevels_3593_; lean_object* v_visitedExprs_3594_; lean_object* v_visitedConstants_3595_; lean_object* v_noMDataExprs_3596_; uint8_t v_exportMData_3597_; uint8_t v_exportUnsafe_3598_; uint8_t v_ignoreMissing_3599_; lean_object* v_recursorMap_3600_; lean_object* v___x_3602_; uint8_t v_isShared_3603_; uint8_t v_isSharedCheck_3630_; 
v_val_3591_ = lean_ctor_get(v_val_3590_, 0);
lean_inc_ref(v_val_3591_);
lean_dec_ref_known(v_val_3590_, 1);
v_visitedNames_3592_ = lean_ctor_get(v___y_3568_, 0);
v_visitedLevels_3593_ = lean_ctor_get(v___y_3568_, 1);
v_visitedExprs_3594_ = lean_ctor_get(v___y_3568_, 2);
v_visitedConstants_3595_ = lean_ctor_get(v___y_3568_, 3);
v_noMDataExprs_3596_ = lean_ctor_get(v___y_3568_, 4);
v_exportMData_3597_ = lean_ctor_get_uint8(v___y_3568_, sizeof(void*)*6);
v_exportUnsafe_3598_ = lean_ctor_get_uint8(v___y_3568_, sizeof(void*)*6 + 1);
v_ignoreMissing_3599_ = lean_ctor_get_uint8(v___y_3568_, sizeof(void*)*6 + 2);
v_recursorMap_3600_ = lean_ctor_get(v___y_3568_, 5);
v_isSharedCheck_3630_ = !lean_is_exclusive(v___y_3568_);
if (v_isSharedCheck_3630_ == 0)
{
v___x_3602_ = v___y_3568_;
v_isShared_3603_ = v_isSharedCheck_3630_;
goto v_resetjp_3601_;
}
else
{
lean_inc(v_recursorMap_3600_);
lean_inc(v_noMDataExprs_3596_);
lean_inc(v_visitedConstants_3595_);
lean_inc(v_visitedExprs_3594_);
lean_inc(v_visitedLevels_3593_);
lean_inc(v_visitedNames_3592_);
lean_dec(v___y_3568_);
v___x_3602_ = lean_box(0);
v_isShared_3603_ = v_isSharedCheck_3630_;
goto v_resetjp_3601_;
}
v_resetjp_3601_:
{
lean_object* v_toConstantVal_3604_; uint8_t v_kind_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3609_; 
v_toConstantVal_3604_ = lean_ctor_get(v_val_3591_, 0);
lean_inc_ref(v_toConstantVal_3604_);
v_kind_3605_ = lean_ctor_get_uint8(v_val_3591_, sizeof(void*)*1);
lean_dec_ref(v_val_3591_);
v___x_3606_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4));
lean_inc(v_head_3572_);
v___x_3607_ = l_Lean_NameHashSet_insert(v_visitedConstants_3595_, v_head_3572_);
if (v_isShared_3603_ == 0)
{
lean_ctor_set(v___x_3602_, 3, v___x_3607_);
v___x_3609_ = v___x_3602_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3629_; 
v_reuseFailAlloc_3629_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3629_, 0, v_visitedNames_3592_);
lean_ctor_set(v_reuseFailAlloc_3629_, 1, v_visitedLevels_3593_);
lean_ctor_set(v_reuseFailAlloc_3629_, 2, v_visitedExprs_3594_);
lean_ctor_set(v_reuseFailAlloc_3629_, 3, v___x_3607_);
lean_ctor_set(v_reuseFailAlloc_3629_, 4, v_noMDataExprs_3596_);
lean_ctor_set(v_reuseFailAlloc_3629_, 5, v_recursorMap_3600_);
lean_ctor_set_uint8(v_reuseFailAlloc_3629_, sizeof(void*)*6, v_exportMData_3597_);
lean_ctor_set_uint8(v_reuseFailAlloc_3629_, sizeof(void*)*6 + 1, v_exportUnsafe_3598_);
lean_ctor_set_uint8(v_reuseFailAlloc_3629_, sizeof(void*)*6 + 2, v_ignoreMissing_3599_);
v___x_3609_ = v_reuseFailAlloc_3629_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
lean_object* v___y_3610_; uint8_t v___y_3611_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3604_, v___y_3567_, v___x_3609_);
v___y_3610_ = _res.v0;
v___y_3611_ = _res.v1;
}
if (v___y_3611_ == 0)
{
lean_object* v_fst_3612_; lean_object* v_snd_3613_; lean_object* v___x_3615_; uint8_t v_isShared_3616_; uint8_t v_isSharedCheck_3627_; 
v_fst_3612_ = lean_ctor_get(v___y_3610_, 0);
v_snd_3613_ = lean_ctor_get(v___y_3610_, 1);
v_isSharedCheck_3627_ = !lean_is_exclusive(v___y_3610_);
if (v_isSharedCheck_3627_ == 0)
{
v___x_3615_ = v___y_3610_;
v_isShared_3616_ = v_isSharedCheck_3627_;
goto v_resetjp_3614_;
}
else
{
lean_inc(v_snd_3613_);
lean_inc(v_fst_3612_);
lean_dec(v___y_3610_);
v___x_3615_ = lean_box(0);
v_isShared_3616_ = v_isSharedCheck_3627_;
goto v_resetjp_3614_;
}
v_resetjp_3614_:
{
lean_object* v___x_3617_; lean_object* v___x_3619_; 
v___x_3617_ = l___private_LeanExport_Basic_0__Lean_QuotKind_spelling(v_kind_3605_);
if (v_isShared_3616_ == 0)
{
lean_ctor_set_tag(v___x_3615_, 4);
lean_ctor_set(v___x_3615_, 1, v___x_3617_);
v___x_3619_ = v___x_3615_;
goto v_reusejp_3618_;
}
else
{
lean_object* v_reuseFailAlloc_3626_; 
v_reuseFailAlloc_3626_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3626_, 0, v_fst_3612_);
lean_ctor_set(v_reuseFailAlloc_3626_, 1, v___x_3617_);
v___x_3619_ = v_reuseFailAlloc_3626_;
goto v_reusejp_3618_;
}
v_reusejp_3618_:
{
lean_object* v___y_3620_; uint8_t v___y_3621_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3619_, v___y_3567_, v_snd_3613_);
v___y_3620_ = _res.v0;
v___y_3621_ = _res.v1;
}
if (v___y_3621_ == 0)
{
lean_object* v_snd_3622_; 
v_snd_3622_ = lean_ctor_get(v___y_3620_, 1);
lean_inc(v_snd_3622_);
lean_dec(v___y_3620_);
v_as_x27_3565_ = v_tail_3573_;
v_b_3566_ = v___x_3606_;
v___y_3568_ = v_snd_3622_;
goto _start;
}
else
{
uint8_t v_tag_3625_; 
v_tag_3625_ = 1;
struct lean_results_1 _res = {v___y_3620_, v_tag_3625_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3628_; 
v_tag_3628_ = 1;
struct lean_results_1 _res = {v___y_3610_, v_tag_3628_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_3590_);
v___y_3576_ = v___y_3568_;
goto v___jp_3575_;
}
}
else
{
lean_dec(v___x_3589_);
v___y_3576_ = v___y_3568_;
goto v___jp_3575_;
}
v___jp_3575_:
{
uint8_t v_ignoreMissing_3577_; 
v_ignoreMissing_3577_ = lean_ctor_get_uint8(v___y_3576_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_3577_ == 0)
{
lean_object* v___x_3578_; uint8_t v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; uint8_t v_tag_3585_; 
lean_dec_ref(v___y_3576_);
v___x_3578_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
v___x_3579_ = 1;
lean_inc(v_head_3572_);
v___x_3580_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_head_3572_, v___x_3579_);
v___x_3581_ = lean_string_append(v___x_3578_, v___x_3580_);
lean_dec_ref(v___x_3580_);
v___x_3582_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_3583_ = lean_string_append(v___x_3581_, v___x_3582_);
v___x_3584_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_3584_, 0, v___x_3583_);
v_tag_3585_ = 1;
struct lean_results_1 _res = {v___x_3584_, v_tag_3585_};
return _res;
}
else
{
lean_object* v___x_3586_; lean_object* v___x_3587_; uint8_t v_tag_3588_; 
v___x_3586_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3));
v___x_3587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3587_, 0, v___x_3586_);
lean_ctor_set(v___x_3587_, 1, v___y_3576_);
v_tag_3588_ = 0;
struct lean_results_1 _res = {v___x_3587_, v_tag_3588_};
return _res;
}
}
}
else
{
lean_object* v___x_3570_; uint8_t v_tag_3571_; 
v___x_3570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3570_, 0, v_b_3566_);
lean_ctor_set(v___x_3570_, 1, v___y_3568_);
v_tag_3571_ = 0;
struct lean_results_1 _res = {v___x_3570_, v_tag_3571_};
return _res;
}
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__13(void){
_start:
{
lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3633_ = l_Lean_NameSet_empty;
v___x_3634_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_3635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3635_, 0, v___x_3634_);
lean_ctor_set(v___x_3635_, 1, v___x_3633_);
return v___x_3635_;
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__14(void){
_start:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; 
v___x_3636_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__13, &l_LeanExport_dumpConstant___closed__13_once, _init_l_LeanExport_dumpConstant___closed__13);
v___x_3637_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_3638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3638_, 0, v___x_3637_);
lean_ctor_set(v___x_3638_, 1, v___x_3636_);
return v___x_3638_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3641_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__1));
v___x_3642_ = lean_unsigned_to_nat(11u);
v___x_3643_ = lean_unsigned_to_nat(317u);
v___x_3644_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_3645_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3646_ = l_mkPanicMessageWithDecl(v___x_3645_, v___x_3644_, v___x_3643_, v___x_3642_, v___x_3641_);
return v___x_3646_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3648_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3));
v___x_3649_ = lean_unsigned_to_nat(6u);
v___x_3650_ = lean_unsigned_to_nat(305u);
v___x_3651_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_3652_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3653_ = l_mkPanicMessageWithDecl(v___x_3652_, v___x_3651_, v___x_3650_, v___x_3649_, v___x_3648_);
return v___x_3653_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(uint8_t v___x_3654_, lean_object* v_val_3655_, lean_object* v_as_x27_3656_, lean_object* v_b_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_){
_start:
{
if (!lean_is_scalar(v_as_x27_3656_))
{
lean_object* v_head_3663_; lean_object* v_tail_3664_; lean_object* v___y_3666_; lean_object* v_snd_3686_; lean_object* v_fst_3687_; lean_object* v_fst_3688_; lean_object* v_snd_3689_; lean_object* v___y_3691_; lean_object* v_toConstantVal_3692_; lean_object* v_ctors_3693_; uint8_t v___y_3694_; lean_object* v___y_3761_; lean_object* v_env_3772_; lean_object* v___x_3773_; 
v_head_3663_ = lean_ctor_get(v_as_x27_3656_, 0);
v_tail_3664_ = lean_ctor_get(v_as_x27_3656_, 1);
v_snd_3686_ = lean_ctor_get(v_b_3657_, 1);
lean_inc(v_snd_3686_);
v_fst_3687_ = lean_ctor_get(v_b_3657_, 0);
lean_inc(v_fst_3687_);
lean_dec_ref(v_b_3657_);
v_fst_3688_ = lean_ctor_get(v_snd_3686_, 0);
lean_inc(v_fst_3688_);
v_snd_3689_ = lean_ctor_get(v_snd_3686_, 1);
lean_inc(v_snd_3689_);
lean_dec(v_snd_3686_);
v_env_3772_ = lean_ctor_get(v___y_3658_, 0);
v___x_3773_ = l_Lean_Environment_find_x3f(v_env_3772_, v_head_3663_, v___x_3654_);
if (!lean_is_scalar(v___x_3773_))
{
lean_object* v_val_3776_; 
v_val_3776_ = lean_ctor_get(v___x_3773_, 0);
lean_inc(v_val_3776_);
lean_dec_ref_known(v___x_3773_, 1);
v___y_3761_ = v_val_3776_;
goto v___jp_3760_;
}
else
{
lean_object* v___x_3774_; lean_object* v___x_3775_; 
v___x_3774_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_3775_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_3774_);
v___y_3761_ = v___x_3775_;
goto v___jp_3760_;
}
v___jp_3665_:
{
if (lean_ptr_tag(v___y_3666_) == 0)
{
lean_object* v_a_3667_; lean_object* v_fst_3668_; 
v_a_3667_ = lean_ctor_get(v___y_3666_, 0);
lean_inc(v_a_3667_);
lean_dec_ref_known(v___y_3666_, 1);
v_fst_3668_ = lean_ctor_get(v_a_3667_, 0);
lean_inc(v_fst_3668_);
if (lean_obj_tag(v_fst_3668_) == 0)
{
lean_object* v_snd_3669_; lean_object* v___x_3671_; uint8_t v_isShared_3672_; uint8_t v_isSharedCheck_3678_; 
v_snd_3669_ = lean_ctor_get(v_a_3667_, 1);
v_isSharedCheck_3678_ = !lean_is_exclusive(v_a_3667_);
if (v_isSharedCheck_3678_ == 0)
{
lean_object* v_unused_3679_; 
v_unused_3679_ = lean_ctor_get(v_a_3667_, 0);
lean_dec(v_unused_3679_);
v___x_3671_ = v_a_3667_;
v_isShared_3672_ = v_isSharedCheck_3678_;
goto v_resetjp_3670_;
}
else
{
lean_inc(v_snd_3669_);
lean_dec(v_a_3667_);
v___x_3671_ = lean_box(0);
v_isShared_3672_ = v_isSharedCheck_3678_;
goto v_resetjp_3670_;
}
v_resetjp_3670_:
{
lean_object* v_a_3673_; lean_object* v___x_3675_; 
v_a_3673_ = lean_ctor_get(v_fst_3668_, 0);
lean_inc(v_a_3673_);
lean_dec_ref_known(v_fst_3668_, 1);
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 0, v_a_3673_);
v___x_3675_ = v___x_3671_;
goto v_reusejp_3674_;
}
else
{
lean_object* v_reuseFailAlloc_3677_; 
v_reuseFailAlloc_3677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3677_, 0, v_a_3673_);
lean_ctor_set(v_reuseFailAlloc_3677_, 1, v_snd_3669_);
v___x_3675_ = v_reuseFailAlloc_3677_;
goto v_reusejp_3674_;
}
v_reusejp_3674_:
{
uint8_t v_tag_3676_; 
v_tag_3676_ = 0;
struct lean_results_1 _res = {v___x_3675_, v_tag_3676_};
return _res;
}
}
}
else
{
lean_object* v_snd_3680_; lean_object* v_a_3681_; 
v_snd_3680_ = lean_ctor_get(v_a_3667_, 1);
lean_inc(v_snd_3680_);
lean_dec(v_a_3667_);
v_a_3681_ = lean_ctor_get(v_fst_3668_, 0);
lean_inc(v_a_3681_);
lean_dec_ref_known(v_fst_3668_, 1);
v_as_x27_3656_ = v_tail_3664_;
v_b_3657_ = v_a_3681_;
v___y_3659_ = v_snd_3680_;
goto _start;
}
}
else
{
lean_object* v_a_3684_; uint8_t v_tag_3685_; 
v_a_3684_ = lean_ctor_get(v___y_3666_, 0);
lean_inc(v_a_3684_);
lean_dec_ref_known(v___y_3666_, 1);
v_tag_3685_ = 1;
struct lean_results_1 _res = {v_a_3684_, v_tag_3685_};
return _res;
}
}
v___jp_3690_:
{
lean_object* v___x_3695_; lean_object* v___y_3696_; uint8_t v___y_3697_; 
v___x_3695_ = lean_array_push(v_fst_3687_, v___y_3691_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_3694_, v___x_3654_, v_ctors_3693_, v_fst_3688_, v___y_3658_, v___y_3659_);
v___y_3696_ = _res.v0;
v___y_3697_ = _res.v1;
}
lean_dec(v_ctors_3693_);
if (v___y_3697_ == 0)
{
lean_object* v_snd_3698_; lean_object* v_fst_3699_; lean_object* v___x_3701_; uint8_t v_isShared_3702_; uint8_t v_isSharedCheck_3758_; 
v_snd_3698_ = lean_ctor_get(v___y_3696_, 1);
v_fst_3699_ = lean_ctor_get(v___y_3696_, 0);
v_isSharedCheck_3758_ = !lean_is_exclusive(v___y_3696_);
if (v_isSharedCheck_3758_ == 0)
{
v___x_3701_ = v___y_3696_;
v_isShared_3702_ = v_isSharedCheck_3758_;
goto v_resetjp_3700_;
}
else
{
lean_inc(v_snd_3698_);
lean_inc(v_fst_3699_);
lean_dec(v___y_3696_);
v___x_3701_ = lean_box(0);
v_isShared_3702_ = v_isSharedCheck_3758_;
goto v_resetjp_3700_;
}
v_resetjp_3700_:
{
lean_object* v_visitedNames_3703_; lean_object* v_visitedLevels_3704_; lean_object* v_visitedExprs_3705_; lean_object* v_visitedConstants_3706_; lean_object* v_noMDataExprs_3707_; uint8_t v_exportMData_3708_; uint8_t v_exportUnsafe_3709_; uint8_t v_ignoreMissing_3710_; lean_object* v_recursorMap_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3757_; 
v_visitedNames_3703_ = lean_ctor_get(v_snd_3698_, 0);
v_visitedLevels_3704_ = lean_ctor_get(v_snd_3698_, 1);
v_visitedExprs_3705_ = lean_ctor_get(v_snd_3698_, 2);
v_visitedConstants_3706_ = lean_ctor_get(v_snd_3698_, 3);
v_noMDataExprs_3707_ = lean_ctor_get(v_snd_3698_, 4);
v_exportMData_3708_ = lean_ctor_get_uint8(v_snd_3698_, sizeof(void*)*6);
v_exportUnsafe_3709_ = lean_ctor_get_uint8(v_snd_3698_, sizeof(void*)*6 + 1);
v_ignoreMissing_3710_ = lean_ctor_get_uint8(v_snd_3698_, sizeof(void*)*6 + 2);
v_recursorMap_3711_ = lean_ctor_get(v_snd_3698_, 5);
v_isSharedCheck_3757_ = !lean_is_exclusive(v_snd_3698_);
if (v_isSharedCheck_3757_ == 0)
{
v___x_3713_ = v_snd_3698_;
v_isShared_3714_ = v_isSharedCheck_3757_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_recursorMap_3711_);
lean_inc(v_noMDataExprs_3707_);
lean_inc(v_visitedConstants_3706_);
lean_inc(v_visitedExprs_3705_);
lean_inc(v_visitedLevels_3704_);
lean_inc(v_visitedNames_3703_);
lean_dec(v_snd_3698_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3757_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v_type_3715_; lean_object* v___x_3716_; lean_object* v___x_3718_; 
v_type_3715_ = lean_ctor_get(v_toConstantVal_3692_, 2);
lean_inc_ref(v_type_3715_);
lean_dec_ref(v_toConstantVal_3692_);
lean_inc(v_head_3663_);
v___x_3716_ = l_Lean_NameHashSet_insert(v_visitedConstants_3706_, v_head_3663_);
if (v_isShared_3714_ == 0)
{
lean_ctor_set(v___x_3713_, 3, v___x_3716_);
v___x_3718_ = v___x_3713_;
goto v_reusejp_3717_;
}
else
{
lean_object* v_reuseFailAlloc_3756_; 
v_reuseFailAlloc_3756_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3756_, 0, v_visitedNames_3703_);
lean_ctor_set(v_reuseFailAlloc_3756_, 1, v_visitedLevels_3704_);
lean_ctor_set(v_reuseFailAlloc_3756_, 2, v_visitedExprs_3705_);
lean_ctor_set(v_reuseFailAlloc_3756_, 3, v___x_3716_);
lean_ctor_set(v_reuseFailAlloc_3756_, 4, v_noMDataExprs_3707_);
lean_ctor_set(v_reuseFailAlloc_3756_, 5, v_recursorMap_3711_);
lean_ctor_set_uint8(v_reuseFailAlloc_3756_, sizeof(void*)*6, v_exportMData_3708_);
lean_ctor_set_uint8(v_reuseFailAlloc_3756_, sizeof(void*)*6 + 1, v_exportUnsafe_3709_);
lean_ctor_set_uint8(v_reuseFailAlloc_3756_, sizeof(void*)*6 + 2, v_ignoreMissing_3710_);
v___x_3718_ = v_reuseFailAlloc_3756_;
goto v_reusejp_3717_;
}
v_reusejp_3717_:
{
lean_object* v___y_3719_; uint8_t v___y_3720_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3715_, v___y_3658_, v___x_3718_);
v___y_3719_ = _res.v0;
v___y_3720_ = _res.v1;
}
if (v___y_3720_ == 0)
{
lean_object* v_snd_3721_; lean_object* v___x_3723_; uint8_t v_isShared_3724_; uint8_t v_isSharedCheck_3753_; 
v_snd_3721_ = lean_ctor_get(v___y_3719_, 1);
v_isSharedCheck_3753_ = !lean_is_exclusive(v___y_3719_);
if (v_isSharedCheck_3753_ == 0)
{
lean_object* v_unused_3754_; 
v_unused_3754_ = lean_ctor_get(v___y_3719_, 0);
lean_dec(v_unused_3754_);
v___x_3723_ = v___y_3719_;
v_isShared_3724_ = v_isSharedCheck_3753_;
goto v_resetjp_3722_;
}
else
{
lean_inc(v_snd_3721_);
lean_dec(v___y_3719_);
v___x_3723_ = lean_box(0);
v_isShared_3724_ = v_isSharedCheck_3753_;
goto v_resetjp_3722_;
}
v_resetjp_3722_:
{
lean_object* v_toConstantVal_3725_; lean_object* v_recursorMap_3726_; lean_object* v_name_3727_; lean_object* v___x_3728_; 
v_toConstantVal_3725_ = lean_ctor_get(v_val_3655_, 0);
v_recursorMap_3726_ = lean_ctor_get(v_snd_3721_, 5);
v_name_3727_ = lean_ctor_get(v_toConstantVal_3725_, 0);
v___x_3728_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_recursorMap_3726_, v_name_3727_);
if (lean_obj_tag(v___x_3728_) == 1)
{
lean_object* v_val_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3733_; 
v_val_3729_ = lean_ctor_get(v___x_3728_, 0);
lean_inc(v_val_3729_);
lean_dec_ref_known(v___x_3728_, 1);
v___x_3730_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__0));
v___x_3731_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___x_3730_, v_snd_3689_, v_val_3729_);
if (v_isShared_3724_ == 0)
{
lean_ctor_set(v___x_3723_, 1, v___x_3731_);
lean_ctor_set(v___x_3723_, 0, v_fst_3699_);
v___x_3733_ = v___x_3723_;
goto v_reusejp_3732_;
}
else
{
lean_object* v_reuseFailAlloc_3739_; 
v_reuseFailAlloc_3739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3739_, 0, v_fst_3699_);
lean_ctor_set(v_reuseFailAlloc_3739_, 1, v___x_3731_);
v___x_3733_ = v_reuseFailAlloc_3739_;
goto v_reusejp_3732_;
}
v_reusejp_3732_:
{
lean_object* v___x_3735_; 
if (v_isShared_3702_ == 0)
{
lean_ctor_set(v___x_3701_, 1, v___x_3733_);
lean_ctor_set(v___x_3701_, 0, v___x_3695_);
v___x_3735_ = v___x_3701_;
goto v_reusejp_3734_;
}
else
{
lean_object* v_reuseFailAlloc_3738_; 
v_reuseFailAlloc_3738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3738_, 0, v___x_3695_);
lean_ctor_set(v_reuseFailAlloc_3738_, 1, v___x_3733_);
v___x_3735_ = v_reuseFailAlloc_3738_;
goto v_reusejp_3734_;
}
v_reusejp_3734_:
{
v_as_x27_3656_ = v_tail_3664_;
v_b_3657_ = v___x_3735_;
v___y_3659_ = v_snd_3721_;
goto _start;
}
}
}
else
{
lean_object* v___x_3740_; lean_object* v___x_3741_; uint8_t v___x_3742_; 
lean_dec(v___x_3728_);
v___x_3740_ = lean_array_get_size(v_fst_3699_);
v___x_3741_ = lean_unsigned_to_nat(0u);
v___x_3742_ = lean_nat_dec_eq(v___x_3740_, v___x_3741_);
if (v___x_3742_ == 0)
{
lean_object* v___x_3743_; lean_object* v___x_3744_; 
lean_del_object(v___x_3723_);
lean_del_object(v___x_3701_);
lean_dec(v_fst_3699_);
lean_dec_ref(v___x_3695_);
lean_dec(v_snd_3689_);
v___x_3743_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_3743_, v___y_3658_, v_snd_3721_);
v___x_3744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3744_, 0, _res.v0);
}
v___y_3666_ = v___x_3744_;
goto v___jp_3665_;
}
else
{
lean_object* v___x_3746_; 
if (v_isShared_3724_ == 0)
{
lean_ctor_set(v___x_3723_, 1, v_snd_3689_);
lean_ctor_set(v___x_3723_, 0, v_fst_3699_);
v___x_3746_ = v___x_3723_;
goto v_reusejp_3745_;
}
else
{
lean_object* v_reuseFailAlloc_3752_; 
v_reuseFailAlloc_3752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3752_, 0, v_fst_3699_);
lean_ctor_set(v_reuseFailAlloc_3752_, 1, v_snd_3689_);
v___x_3746_ = v_reuseFailAlloc_3752_;
goto v_reusejp_3745_;
}
v_reusejp_3745_:
{
lean_object* v___x_3748_; 
if (v_isShared_3702_ == 0)
{
lean_ctor_set(v___x_3701_, 1, v___x_3746_);
lean_ctor_set(v___x_3701_, 0, v___x_3695_);
v___x_3748_ = v___x_3701_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v___x_3695_);
lean_ctor_set(v_reuseFailAlloc_3751_, 1, v___x_3746_);
v___x_3748_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
v_as_x27_3656_ = v_tail_3664_;
v_b_3657_ = v___x_3748_;
v___y_3659_ = v_snd_3721_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v_tag_3755_; 
lean_del_object(v___x_3701_);
lean_dec(v_fst_3699_);
lean_dec_ref(v___x_3695_);
lean_dec(v_snd_3689_);
v_tag_3755_ = 1;
struct lean_results_1 _res = {v___y_3719_, v_tag_3755_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3759_; 
lean_dec_ref(v___x_3695_);
lean_dec_ref(v_toConstantVal_3692_);
lean_dec(v_snd_3689_);
v_tag_3759_ = 1;
struct lean_results_1 _res = {v___y_3696_, v_tag_3759_};
return _res;
}
}
v___jp_3760_:
{
lean_object* v___x_3762_; uint8_t v_isUnsafe_3763_; 
v___x_3762_ = l_Lean_ConstantInfo_inductiveVal_x21(v___y_3761_);
lean_dec_ref(v___y_3761_);
v_isUnsafe_3763_ = lean_ctor_get_uint8(v___x_3762_, sizeof(void*)*6 + 1);
if (v_isUnsafe_3763_ == 0)
{
lean_object* v_toConstantVal_3764_; lean_object* v_ctors_3765_; uint8_t v___x_3766_; 
v_toConstantVal_3764_ = lean_ctor_get(v___x_3762_, 0);
lean_inc_ref(v_toConstantVal_3764_);
v_ctors_3765_ = lean_ctor_get(v___x_3762_, 4);
lean_inc(v_ctors_3765_);
v___x_3766_ = 1;
v___y_3691_ = v___x_3762_;
v_toConstantVal_3692_ = v_toConstantVal_3764_;
v_ctors_3693_ = v_ctors_3765_;
v___y_3694_ = v___x_3766_;
goto v___jp_3690_;
}
else
{
uint8_t v_exportUnsafe_3767_; 
v_exportUnsafe_3767_ = lean_ctor_get_uint8(v___y_3659_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_3767_ == 0)
{
lean_object* v___x_3768_; lean_object* v___x_3769_; 
lean_dec_ref(v___x_3762_);
lean_dec(v_snd_3689_);
lean_dec(v_fst_3688_);
lean_dec(v_fst_3687_);
v___x_3768_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4);
{
struct lean_results_1 _res = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_3768_, v___y_3658_, v___y_3659_);
v___x_3769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3769_, 0, _res.v0);
}
v___y_3666_ = v___x_3769_;
goto v___jp_3665_;
}
else
{
lean_object* v_toConstantVal_3770_; lean_object* v_ctors_3771_; 
v_toConstantVal_3770_ = lean_ctor_get(v___x_3762_, 0);
lean_inc_ref(v_toConstantVal_3770_);
v_ctors_3771_ = lean_ctor_get(v___x_3762_, 4);
lean_inc(v_ctors_3771_);
v___y_3691_ = v___x_3762_;
v_toConstantVal_3692_ = v_toConstantVal_3770_;
v_ctors_3693_ = v_ctors_3771_;
v___y_3694_ = v_exportUnsafe_3767_;
goto v___jp_3690_;
}
}
}
}
else
{
lean_object* v___x_3661_; uint8_t v_tag_3662_; 
v___x_3661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3661_, 0, v_b_3657_);
lean_ctor_set(v___x_3661_, 1, v___y_3659_);
v_tag_3662_ = 0;
struct lean_results_1 _res = {v___x_3661_, v_tag_3662_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(lean_object* v_as_3777_, size_t v_sz_3778_, size_t v_i_3779_, lean_object* v_b_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_){
_start:
{
uint8_t v___x_3784_; 
v___x_3784_ = lean_usize_dec_lt(v_i_3779_, v_sz_3778_);
if (v___x_3784_ == 0)
{
lean_object* v___x_3785_; uint8_t v_tag_3786_; 
v___x_3785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3785_, 0, v_b_3780_);
lean_ctor_set(v___x_3785_, 1, v___y_3782_);
v_tag_3786_ = 0;
struct lean_results_1 _res = {v___x_3785_, v_tag_3786_};
return _res;
}
else
{
lean_object* v_visitedNames_3787_; lean_object* v_visitedLevels_3788_; lean_object* v_visitedExprs_3789_; lean_object* v_visitedConstants_3790_; lean_object* v_noMDataExprs_3791_; uint8_t v_exportMData_3792_; uint8_t v_exportUnsafe_3793_; uint8_t v_ignoreMissing_3794_; lean_object* v_recursorMap_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3815_; 
v_visitedNames_3787_ = lean_ctor_get(v___y_3782_, 0);
v_visitedLevels_3788_ = lean_ctor_get(v___y_3782_, 1);
v_visitedExprs_3789_ = lean_ctor_get(v___y_3782_, 2);
v_visitedConstants_3790_ = lean_ctor_get(v___y_3782_, 3);
v_noMDataExprs_3791_ = lean_ctor_get(v___y_3782_, 4);
v_exportMData_3792_ = lean_ctor_get_uint8(v___y_3782_, sizeof(void*)*6);
v_exportUnsafe_3793_ = lean_ctor_get_uint8(v___y_3782_, sizeof(void*)*6 + 1);
v_ignoreMissing_3794_ = lean_ctor_get_uint8(v___y_3782_, sizeof(void*)*6 + 2);
v_recursorMap_3795_ = lean_ctor_get(v___y_3782_, 5);
v_isSharedCheck_3815_ = !lean_is_exclusive(v___y_3782_);
if (v_isSharedCheck_3815_ == 0)
{
v___x_3797_ = v___y_3782_;
v_isShared_3798_ = v_isSharedCheck_3815_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_recursorMap_3795_);
lean_inc(v_noMDataExprs_3791_);
lean_inc(v_visitedConstants_3790_);
lean_inc(v_visitedExprs_3789_);
lean_inc(v_visitedLevels_3788_);
lean_inc(v_visitedNames_3787_);
lean_dec(v___y_3782_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3815_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v_a_3799_; lean_object* v_toConstantVal_3800_; lean_object* v_name_3801_; lean_object* v_type_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3806_; 
v_a_3799_ = lean_array_uget_borrowed(v_as_3777_, v_i_3779_);
v_toConstantVal_3800_ = lean_ctor_get(v_a_3799_, 0);
v_name_3801_ = lean_ctor_get(v_toConstantVal_3800_, 0);
v_type_3802_ = lean_ctor_get(v_toConstantVal_3800_, 2);
v___x_3803_ = lean_box(0);
lean_inc(v_name_3801_);
v___x_3804_ = l_Lean_NameHashSet_insert(v_visitedConstants_3790_, v_name_3801_);
if (v_isShared_3798_ == 0)
{
lean_ctor_set(v___x_3797_, 3, v___x_3804_);
v___x_3806_ = v___x_3797_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v_visitedNames_3787_);
lean_ctor_set(v_reuseFailAlloc_3814_, 1, v_visitedLevels_3788_);
lean_ctor_set(v_reuseFailAlloc_3814_, 2, v_visitedExprs_3789_);
lean_ctor_set(v_reuseFailAlloc_3814_, 3, v___x_3804_);
lean_ctor_set(v_reuseFailAlloc_3814_, 4, v_noMDataExprs_3791_);
lean_ctor_set(v_reuseFailAlloc_3814_, 5, v_recursorMap_3795_);
lean_ctor_set_uint8(v_reuseFailAlloc_3814_, sizeof(void*)*6, v_exportMData_3792_);
lean_ctor_set_uint8(v_reuseFailAlloc_3814_, sizeof(void*)*6 + 1, v_exportUnsafe_3793_);
lean_ctor_set_uint8(v_reuseFailAlloc_3814_, sizeof(void*)*6 + 2, v_ignoreMissing_3794_);
v___x_3806_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
lean_object* v___y_3807_; uint8_t v___y_3808_; 
lean_inc_ref(v_type_3802_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3802_, v___y_3781_, v___x_3806_);
v___y_3807_ = _res.v0;
v___y_3808_ = _res.v1;
}
if (v___y_3808_ == 0)
{
lean_object* v_snd_3809_; size_t v___x_3810_; size_t v___x_3811_; 
v_snd_3809_ = lean_ctor_get(v___y_3807_, 1);
lean_inc(v_snd_3809_);
lean_dec(v___y_3807_);
v___x_3810_ = ((size_t)1ULL);
v___x_3811_ = lean_usize_add(v_i_3779_, v___x_3810_);
v_i_3779_ = v___x_3811_;
v_b_3780_ = v___x_3803_;
v___y_3782_ = v_snd_3809_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3807_, v___y_3808_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(lean_object* v_as_x27_3816_, lean_object* v_b_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_){
_start:
{
if (!lean_is_scalar(v_as_x27_3816_))
{
lean_object* v_head_3823_; lean_object* v_tail_3824_; lean_object* v___x_3825_; lean_object* v___y_3826_; uint8_t v___y_3827_; 
v_head_3823_ = lean_ctor_get(v_as_x27_3816_, 0);
v_tail_3824_ = lean_ctor_get(v_as_x27_3816_, 1);
v___x_3825_ = lean_box(0);
lean_inc(v_head_3823_);
{
struct lean_results_1 _res = l_LeanExport_dumpConstant(v_head_3823_, v___y_3818_, v___y_3819_);
v___y_3826_ = _res.v0;
v___y_3827_ = _res.v1;
}
if (v___y_3827_ == 0)
{
lean_object* v_snd_3828_; 
v_snd_3828_ = lean_ctor_get(v___y_3826_, 1);
lean_inc(v_snd_3828_);
lean_dec(v___y_3826_);
v_as_x27_3816_ = v_tail_3824_;
v_b_3817_ = v___x_3825_;
v___y_3819_ = v_snd_3828_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3826_, v___y_3827_};
return _res;
}
}
else
{
lean_object* v___x_3821_; uint8_t v_tag_3822_; 
v___x_3821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3821_, 0, v_b_3817_);
lean_ctor_set(v___x_3821_, 1, v___y_3819_);
v_tag_3822_ = 0;
struct lean_results_1 _res = {v___x_3821_, v_tag_3822_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpConstant(lean_object* v_c_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_){
_start:
{
lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v_fst_3843_; lean_object* v_snd_3844_; lean_object* v_env_3875_; uint8_t v___x_3876_; lean_object* v___x_3877_; 
v_env_3875_ = lean_ctor_get(v_a_3832_, 0);
v___x_3876_ = 0;
v___x_3877_ = l_Lean_Environment_find_x3f(v_env_3875_, v_c_3831_, v___x_3876_);
if (lean_obj_tag(v___x_3877_) == 1)
{
lean_object* v_val_3878_; uint8_t v___x_4103_; 
v_val_3878_ = lean_ctor_get(v___x_3877_, 0);
lean_inc(v_val_3878_);
lean_dec_ref_known(v___x_3877_, 1);
v___x_4103_ = l_Lean_ConstantInfo_isUnsafe(v_val_3878_);
if (v___x_4103_ == 0)
{
uint8_t v___x_4104_; 
v___x_4104_ = l_Lean_ConstantInfo_isPartial(v_val_3878_);
if (v___x_4104_ == 0)
{
goto v___jp_3879_;
}
else
{
goto v___jp_4101_;
}
}
else
{
goto v___jp_4101_;
}
v___jp_3879_:
{
lean_object* v_visitedNames_3880_; lean_object* v_visitedLevels_3881_; lean_object* v_visitedExprs_3882_; lean_object* v_visitedConstants_3883_; lean_object* v_noMDataExprs_3884_; uint8_t v_exportMData_3885_; uint8_t v_exportUnsafe_3886_; uint8_t v_ignoreMissing_3887_; lean_object* v_recursorMap_3888_; uint8_t v___x_3889_; 
v_visitedNames_3880_ = lean_ctor_get(v_a_3833_, 0);
v_visitedLevels_3881_ = lean_ctor_get(v_a_3833_, 1);
v_visitedExprs_3882_ = lean_ctor_get(v_a_3833_, 2);
v_visitedConstants_3883_ = lean_ctor_get(v_a_3833_, 3);
v_noMDataExprs_3884_ = lean_ctor_get(v_a_3833_, 4);
v_exportMData_3885_ = lean_ctor_get_uint8(v_a_3833_, sizeof(void*)*6);
v_exportUnsafe_3886_ = lean_ctor_get_uint8(v_a_3833_, sizeof(void*)*6 + 1);
v_ignoreMissing_3887_ = lean_ctor_get_uint8(v_a_3833_, sizeof(void*)*6 + 2);
v_recursorMap_3888_ = lean_ctor_get(v_a_3833_, 5);
v___x_3889_ = l_Lean_NameHashSet_contains(v_visitedConstants_3883_, v_c_3831_);
if (v___x_3889_ == 0)
{
lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_4094_; 
lean_inc(v_recursorMap_3888_);
lean_inc_ref(v_noMDataExprs_3884_);
lean_inc_ref(v_visitedConstants_3883_);
lean_inc_ref(v_visitedExprs_3882_);
lean_inc_ref(v_visitedLevels_3881_);
lean_inc_ref(v_visitedNames_3880_);
v_isSharedCheck_4094_ = !lean_is_exclusive(v_a_3833_);
if (v_isSharedCheck_4094_ == 0)
{
lean_object* v_unused_4095_; lean_object* v_unused_4096_; lean_object* v_unused_4097_; lean_object* v_unused_4098_; lean_object* v_unused_4099_; lean_object* v_unused_4100_; 
v_unused_4095_ = lean_ctor_get(v_a_3833_, 5);
lean_dec(v_unused_4095_);
v_unused_4096_ = lean_ctor_get(v_a_3833_, 4);
lean_dec(v_unused_4096_);
v_unused_4097_ = lean_ctor_get(v_a_3833_, 3);
lean_dec(v_unused_4097_);
v_unused_4098_ = lean_ctor_get(v_a_3833_, 2);
lean_dec(v_unused_4098_);
v_unused_4099_ = lean_ctor_get(v_a_3833_, 1);
lean_dec(v_unused_4099_);
v_unused_4100_ = lean_ctor_get(v_a_3833_, 0);
lean_dec(v_unused_4100_);
v___x_3891_ = v_a_3833_;
v_isShared_3892_ = v_isSharedCheck_4094_;
goto v_resetjp_3890_;
}
else
{
lean_dec(v_a_3833_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_4094_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___x_3893_; lean_object* v___x_3895_; 
v___x_3893_ = l_Lean_NameHashSet_insert(v_visitedConstants_3883_, v_c_3831_);
if (v_isShared_3892_ == 0)
{
lean_ctor_set(v___x_3891_, 3, v___x_3893_);
v___x_3895_ = v___x_3891_;
goto v_reusejp_3894_;
}
else
{
lean_object* v_reuseFailAlloc_4093_; 
v_reuseFailAlloc_4093_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4093_, 0, v_visitedNames_3880_);
lean_ctor_set(v_reuseFailAlloc_4093_, 1, v_visitedLevels_3881_);
lean_ctor_set(v_reuseFailAlloc_4093_, 2, v_visitedExprs_3882_);
lean_ctor_set(v_reuseFailAlloc_4093_, 3, v___x_3893_);
lean_ctor_set(v_reuseFailAlloc_4093_, 4, v_noMDataExprs_3884_);
lean_ctor_set(v_reuseFailAlloc_4093_, 5, v_recursorMap_3888_);
lean_ctor_set_uint8(v_reuseFailAlloc_4093_, sizeof(void*)*6, v_exportMData_3885_);
lean_ctor_set_uint8(v_reuseFailAlloc_4093_, sizeof(void*)*6 + 1, v_exportUnsafe_3886_);
lean_ctor_set_uint8(v_reuseFailAlloc_4093_, sizeof(void*)*6 + 2, v_ignoreMissing_3887_);
v___x_3895_ = v_reuseFailAlloc_4093_;
goto v_reusejp_3894_;
}
v_reusejp_3894_:
{
switch(lean_obj_tag(v_val_3878_))
{
case 0:
{
lean_object* v_val_3896_; lean_object* v_toConstantVal_3897_; uint8_t v_isUnsafe_3898_; lean_object* v___x_3900_; uint8_t v_isShared_3901_; uint8_t v_isSharedCheck_3916_; 
v_val_3896_ = lean_ctor_get(v_val_3878_, 0);
lean_inc_ref(v_val_3896_);
lean_dec_ref_known(v_val_3878_, 1);
v_toConstantVal_3897_ = lean_ctor_get(v_val_3896_, 0);
v_isUnsafe_3898_ = lean_ctor_get_uint8(v_val_3896_, sizeof(void*)*1);
v_isSharedCheck_3916_ = !lean_is_exclusive(v_val_3896_);
if (v_isSharedCheck_3916_ == 0)
{
v___x_3900_ = v_val_3896_;
v_isShared_3901_ = v_isSharedCheck_3916_;
goto v_resetjp_3899_;
}
else
{
lean_inc(v_toConstantVal_3897_);
lean_dec(v_val_3896_);
v___x_3900_ = lean_box(0);
v_isShared_3901_ = v_isSharedCheck_3916_;
goto v_resetjp_3899_;
}
v_resetjp_3899_:
{
lean_object* v_type_3902_; lean_object* v___y_3903_; uint8_t v___y_3904_; 
v_type_3902_ = lean_ctor_get(v_toConstantVal_3897_, 2);
lean_inc_ref(v_type_3902_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3902_, v_a_3832_, v___x_3895_);
v___y_3903_ = _res.v0;
v___y_3904_ = _res.v1;
}
if (v___y_3904_ == 0)
{
lean_object* v_snd_3905_; lean_object* v___y_3906_; uint8_t v___y_3907_; 
v_snd_3905_ = lean_ctor_get(v___y_3903_, 1);
lean_inc(v_snd_3905_);
lean_dec(v___y_3903_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3897_, v_a_3832_, v_snd_3905_);
v___y_3906_ = _res.v0;
v___y_3907_ = _res.v1;
}
if (v___y_3907_ == 0)
{
lean_object* v_fst_3908_; lean_object* v_snd_3909_; lean_object* v___x_3911_; 
v_fst_3908_ = lean_ctor_get(v___y_3906_, 0);
lean_inc(v_fst_3908_);
v_snd_3909_ = lean_ctor_get(v___y_3906_, 1);
lean_inc(v_snd_3909_);
lean_dec(v___y_3906_);
if (v_isShared_3901_ == 0)
{
lean_ctor_set(v___x_3900_, 0, v_fst_3908_);
v___x_3911_ = v___x_3900_;
goto v_reusejp_3910_;
}
else
{
lean_object* v_reuseFailAlloc_3914_; 
v_reuseFailAlloc_3914_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_3914_, 0, v_fst_3908_);
lean_ctor_set_uint8(v_reuseFailAlloc_3914_, sizeof(void*)*1, v_isUnsafe_3898_);
v___x_3911_ = v_reuseFailAlloc_3914_;
goto v_reusejp_3910_;
}
v_reusejp_3910_:
{
return l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3911_, v_a_3832_, v_snd_3909_);
}
}
else
{
uint8_t v_tag_3915_; 
lean_del_object(v___x_3900_);
v_tag_3915_ = 1;
struct lean_results_1 _res = {v___y_3906_, v_tag_3915_};
return _res;
}
}
else
{
lean_del_object(v___x_3900_);
lean_dec_ref(v_toConstantVal_3897_);
struct lean_results_1 _res = {v___y_3903_, v___y_3904_};
return _res;
}
}
}
case 1:
{
lean_object* v_val_3917_; lean_object* v_toConstantVal_3918_; lean_object* v_value_3919_; lean_object* v_hints_3920_; uint8_t v_safety_3921_; lean_object* v_all_3922_; lean_object* v_type_3923_; lean_object* v___y_3924_; uint8_t v___y_3925_; 
v_val_3917_ = lean_ctor_get(v_val_3878_, 0);
lean_inc_ref(v_val_3917_);
lean_dec_ref_known(v_val_3878_, 1);
v_toConstantVal_3918_ = lean_ctor_get(v_val_3917_, 0);
lean_inc_ref(v_toConstantVal_3918_);
v_value_3919_ = lean_ctor_get(v_val_3917_, 1);
lean_inc_ref(v_value_3919_);
v_hints_3920_ = lean_ctor_get(v_val_3917_, 2);
lean_inc(v_hints_3920_);
v_safety_3921_ = lean_ctor_get_uint8(v_val_3917_, sizeof(void*)*4);
v_all_3922_ = lean_ctor_get(v_val_3917_, 3);
lean_inc(v_all_3922_);
lean_dec_ref(v_val_3917_);
v_type_3923_ = lean_ctor_get(v_toConstantVal_3918_, 2);
lean_inc_ref(v_type_3923_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3923_, v_a_3832_, v___x_3895_);
v___y_3924_ = _res.v0;
v___y_3925_ = _res.v1;
}
if (v___y_3925_ == 0)
{
lean_object* v_snd_3926_; lean_object* v___y_3927_; uint8_t v___y_3928_; 
v_snd_3926_ = lean_ctor_get(v___y_3924_, 1);
lean_inc(v_snd_3926_);
lean_dec(v___y_3924_);
lean_inc_ref(v_value_3919_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_3919_, v_a_3832_, v_snd_3926_);
v___y_3927_ = _res.v0;
v___y_3928_ = _res.v1;
}
if (v___y_3928_ == 0)
{
lean_object* v_snd_3929_; lean_object* v___y_3930_; uint8_t v___y_3931_; 
v_snd_3929_ = lean_ctor_get(v___y_3927_, 1);
lean_inc(v_snd_3929_);
lean_dec(v___y_3927_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3918_, v_a_3832_, v_snd_3929_);
v___y_3930_ = _res.v0;
v___y_3931_ = _res.v1;
}
if (v___y_3931_ == 0)
{
lean_object* v_fst_3932_; lean_object* v_snd_3933_; lean_object* v___y_3934_; uint8_t v___y_3935_; 
v_fst_3932_ = lean_ctor_get(v___y_3930_, 0);
lean_inc(v_fst_3932_);
v_snd_3933_ = lean_ctor_get(v___y_3930_, 1);
lean_inc(v_snd_3933_);
lean_dec(v___y_3930_);
{
struct lean_results_1 _res = l_LeanExport_dumpExpr(v_value_3919_, v_a_3832_, v_snd_3933_);
v___y_3934_ = _res.v0;
v___y_3935_ = _res.v1;
}
if (v___y_3935_ == 0)
{
lean_object* v_fst_3936_; lean_object* v_snd_3937_; lean_object* v___y_3938_; uint8_t v___y_3939_; 
v_fst_3936_ = lean_ctor_get(v___y_3934_, 0);
lean_inc(v_fst_3936_);
v_snd_3937_ = lean_ctor_get(v___y_3934_, 1);
lean_inc(v_snd_3937_);
lean_dec(v___y_3934_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3922_, v_a_3832_, v_snd_3937_);
v___y_3938_ = _res.v0;
v___y_3939_ = _res.v1;
}
if (v___y_3939_ == 0)
{
lean_object* v_fst_3940_; lean_object* v_snd_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; 
v_fst_3940_ = lean_ctor_get(v___y_3938_, 0);
lean_inc(v_fst_3940_);
v_snd_3941_ = lean_ctor_get(v___y_3938_, 1);
lean_inc(v_snd_3941_);
lean_dec(v___y_3938_);
v___x_3942_ = l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec(v_hints_3920_);
lean_dec(v_hints_3920_);
v___x_3943_ = l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling(v_safety_3921_);
v___x_3944_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_3944_, 0, v_fst_3932_);
lean_ctor_set(v___x_3944_, 1, v_fst_3936_);
lean_ctor_set(v___x_3944_, 2, v___x_3942_);
lean_ctor_set(v___x_3944_, 3, v___x_3943_);
lean_ctor_set(v___x_3944_, 4, v_fst_3940_);
return l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3944_, v_a_3832_, v_snd_3941_);
}
else
{
uint8_t v_tag_3947_; 
lean_dec(v_fst_3936_);
lean_dec(v_fst_3932_);
lean_dec(v_hints_3920_);
v_tag_3947_ = 1;
struct lean_results_1 _res = {v___y_3938_, v_tag_3947_};
return _res;
}
}
else
{
uint8_t v_tag_3948_; 
lean_dec(v_fst_3932_);
lean_dec(v_all_3922_);
lean_dec(v_hints_3920_);
v_tag_3948_ = 1;
struct lean_results_1 _res = {v___y_3934_, v_tag_3948_};
return _res;
}
}
else
{
uint8_t v_tag_3949_; 
lean_dec(v_all_3922_);
lean_dec(v_hints_3920_);
lean_dec_ref(v_value_3919_);
v_tag_3949_ = 1;
struct lean_results_1 _res = {v___y_3930_, v_tag_3949_};
return _res;
}
}
else
{
lean_dec(v_all_3922_);
lean_dec(v_hints_3920_);
lean_dec_ref(v_value_3919_);
lean_dec_ref(v_toConstantVal_3918_);
struct lean_results_1 _res = {v___y_3927_, v___y_3928_};
return _res;
}
}
else
{
lean_dec(v_all_3922_);
lean_dec(v_hints_3920_);
lean_dec_ref(v_value_3919_);
lean_dec_ref(v_toConstantVal_3918_);
struct lean_results_1 _res = {v___y_3924_, v___y_3925_};
return _res;
}
}
case 2:
{
lean_object* v_val_3950_; lean_object* v_toConstantVal_3951_; lean_object* v_value_3952_; lean_object* v_all_3953_; lean_object* v___x_3955_; uint8_t v_isShared_3956_; uint8_t v_isSharedCheck_3984_; 
v_val_3950_ = lean_ctor_get(v_val_3878_, 0);
lean_inc_ref(v_val_3950_);
lean_dec_ref_known(v_val_3878_, 1);
v_toConstantVal_3951_ = lean_ctor_get(v_val_3950_, 0);
v_value_3952_ = lean_ctor_get(v_val_3950_, 1);
v_all_3953_ = lean_ctor_get(v_val_3950_, 2);
v_isSharedCheck_3984_ = !lean_is_exclusive(v_val_3950_);
if (v_isSharedCheck_3984_ == 0)
{
v___x_3955_ = v_val_3950_;
v_isShared_3956_ = v_isSharedCheck_3984_;
goto v_resetjp_3954_;
}
else
{
lean_inc(v_all_3953_);
lean_inc(v_value_3952_);
lean_inc(v_toConstantVal_3951_);
lean_dec(v_val_3950_);
v___x_3955_ = lean_box(0);
v_isShared_3956_ = v_isSharedCheck_3984_;
goto v_resetjp_3954_;
}
v_resetjp_3954_:
{
lean_object* v_type_3957_; lean_object* v___y_3958_; uint8_t v___y_3959_; 
v_type_3957_ = lean_ctor_get(v_toConstantVal_3951_, 2);
lean_inc_ref(v_type_3957_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3957_, v_a_3832_, v___x_3895_);
v___y_3958_ = _res.v0;
v___y_3959_ = _res.v1;
}
if (v___y_3959_ == 0)
{
lean_object* v_snd_3960_; lean_object* v___y_3961_; uint8_t v___y_3962_; 
v_snd_3960_ = lean_ctor_get(v___y_3958_, 1);
lean_inc(v_snd_3960_);
lean_dec(v___y_3958_);
lean_inc_ref(v_value_3952_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_3952_, v_a_3832_, v_snd_3960_);
v___y_3961_ = _res.v0;
v___y_3962_ = _res.v1;
}
if (v___y_3962_ == 0)
{
lean_object* v_snd_3963_; lean_object* v___y_3964_; uint8_t v___y_3965_; 
v_snd_3963_ = lean_ctor_get(v___y_3961_, 1);
lean_inc(v_snd_3963_);
lean_dec(v___y_3961_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3951_, v_a_3832_, v_snd_3963_);
v___y_3964_ = _res.v0;
v___y_3965_ = _res.v1;
}
if (v___y_3965_ == 0)
{
lean_object* v_fst_3966_; lean_object* v_snd_3967_; lean_object* v___y_3968_; uint8_t v___y_3969_; 
v_fst_3966_ = lean_ctor_get(v___y_3964_, 0);
lean_inc(v_fst_3966_);
v_snd_3967_ = lean_ctor_get(v___y_3964_, 1);
lean_inc(v_snd_3967_);
lean_dec(v___y_3964_);
{
struct lean_results_1 _res = l_LeanExport_dumpExpr(v_value_3952_, v_a_3832_, v_snd_3967_);
v___y_3968_ = _res.v0;
v___y_3969_ = _res.v1;
}
if (v___y_3969_ == 0)
{
lean_object* v_fst_3970_; lean_object* v_snd_3971_; lean_object* v___y_3972_; uint8_t v___y_3973_; 
v_fst_3970_ = lean_ctor_get(v___y_3968_, 0);
lean_inc(v_fst_3970_);
v_snd_3971_ = lean_ctor_get(v___y_3968_, 1);
lean_inc(v_snd_3971_);
lean_dec(v___y_3968_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3953_, v_a_3832_, v_snd_3971_);
v___y_3972_ = _res.v0;
v___y_3973_ = _res.v1;
}
if (v___y_3973_ == 0)
{
lean_object* v_fst_3974_; lean_object* v_snd_3975_; lean_object* v___x_3977_; 
v_fst_3974_ = lean_ctor_get(v___y_3972_, 0);
lean_inc(v_fst_3974_);
v_snd_3975_ = lean_ctor_get(v___y_3972_, 1);
lean_inc(v_snd_3975_);
lean_dec(v___y_3972_);
if (v_isShared_3956_ == 0)
{
lean_ctor_set_tag(v___x_3955_, 2);
lean_ctor_set(v___x_3955_, 2, v_fst_3974_);
lean_ctor_set(v___x_3955_, 1, v_fst_3970_);
lean_ctor_set(v___x_3955_, 0, v_fst_3966_);
v___x_3977_ = v___x_3955_;
goto v_reusejp_3976_;
}
else
{
lean_object* v_reuseFailAlloc_3980_; 
v_reuseFailAlloc_3980_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3980_, 0, v_fst_3966_);
lean_ctor_set(v_reuseFailAlloc_3980_, 1, v_fst_3970_);
lean_ctor_set(v_reuseFailAlloc_3980_, 2, v_fst_3974_);
v___x_3977_ = v_reuseFailAlloc_3980_;
goto v_reusejp_3976_;
}
v_reusejp_3976_:
{
return l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3977_, v_a_3832_, v_snd_3975_);
}
}
else
{
uint8_t v_tag_3981_; 
lean_dec(v_fst_3970_);
lean_dec(v_fst_3966_);
lean_del_object(v___x_3955_);
v_tag_3981_ = 1;
struct lean_results_1 _res = {v___y_3972_, v_tag_3981_};
return _res;
}
}
else
{
uint8_t v_tag_3982_; 
lean_dec(v_fst_3966_);
lean_del_object(v___x_3955_);
lean_dec(v_all_3953_);
v_tag_3982_ = 1;
struct lean_results_1 _res = {v___y_3968_, v_tag_3982_};
return _res;
}
}
else
{
uint8_t v_tag_3983_; 
lean_del_object(v___x_3955_);
lean_dec(v_all_3953_);
lean_dec_ref(v_value_3952_);
v_tag_3983_ = 1;
struct lean_results_1 _res = {v___y_3964_, v_tag_3983_};
return _res;
}
}
else
{
lean_del_object(v___x_3955_);
lean_dec(v_all_3953_);
lean_dec_ref(v_value_3952_);
lean_dec_ref(v_toConstantVal_3951_);
struct lean_results_1 _res = {v___y_3961_, v___y_3962_};
return _res;
}
}
else
{
lean_del_object(v___x_3955_);
lean_dec(v_all_3953_);
lean_dec_ref(v_value_3952_);
lean_dec_ref(v_toConstantVal_3951_);
struct lean_results_1 _res = {v___y_3958_, v___y_3959_};
return _res;
}
}
}
case 3:
{
lean_object* v_val_3985_; lean_object* v_toConstantVal_3986_; lean_object* v_value_3987_; uint8_t v_isUnsafe_3988_; lean_object* v_all_3989_; lean_object* v___x_3991_; uint8_t v_isShared_3992_; uint8_t v_isSharedCheck_4020_; 
v_val_3985_ = lean_ctor_get(v_val_3878_, 0);
lean_inc_ref(v_val_3985_);
lean_dec_ref_known(v_val_3878_, 1);
v_toConstantVal_3986_ = lean_ctor_get(v_val_3985_, 0);
v_value_3987_ = lean_ctor_get(v_val_3985_, 1);
v_isUnsafe_3988_ = lean_ctor_get_uint8(v_val_3985_, sizeof(void*)*3);
v_all_3989_ = lean_ctor_get(v_val_3985_, 2);
v_isSharedCheck_4020_ = !lean_is_exclusive(v_val_3985_);
if (v_isSharedCheck_4020_ == 0)
{
v___x_3991_ = v_val_3985_;
v_isShared_3992_ = v_isSharedCheck_4020_;
goto v_resetjp_3990_;
}
else
{
lean_inc(v_all_3989_);
lean_inc(v_value_3987_);
lean_inc(v_toConstantVal_3986_);
lean_dec(v_val_3985_);
v___x_3991_ = lean_box(0);
v_isShared_3992_ = v_isSharedCheck_4020_;
goto v_resetjp_3990_;
}
v_resetjp_3990_:
{
lean_object* v_type_3993_; lean_object* v___y_3994_; uint8_t v___y_3995_; 
v_type_3993_ = lean_ctor_get(v_toConstantVal_3986_, 2);
lean_inc_ref(v_type_3993_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3993_, v_a_3832_, v___x_3895_);
v___y_3994_ = _res.v0;
v___y_3995_ = _res.v1;
}
if (v___y_3995_ == 0)
{
lean_object* v_snd_3996_; lean_object* v___y_3997_; uint8_t v___y_3998_; 
v_snd_3996_ = lean_ctor_get(v___y_3994_, 1);
lean_inc(v_snd_3996_);
lean_dec(v___y_3994_);
lean_inc_ref(v_value_3987_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_3987_, v_a_3832_, v_snd_3996_);
v___y_3997_ = _res.v0;
v___y_3998_ = _res.v1;
}
if (v___y_3998_ == 0)
{
lean_object* v_snd_3999_; lean_object* v___y_4000_; uint8_t v___y_4001_; 
v_snd_3999_ = lean_ctor_get(v___y_3997_, 1);
lean_inc(v_snd_3999_);
lean_dec(v___y_3997_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3986_, v_a_3832_, v_snd_3999_);
v___y_4000_ = _res.v0;
v___y_4001_ = _res.v1;
}
if (v___y_4001_ == 0)
{
lean_object* v_fst_4002_; lean_object* v_snd_4003_; lean_object* v___y_4004_; uint8_t v___y_4005_; 
v_fst_4002_ = lean_ctor_get(v___y_4000_, 0);
lean_inc(v_fst_4002_);
v_snd_4003_ = lean_ctor_get(v___y_4000_, 1);
lean_inc(v_snd_4003_);
lean_dec(v___y_4000_);
{
struct lean_results_1 _res = l_LeanExport_dumpExpr(v_value_3987_, v_a_3832_, v_snd_4003_);
v___y_4004_ = _res.v0;
v___y_4005_ = _res.v1;
}
if (v___y_4005_ == 0)
{
lean_object* v_fst_4006_; lean_object* v_snd_4007_; lean_object* v___y_4008_; uint8_t v___y_4009_; 
v_fst_4006_ = lean_ctor_get(v___y_4004_, 0);
lean_inc(v_fst_4006_);
v_snd_4007_ = lean_ctor_get(v___y_4004_, 1);
lean_inc(v_snd_4007_);
lean_dec(v___y_4004_);
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3989_, v_a_3832_, v_snd_4007_);
v___y_4008_ = _res.v0;
v___y_4009_ = _res.v1;
}
if (v___y_4009_ == 0)
{
lean_object* v_fst_4010_; lean_object* v_snd_4011_; lean_object* v___x_4013_; 
v_fst_4010_ = lean_ctor_get(v___y_4008_, 0);
lean_inc(v_fst_4010_);
v_snd_4011_ = lean_ctor_get(v___y_4008_, 1);
lean_inc(v_snd_4011_);
lean_dec(v___y_4008_);
if (v_isShared_3992_ == 0)
{
lean_ctor_set_tag(v___x_3991_, 3);
lean_ctor_set(v___x_3991_, 2, v_fst_4010_);
lean_ctor_set(v___x_3991_, 1, v_fst_4006_);
lean_ctor_set(v___x_3991_, 0, v_fst_4002_);
v___x_4013_ = v___x_3991_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v_fst_4002_);
lean_ctor_set(v_reuseFailAlloc_4016_, 1, v_fst_4006_);
lean_ctor_set(v_reuseFailAlloc_4016_, 2, v_fst_4010_);
lean_ctor_set_uint8(v_reuseFailAlloc_4016_, sizeof(void*)*3, v_isUnsafe_3988_);
v___x_4013_ = v_reuseFailAlloc_4016_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
return l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4013_, v_a_3832_, v_snd_4011_);
}
}
else
{
uint8_t v_tag_4017_; 
lean_dec(v_fst_4006_);
lean_dec(v_fst_4002_);
lean_del_object(v___x_3991_);
v_tag_4017_ = 1;
struct lean_results_1 _res = {v___y_4008_, v_tag_4017_};
return _res;
}
}
else
{
uint8_t v_tag_4018_; 
lean_dec(v_fst_4002_);
lean_del_object(v___x_3991_);
lean_dec(v_all_3989_);
v_tag_4018_ = 1;
struct lean_results_1 _res = {v___y_4004_, v_tag_4018_};
return _res;
}
}
else
{
uint8_t v_tag_4019_; 
lean_del_object(v___x_3991_);
lean_dec(v_all_3989_);
lean_dec_ref(v_value_3987_);
v_tag_4019_ = 1;
struct lean_results_1 _res = {v___y_4000_, v_tag_4019_};
return _res;
}
}
else
{
lean_del_object(v___x_3991_);
lean_dec(v_all_3989_);
lean_dec_ref(v_value_3987_);
lean_dec_ref(v_toConstantVal_3986_);
struct lean_results_1 _res = {v___y_3997_, v___y_3998_};
return _res;
}
}
else
{
lean_del_object(v___x_3991_);
lean_dec(v_all_3989_);
lean_dec_ref(v_value_3987_);
lean_dec_ref(v_toConstantVal_3986_);
struct lean_results_1 _res = {v___y_3994_, v___y_3995_};
return _res;
}
}
}
case 4:
{
lean_object* v___x_4021_; lean_object* v___y_4022_; uint8_t v___y_4023_; 
lean_dec_ref_known(v_val_3878_, 1);
v___x_4021_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__1));
{
struct lean_results_1 _res = l_LeanExport_dumpConstant(v___x_4021_, v_a_3832_, v___x_3895_);
v___y_4022_ = _res.v0;
v___y_4023_ = _res.v1;
}
if (v___y_4023_ == 0)
{
lean_object* v_snd_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___y_4028_; uint8_t v___y_4029_; 
v_snd_4024_ = lean_ctor_get(v___y_4022_, 1);
lean_inc(v_snd_4024_);
lean_dec(v___y_4022_);
v___x_4025_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__11));
v___x_4026_ = lean_box(0);
v___x_4027_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_3889_, v___x_4025_, v___x_4027_, v_a_3832_, v_snd_4024_);
v___y_4028_ = _res.v0;
v___y_4029_ = _res.v1;
}
if (v___y_4029_ == 0)
{
lean_object* v_fst_4030_; lean_object* v_fst_4031_; lean_object* v___x_4033_; uint8_t v_isShared_4034_; uint8_t v_isSharedCheck_4046_; 
v_fst_4030_ = lean_ctor_get(v___y_4028_, 0);
lean_inc(v_fst_4030_);
v_fst_4031_ = lean_ctor_get(v_fst_4030_, 0);
v_isSharedCheck_4046_ = !lean_is_exclusive(v_fst_4030_);
if (v_isSharedCheck_4046_ == 0)
{
lean_object* v_unused_4047_; 
v_unused_4047_ = lean_ctor_get(v_fst_4030_, 1);
lean_dec(v_unused_4047_);
v___x_4033_ = v_fst_4030_;
v_isShared_4034_ = v_isSharedCheck_4046_;
goto v_resetjp_4032_;
}
else
{
lean_inc(v_fst_4031_);
lean_dec(v_fst_4030_);
v___x_4033_ = lean_box(0);
v_isShared_4034_ = v_isSharedCheck_4046_;
goto v_resetjp_4032_;
}
v_resetjp_4032_:
{
if (!lean_is_scalar(v_fst_4031_))
{
lean_object* v_snd_4040_; lean_object* v_val_4041_; lean_object* v___x_4043_; 
v_snd_4040_ = lean_ctor_get(v___y_4028_, 1);
lean_inc(v_snd_4040_);
lean_dec(v___y_4028_);
v_val_4041_ = lean_ctor_get(v_fst_4031_, 0);
lean_inc(v_val_4041_);
lean_dec_ref_known(v_fst_4031_, 1);
if (v_isShared_4034_ == 0)
{
lean_ctor_set(v___x_4033_, 1, v_snd_4040_);
lean_ctor_set(v___x_4033_, 0, v_val_4041_);
v___x_4043_ = v___x_4033_;
goto v_reusejp_4042_;
}
else
{
lean_object* v_reuseFailAlloc_4045_; 
v_reuseFailAlloc_4045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4045_, 0, v_val_4041_);
lean_ctor_set(v_reuseFailAlloc_4045_, 1, v_snd_4040_);
v___x_4043_ = v_reuseFailAlloc_4045_;
goto v_reusejp_4042_;
}
v_reusejp_4042_:
{
uint8_t v_tag_4044_; 
v_tag_4044_ = 0;
struct lean_results_1 _res = {v___x_4043_, v_tag_4044_};
return _res;
}
}
else
{
lean_object* v_snd_4035_; lean_object* v___x_4037_; 
v_snd_4035_ = lean_ctor_get(v___y_4028_, 1);
lean_inc(v_snd_4035_);
lean_dec(v___y_4028_);
if (v_isShared_4034_ == 0)
{
lean_ctor_set(v___x_4033_, 1, v_snd_4035_);
lean_ctor_set(v___x_4033_, 0, v___x_4026_);
v___x_4037_ = v___x_4033_;
goto v_reusejp_4036_;
}
else
{
lean_object* v_reuseFailAlloc_4039_; 
v_reuseFailAlloc_4039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4039_, 0, v___x_4026_);
lean_ctor_set(v_reuseFailAlloc_4039_, 1, v_snd_4035_);
v___x_4037_ = v_reuseFailAlloc_4039_;
goto v_reusejp_4036_;
}
v_reusejp_4036_:
{
uint8_t v_tag_4038_; 
v_tag_4038_ = 0;
struct lean_results_1 _res = {v___x_4037_, v_tag_4038_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4048_; 
v_tag_4048_ = 1;
struct lean_results_1 _res = {v___y_4028_, v_tag_4048_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4022_, v___y_4023_};
return _res;
}
}
case 5:
{
lean_object* v_val_4049_; lean_object* v_all_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___y_4053_; uint8_t v___y_4054_; 
v_val_4049_ = lean_ctor_get(v_val_3878_, 0);
lean_inc_ref(v_val_4049_);
lean_dec_ref_known(v_val_3878_, 1);
v_all_4050_ = lean_ctor_get(v_val_4049_, 3);
lean_inc(v_all_4050_);
v___x_4051_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4052_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__14, &l_LeanExport_dumpConstant___closed__14_once, _init_l_LeanExport_dumpConstant___closed__14);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_3889_, v_val_4049_, v_all_4050_, v___x_4052_, v_a_3832_, v___x_3895_);
v___y_4053_ = _res.v0;
v___y_4054_ = _res.v1;
}
lean_dec(v_all_4050_);
lean_dec_ref(v_val_4049_);
if (v___y_4054_ == 0)
{
lean_object* v_fst_4055_; lean_object* v_snd_4056_; lean_object* v_snd_4057_; lean_object* v_fst_4058_; lean_object* v_fst_4059_; lean_object* v_snd_4060_; lean_object* v___x_4061_; size_t v_sz_4062_; size_t v___x_4063_; lean_object* v___y_4064_; uint8_t v___y_4065_; 
v_fst_4055_ = lean_ctor_get(v___y_4053_, 0);
lean_inc(v_fst_4055_);
v_snd_4056_ = lean_ctor_get(v_fst_4055_, 1);
lean_inc(v_snd_4056_);
v_snd_4057_ = lean_ctor_get(v___y_4053_, 1);
lean_inc(v_snd_4057_);
lean_dec(v___y_4053_);
v_fst_4058_ = lean_ctor_get(v_fst_4055_, 0);
lean_inc(v_fst_4058_);
lean_dec(v_fst_4055_);
v_fst_4059_ = lean_ctor_get(v_snd_4056_, 0);
lean_inc(v_fst_4059_);
v_snd_4060_ = lean_ctor_get(v_snd_4056_, 1);
lean_inc(v_snd_4060_);
lean_dec(v_snd_4056_);
v___x_4061_ = lean_box(0);
v_sz_4062_ = lean_array_size(v_fst_4059_);
v___x_4063_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_fst_4059_, v_sz_4062_, v___x_4063_, v___x_4061_, v_a_3832_, v_snd_4057_);
v___y_4064_ = _res.v0;
v___y_4065_ = _res.v1;
}
if (v___y_4065_ == 0)
{
lean_object* v_snd_4066_; lean_object* v___y_4067_; uint8_t v___y_4068_; 
v_snd_4066_ = lean_ctor_get(v___y_4064_, 1);
lean_inc(v_snd_4066_);
lean_dec(v___y_4064_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_3889_, v___x_4051_, v_snd_4060_, v_a_3832_, v_snd_4066_);
v___y_4067_ = _res.v0;
v___y_4068_ = _res.v1;
}
lean_dec(v_snd_4060_);
if (v___y_4068_ == 0)
{
lean_object* v_fst_4069_; lean_object* v_snd_4070_; lean_object* v_a_4071_; 
v_fst_4069_ = lean_ctor_get(v___y_4067_, 0);
lean_inc(v_fst_4069_);
v_snd_4070_ = lean_ctor_get(v___y_4067_, 1);
lean_inc(v_snd_4070_);
lean_dec(v___y_4067_);
v_a_4071_ = lean_ctor_get(v_fst_4069_, 0);
lean_inc(v_a_4071_);
lean_dec(v_fst_4069_);
v___y_3840_ = v_fst_4058_;
v___y_3841_ = v___x_4061_;
v___y_3842_ = v_fst_4059_;
v_fst_3843_ = v_a_4071_;
v_snd_3844_ = v_snd_4070_;
goto v___jp_3839_;
}
else
{
uint8_t v_tag_4072_; 
lean_dec(v_fst_4059_);
lean_dec(v_fst_4058_);
v_tag_4072_ = 1;
struct lean_results_1 _res = {v___y_4067_, v_tag_4072_};
return _res;
}
}
else
{
lean_dec(v_snd_4060_);
lean_dec(v_fst_4059_);
lean_dec(v_fst_4058_);
struct lean_results_1 _res = {v___y_4064_, v___y_4065_};
return _res;
}
}
else
{
uint8_t v_tag_4073_; 
v_tag_4073_ = 1;
struct lean_results_1 _res = {v___y_4053_, v_tag_4073_};
return _res;
}
}
case 6:
{
lean_object* v_val_4074_; lean_object* v_induct_4075_; 
v_val_4074_ = lean_ctor_get(v_val_3878_, 0);
lean_inc_ref(v_val_4074_);
lean_dec_ref_known(v_val_3878_, 1);
v_induct_4075_ = lean_ctor_get(v_val_4074_, 1);
lean_inc(v_induct_4075_);
lean_dec_ref(v_val_4074_);
v_c_3831_ = v_induct_4075_;
v_a_3833_ = v___x_3895_;
goto _start;
}
case 7:
{
lean_object* v_val_4078_; lean_object* v_all_4079_; lean_object* v___x_4080_; lean_object* v___y_4081_; uint8_t v___y_4082_; 
v_val_4078_ = lean_ctor_get(v_val_3878_, 0);
lean_inc_ref(v_val_4078_);
lean_dec_ref_known(v_val_3878_, 1);
v_all_4079_ = lean_ctor_get(v_val_4078_, 1);
lean_inc(v_all_4079_);
lean_dec_ref(v_val_4078_);
v___x_4080_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_all_4079_, v___x_4080_, v_a_3832_, v___x_3895_);
v___y_4081_ = _res.v0;
v___y_4082_ = _res.v1;
}
lean_dec(v_all_4079_);
if (v___y_4082_ == 0)
{
lean_object* v_snd_4083_; lean_object* v___x_4085_; uint8_t v_isShared_4086_; uint8_t v_isSharedCheck_4091_; 
v_snd_4083_ = lean_ctor_get(v___y_4081_, 1);
v_isSharedCheck_4091_ = !lean_is_exclusive(v___y_4081_);
if (v_isSharedCheck_4091_ == 0)
{
lean_object* v_unused_4092_; 
v_unused_4092_ = lean_ctor_get(v___y_4081_, 0);
lean_dec(v_unused_4092_);
v___x_4085_ = v___y_4081_;
v_isShared_4086_ = v_isSharedCheck_4091_;
goto v_resetjp_4084_;
}
else
{
lean_inc(v_snd_4083_);
lean_dec(v___y_4081_);
v___x_4085_ = lean_box(0);
v_isShared_4086_ = v_isSharedCheck_4091_;
goto v_resetjp_4084_;
}
v_resetjp_4084_:
{
lean_object* v___x_4088_; 
if (v_isShared_4086_ == 0)
{
lean_ctor_set(v___x_4085_, 0, v___x_4080_);
v___x_4088_ = v___x_4085_;
goto v_reusejp_4087_;
}
else
{
lean_object* v_reuseFailAlloc_4090_; 
v_reuseFailAlloc_4090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4090_, 0, v___x_4080_);
lean_ctor_set(v_reuseFailAlloc_4090_, 1, v_snd_4083_);
v___x_4088_ = v_reuseFailAlloc_4090_;
goto v_reusejp_4087_;
}
v_reusejp_4087_:
{
uint8_t v_tag_4089_; 
v_tag_4089_ = 0;
struct lean_results_1 _res = {v___x_4088_, v_tag_4089_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_4081_, v___y_4082_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
lean_dec(v_val_3878_);
lean_dec(v_c_3831_);
goto v___jp_3835_;
}
}
v___jp_4101_:
{
uint8_t v_exportUnsafe_4102_; 
v_exportUnsafe_4102_ = lean_ctor_get_uint8(v_a_3833_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_4102_ == 0)
{
lean_dec(v_val_3878_);
lean_dec(v_c_3831_);
goto v___jp_3835_;
}
else
{
goto v___jp_3879_;
}
}
}
else
{
uint8_t v_ignoreMissing_4105_; 
lean_dec(v___x_3877_);
v_ignoreMissing_4105_ = lean_ctor_get_uint8(v_a_3833_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_4105_ == 0)
{
lean_object* v___x_4106_; uint8_t v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; uint8_t v_tag_4113_; 
lean_dec_ref(v_a_3833_);
v___x_4106_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
v___x_4107_ = 1;
v___x_4108_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_3831_, v___x_4107_);
v___x_4109_ = lean_string_append(v___x_4106_, v___x_4108_);
lean_dec_ref(v___x_4108_);
v___x_4110_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_4111_ = lean_string_append(v___x_4109_, v___x_4110_);
v___x_4112_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_4112_, 0, v___x_4111_);
v_tag_4113_ = 1;
struct lean_results_1 _res = {v___x_4112_, v_tag_4113_};
return _res;
}
else
{
lean_object* v___x_4114_; lean_object* v___x_4115_; uint8_t v_tag_4116_; 
lean_dec(v_c_3831_);
v___x_4114_ = lean_box(0);
v___x_4115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4115_, 0, v___x_4114_);
lean_ctor_set(v___x_4115_, 1, v_a_3833_);
v_tag_4116_ = 0;
struct lean_results_1 _res = {v___x_4115_, v_tag_4116_};
return _res;
}
}
v___jp_3835_:
{
lean_object* v___x_3836_; lean_object* v___x_3837_; uint8_t v_tag_3838_; 
v___x_3836_ = lean_box(0);
v___x_3837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3837_, 0, v___x_3836_);
lean_ctor_set(v___x_3837_, 1, v_a_3833_);
v_tag_3838_ = 0;
struct lean_results_1 _res = {v___x_3837_, v_tag_3838_};
return _res;
}
v___jp_3839_:
{
size_t v_sz_3845_; size_t v___x_3846_; lean_object* v___y_3847_; uint8_t v___y_3848_; 
v_sz_3845_ = lean_array_size(v_fst_3843_);
v___x_3846_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_fst_3843_, v_sz_3845_, v___x_3846_, v___y_3841_, v_a_3832_, v_snd_3844_);
v___y_3847_ = _res.v0;
v___y_3848_ = _res.v1;
}
if (v___y_3848_ == 0)
{
lean_object* v_snd_3849_; lean_object* v___y_3850_; uint8_t v___y_3851_; 
v_snd_3849_ = lean_ctor_get(v___y_3847_, 1);
lean_inc(v_snd_3849_);
lean_dec(v___y_3847_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_fst_3843_, v_sz_3845_, v___x_3846_, v___y_3841_, v_a_3832_, v_snd_3849_);
v___y_3850_ = _res.v0;
v___y_3851_ = _res.v1;
}
if (v___y_3851_ == 0)
{
lean_object* v_snd_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___y_3855_; uint8_t v___y_3856_; 
v_snd_3852_ = lean_ctor_get(v___y_3850_, 1);
lean_inc(v_snd_3852_);
lean_dec(v___y_3850_);
v___x_3853_ = lean_array_to_list(v___y_3840_);
v___x_3854_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v___x_3853_, v___x_3854_, v_a_3832_, v_snd_3852_);
v___y_3855_ = _res.v0;
v___y_3856_ = _res.v1;
}
if (v___y_3856_ == 0)
{
lean_object* v_fst_3857_; lean_object* v_snd_3858_; lean_object* v___x_3859_; lean_object* v___y_3860_; uint8_t v___y_3861_; 
v_fst_3857_ = lean_ctor_get(v___y_3855_, 0);
lean_inc(v_fst_3857_);
v_snd_3858_ = lean_ctor_get(v___y_3855_, 1);
lean_inc(v_snd_3858_);
lean_dec(v___y_3855_);
v___x_3859_ = lean_array_to_list(v___y_3842_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v___x_3859_, v___x_3854_, v_a_3832_, v_snd_3858_);
v___y_3860_ = _res.v0;
v___y_3861_ = _res.v1;
}
if (v___y_3861_ == 0)
{
lean_object* v_fst_3862_; lean_object* v_snd_3863_; lean_object* v___x_3864_; lean_object* v___y_3865_; uint8_t v___y_3866_; 
v_fst_3862_ = lean_ctor_get(v___y_3860_, 0);
lean_inc(v_fst_3862_);
v_snd_3863_ = lean_ctor_get(v___y_3860_, 1);
lean_inc(v_snd_3863_);
lean_dec(v___y_3860_);
v___x_3864_ = lean_array_to_list(v_fst_3843_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v___x_3864_, v___x_3854_, v_a_3832_, v_snd_3863_);
v___y_3865_ = _res.v0;
v___y_3866_ = _res.v1;
}
if (v___y_3866_ == 0)
{
lean_object* v_fst_3867_; lean_object* v_snd_3868_; lean_object* v___x_3869_; 
v_fst_3867_ = lean_ctor_get(v___y_3865_, 0);
lean_inc(v_fst_3867_);
v_snd_3868_ = lean_ctor_get(v___y_3865_, 1);
lean_inc(v_snd_3868_);
lean_dec(v___y_3865_);
v___x_3869_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_3869_, 0, v_fst_3857_);
lean_ctor_set(v___x_3869_, 1, v_fst_3862_);
lean_ctor_set(v___x_3869_, 2, v_fst_3867_);
return l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3869_, v_a_3832_, v_snd_3868_);
}
else
{
uint8_t v_tag_3872_; 
lean_dec(v_fst_3862_);
lean_dec(v_fst_3857_);
v_tag_3872_ = 1;
struct lean_results_1 _res = {v___y_3865_, v_tag_3872_};
return _res;
}
}
else
{
uint8_t v_tag_3873_; 
lean_dec(v_fst_3857_);
lean_dec_ref(v_fst_3843_);
v_tag_3873_ = 1;
struct lean_results_1 _res = {v___y_3860_, v_tag_3873_};
return _res;
}
}
else
{
uint8_t v_tag_3874_; 
lean_dec_ref(v_fst_3843_);
lean_dec(v___y_3842_);
v_tag_3874_ = 1;
struct lean_results_1 _res = {v___y_3855_, v_tag_3874_};
return _res;
}
}
else
{
lean_dec_ref(v_fst_3843_);
lean_dec(v___y_3842_);
lean_dec(v___y_3840_);
struct lean_results_1 _res = {v___y_3850_, v___y_3851_};
return _res;
}
}
else
{
lean_dec_ref(v_fst_3843_);
lean_dec(v___y_3842_);
lean_dec(v___y_3840_);
struct lean_results_1 _res = {v___y_3847_, v___y_3848_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(lean_object* v_as_x27_4117_, lean_object* v_b_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_){
_start:
{
if (!lean_is_scalar(v_as_x27_4117_))
{
lean_object* v_head_4124_; lean_object* v_tail_4125_; lean_object* v_visitedConstants_4126_; lean_object* v___x_4127_; uint8_t v___x_4128_; 
v_head_4124_ = lean_ctor_get(v_as_x27_4117_, 0);
v_tail_4125_ = lean_ctor_get(v_as_x27_4117_, 1);
v_visitedConstants_4126_ = lean_ctor_get(v___y_4120_, 3);
v___x_4127_ = lean_box(0);
v___x_4128_ = l_Lean_NameHashSet_contains(v_visitedConstants_4126_, v_head_4124_);
if (v___x_4128_ == 0)
{
lean_object* v_env_4129_; lean_object* v___x_4130_; 
v_env_4129_ = lean_ctor_get(v___y_4119_, 0);
v___x_4130_ = l_Lean_Environment_find_x3f(v_env_4129_, v_head_4124_, v___x_4128_);
if (!lean_is_scalar(v___x_4130_))
{
lean_object* v___y_4133_; uint8_t v___y_4134_; 
lean_dec_ref_known(v___x_4130_, 1);
lean_inc(v_head_4124_);
{
struct lean_results_1 _res = l_LeanExport_dumpConstant(v_head_4124_, v___y_4119_, v___y_4120_);
v___y_4133_ = _res.v0;
v___y_4134_ = _res.v1;
}
if (v___y_4134_ == 0)
{
lean_object* v_snd_4135_; 
v_snd_4135_ = lean_ctor_get(v___y_4133_, 1);
lean_inc(v_snd_4135_);
lean_dec(v___y_4133_);
v_as_x27_4117_ = v_tail_4125_;
v_b_4118_ = v___x_4127_;
v___y_4120_ = v_snd_4135_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4133_, v___y_4134_};
return _res;
}
}
else
{
v_as_x27_4117_ = v_tail_4125_;
v_b_4118_ = v___x_4127_;
goto _start;
}
}
else
{
v_as_x27_4117_ = v_tail_4125_;
v_b_4118_ = v___x_4127_;
goto _start;
}
}
else
{
lean_object* v___x_4122_; uint8_t v_tag_4123_; 
v___x_4122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4122_, 0, v_b_4118_);
lean_ctor_set(v___x_4122_, 1, v___y_4120_);
v_tag_4123_ = 0;
struct lean_results_1 _res = {v___x_4122_, v_tag_4123_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(lean_object* v_names_4140_, lean_object* v_a_4141_, lean_object* v_a_4142_){
_start:
{
lean_object* v___x_4144_; lean_object* v___y_4145_; uint8_t v___y_4146_; 
v___x_4144_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_names_4140_, v___x_4144_, v_a_4141_, v_a_4142_);
v___y_4145_ = _res.v0;
v___y_4146_ = _res.v1;
}
if (v___y_4146_ == 0)
{
lean_object* v_snd_4147_; lean_object* v___x_4149_; uint8_t v_isShared_4150_; uint8_t v_isSharedCheck_4155_; 
v_snd_4147_ = lean_ctor_get(v___y_4145_, 1);
v_isSharedCheck_4155_ = !lean_is_exclusive(v___y_4145_);
if (v_isSharedCheck_4155_ == 0)
{
lean_object* v_unused_4156_; 
v_unused_4156_ = lean_ctor_get(v___y_4145_, 0);
lean_dec(v_unused_4156_);
v___x_4149_ = v___y_4145_;
v_isShared_4150_ = v_isSharedCheck_4155_;
goto v_resetjp_4148_;
}
else
{
lean_inc(v_snd_4147_);
lean_dec(v___y_4145_);
v___x_4149_ = lean_box(0);
v_isShared_4150_ = v_isSharedCheck_4155_;
goto v_resetjp_4148_;
}
v_resetjp_4148_:
{
lean_object* v___x_4152_; 
if (v_isShared_4150_ == 0)
{
lean_ctor_set(v___x_4149_, 0, v___x_4144_);
v___x_4152_ = v___x_4149_;
goto v_reusejp_4151_;
}
else
{
lean_object* v_reuseFailAlloc_4154_; 
v_reuseFailAlloc_4154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4154_, 0, v___x_4144_);
lean_ctor_set(v_reuseFailAlloc_4154_, 1, v_snd_4147_);
v___x_4152_ = v_reuseFailAlloc_4154_;
goto v_reusejp_4151_;
}
v_reusejp_4151_:
{
uint8_t v_tag_4153_; 
v_tag_4153_ = 0;
struct lean_results_1 _res = {v___x_4152_, v_tag_4153_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_4145_, v___y_4146_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(lean_object* v_a_4157_, lean_object* v_a_4158_){
_start:
{
lean_object* v___x_4160_; 
v___x_4160_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__6));
return l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_4160_, v_a_4157_, v_a_4158_);
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___boxed(lean_object* v_a_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_){
_start:
{
lean_object* v_res_4166_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_4163_, v_a_4164_);
v_res_4166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4166_, 0, _res.v0);
}
lean_dec_ref(v_a_4163_);
return v_res_4166_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps___boxed(lean_object* v_names_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_){
_start:
{
lean_object* v_res_4171_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v_names_4167_, v_a_4168_, v_a_4169_);
v_res_4171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4171_, 0, _res.v0);
}
lean_dec_ref(v_a_4168_);
lean_dec(v_names_4167_);
return v_res_4171_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps___boxed(lean_object* v_e_4172_, lean_object* v_a_4173_, lean_object* v_a_4174_, lean_object* v_a_4175_){
_start:
{
lean_object* v_res_4176_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_e_4172_, v_a_4173_, v_a_4174_);
v_res_4176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4176_, 0, _res.v0);
}
lean_dec_ref(v_a_4173_);
return v_res_4176_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg___boxed(lean_object* v_as_x27_4177_, lean_object* v_b_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_){
_start:
{
lean_object* v_res_4182_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4177_, v_b_4178_, v___y_4179_, v___y_4180_);
v_res_4182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4182_, 0, _res.v0);
}
lean_dec_ref(v___y_4179_);
lean_dec(v_as_x27_4177_);
return v_res_4182_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg___boxed(lean_object* v_as_x27_4183_, lean_object* v_b_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_){
_start:
{
lean_object* v_res_4188_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4183_, v_b_4184_, v___y_4185_, v___y_4186_);
v_res_4188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4188_, 0, _res.v0);
}
lean_dec_ref(v___y_4185_);
lean_dec(v_as_x27_4183_);
return v_res_4188_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2___boxed(lean_object* v_x_4189_, lean_object* v_x_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_){
_start:
{
lean_object* v_res_4194_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_x_4189_, v_x_4190_, v___y_4191_, v___y_4192_);
v_res_4194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4194_, 0, _res.v0);
}
lean_dec_ref(v___y_4191_);
return v_res_4194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0___boxed(lean_object* v_as_4195_, lean_object* v_sz_4196_, lean_object* v_i_4197_, lean_object* v_b_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_){
_start:
{
size_t v_sz_boxed_4202_; size_t v_i_boxed_4203_; lean_object* v_res_4204_; 
v_sz_boxed_4202_ = lean_unbox_usize(v_sz_4196_);
lean_dec(v_sz_4196_);
v_i_boxed_4203_ = lean_unbox_usize(v_i_4197_);
lean_dec(v_i_4197_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v_as_4195_, v_sz_boxed_4202_, v_i_boxed_4203_, v_b_4198_, v___y_4199_, v___y_4200_);
v_res_4204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4204_, 0, _res.v0);
}
lean_dec_ref(v___y_4199_);
lean_dec_ref(v_as_4195_);
return v_res_4204_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___boxed(lean_object* v_a_4205_, lean_object* v_a_4206_, lean_object* v_a_4207_){
_start:
{
lean_object* v_res_4208_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_4205_, v_a_4206_);
v_res_4208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4208_, 0, _res.v0);
}
lean_dec_ref(v_a_4205_);
return v_res_4208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14___boxed(lean_object* v_as_4209_, lean_object* v_sz_4210_, lean_object* v_i_4211_, lean_object* v_b_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_){
_start:
{
size_t v_sz_boxed_4216_; size_t v_i_boxed_4217_; lean_object* v_res_4218_; 
v_sz_boxed_4216_ = lean_unbox_usize(v_sz_4210_);
lean_dec(v_sz_4210_);
v_i_boxed_4217_ = lean_unbox_usize(v_i_4211_);
lean_dec(v_i_4211_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_as_4209_, v_sz_boxed_4216_, v_i_boxed_4217_, v_b_4212_, v___y_4213_, v___y_4214_);
v_res_4218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4218_, 0, _res.v0);
}
lean_dec_ref(v___y_4213_);
lean_dec_ref(v_as_4209_);
return v_res_4218_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule___boxed(lean_object* v_rule_4219_, lean_object* v_a_4220_, lean_object* v_a_4221_, lean_object* v_a_4222_){
_start:
{
lean_object* v_res_4223_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_rule_4219_, v_a_4220_, v_a_4221_);
v_res_4223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4223_, 0, _res.v0);
}
lean_dec_ref(v_a_4220_);
return v_res_4223_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr___boxed(lean_object* v_e_4224_, lean_object* v_a_4225_, lean_object* v_a_4226_, lean_object* v_a_4227_){
_start:
{
lean_object* v_res_4228_; 
{
struct lean_results_1 _res = l_LeanExport_dumpExpr(v_e_4224_, v_a_4225_, v_a_4226_);
v_res_4228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4228_, 0, _res.v0);
}
lean_dec_ref(v_a_4225_);
return v_res_4228_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___boxed(lean_object* v_a_4229_, lean_object* v_a_4230_, lean_object* v_a_4231_){
_start:
{
lean_object* v_res_4232_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_4229_, v_a_4230_);
v_res_4232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4232_, 0, _res.v0);
}
lean_dec_ref(v_a_4229_);
return v_res_4232_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16___boxed(lean_object* v_x_4233_, lean_object* v_x_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_){
_start:
{
lean_object* v_res_4238_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v_x_4233_, v_x_4234_, v___y_4235_, v___y_4236_);
v_res_4238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4238_, 0, _res.v0);
}
lean_dec_ref(v___y_4235_);
return v_res_4238_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13___boxed(lean_object* v_as_4239_, lean_object* v_sz_4240_, lean_object* v_i_4241_, lean_object* v_b_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_){
_start:
{
size_t v_sz_boxed_4246_; size_t v_i_boxed_4247_; lean_object* v_res_4248_; 
v_sz_boxed_4246_ = lean_unbox_usize(v_sz_4240_);
lean_dec(v_sz_4240_);
v_i_boxed_4247_ = lean_unbox_usize(v_i_4241_);
lean_dec(v_i_4241_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_as_4239_, v_sz_boxed_4246_, v_i_boxed_4247_, v_b_4242_, v___y_4243_, v___y_4244_);
v_res_4248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4248_, 0, _res.v0);
}
lean_dec_ref(v___y_4243_);
lean_dec_ref(v_as_4239_);
return v_res_4248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18___boxed(lean_object* v_as_4249_, lean_object* v_sz_4250_, lean_object* v_i_4251_, lean_object* v_b_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_){
_start:
{
size_t v_sz_boxed_4256_; size_t v_i_boxed_4257_; lean_object* v_res_4258_; 
v_sz_boxed_4256_ = lean_unbox_usize(v_sz_4250_);
lean_dec(v_sz_4250_);
v_i_boxed_4257_ = lean_unbox_usize(v_i_4251_);
lean_dec(v_i_4251_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_as_4249_, v_sz_boxed_4256_, v_i_boxed_4257_, v_b_4252_, v___y_4253_, v___y_4254_);
v_res_4258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4258_, 0, _res.v0);
}
lean_dec_ref(v___y_4253_);
lean_dec_ref(v_as_4249_);
return v_res_4258_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV___boxed(lean_object* v_cv_4259_, lean_object* v_a_4260_, lean_object* v_a_4261_, lean_object* v_a_4262_){
_start:
{
lean_object* v_res_4263_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_cv_4259_, v_a_4260_, v_a_4261_);
v_res_4263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4263_, 0, _res.v0);
}
lean_dec_ref(v_a_4260_);
return v_res_4263_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg___boxed(lean_object* v_as_x27_4264_, lean_object* v_b_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_, lean_object* v___y_4268_){
_start:
{
lean_object* v_res_4269_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4264_, v_b_4265_, v___y_4266_, v___y_4267_);
v_res_4269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4269_, 0, _res.v0);
}
lean_dec_ref(v___y_4266_);
lean_dec(v_as_x27_4264_);
return v_res_4269_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15___boxed(lean_object* v_x_4270_, lean_object* v_x_4271_, lean_object* v___y_4272_, lean_object* v___y_4273_, lean_object* v___y_4274_){
_start:
{
lean_object* v_res_4275_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v_x_4270_, v_x_4271_, v___y_4272_, v___y_4273_);
v_res_4275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4275_, 0, _res.v0);
}
lean_dec_ref(v___y_4272_);
return v_res_4275_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17___boxed(lean_object* v_x_4276_, lean_object* v_x_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_){
_start:
{
lean_object* v_res_4281_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v_x_4276_, v_x_4277_, v___y_4278_, v___y_4279_);
v_res_4281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4281_, 0, _res.v0);
}
lean_dec_ref(v___y_4278_);
return v_res_4281_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___boxed(lean_object* v___x_4282_, lean_object* v_as_x27_4283_, lean_object* v_b_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_){
_start:
{
uint8_t v___x_93262__boxed_4288_; lean_object* v_res_4289_; 
v___x_93262__boxed_4288_ = lean_unbox(v___x_4282_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_93262__boxed_4288_, v_as_x27_4283_, v_b_4284_, v___y_4285_, v___y_4286_);
v_res_4289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4289_, 0, _res.v0);
}
lean_dec_ref(v___y_4285_);
lean_dec(v_as_x27_4283_);
return v_res_4289_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___boxed(lean_object* v___x_4290_, lean_object* v_val_4291_, lean_object* v_as_x27_4292_, lean_object* v_b_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_){
_start:
{
uint8_t v___x_93318__boxed_4297_; lean_object* v_res_4298_; 
v___x_93318__boxed_4297_ = lean_unbox(v___x_4290_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_93318__boxed_4297_, v_val_4291_, v_as_x27_4292_, v_b_4293_, v___y_4294_, v___y_4295_);
v_res_4298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4298_, 0, _res.v0);
}
lean_dec_ref(v___y_4294_);
lean_dec(v_as_x27_4292_);
lean_dec_ref(v_val_4291_);
return v_res_4298_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux___boxed(lean_object* v_e_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_){
_start:
{
lean_object* v_res_4303_; 
{
struct lean_results_1 _res = l_LeanExport_dumpExprAux(v_e_4299_, v_a_4300_, v_a_4301_);
v_res_4303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4303_, 0, _res.v0);
}
lean_dec_ref(v_a_4300_);
return v_res_4303_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant___boxed(lean_object* v_c_4304_, lean_object* v_a_4305_, lean_object* v_a_4306_, lean_object* v_a_4307_){
_start:
{
lean_object* v_res_4308_; 
{
struct lean_results_1 _res = l_LeanExport_dumpConstant(v_c_4304_, v_a_4305_, v_a_4306_);
v_res_4308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4308_, 0, _res.v0);
}
lean_dec_ref(v_a_4305_);
return v_res_4308_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(uint8_t v___x_4309_, lean_object* v_as_4310_, lean_object* v_as_x27_4311_, lean_object* v_b_4312_, lean_object* v_a_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_){
_start:
{
return l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_4309_, v_as_x27_4311_, v_b_4312_, v___y_4314_, v___y_4315_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___boxed(lean_object* v___x_4319_, lean_object* v_as_4320_, lean_object* v_as_x27_4321_, lean_object* v_b_4322_, lean_object* v_a_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_){
_start:
{
uint8_t v___x_95272__boxed_4327_; lean_object* v_res_4328_; 
v___x_95272__boxed_4327_ = lean_unbox(v___x_4319_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(v___x_95272__boxed_4327_, v_as_4320_, v_as_x27_4321_, v_b_4322_, v_a_4323_, v___y_4324_, v___y_4325_);
v_res_4328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4328_, 0, _res.v0);
}
lean_dec_ref(v___y_4324_);
lean_dec(v_as_x27_4321_);
lean_dec(v_as_4320_);
return v_res_4328_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(uint8_t v___y_4329_, uint8_t v___x_4330_, lean_object* v_as_4331_, lean_object* v_as_x27_4332_, lean_object* v_b_4333_, lean_object* v_a_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_){
_start:
{
return l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_4329_, v___x_4330_, v_as_x27_4332_, v_b_4333_, v___y_4335_, v___y_4336_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___boxed(lean_object* v___y_4340_, lean_object* v___x_4341_, lean_object* v_as_4342_, lean_object* v_as_x27_4343_, lean_object* v_b_4344_, lean_object* v_a_4345_, lean_object* v___y_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_){
_start:
{
uint8_t v___y_95293__boxed_4349_; uint8_t v___x_95294__boxed_4350_; lean_object* v_res_4351_; 
v___y_95293__boxed_4349_ = lean_unbox(v___y_4340_);
v___x_95294__boxed_4350_ = lean_unbox(v___x_4341_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(v___y_95293__boxed_4349_, v___x_95294__boxed_4350_, v_as_4342_, v_as_x27_4343_, v_b_4344_, v_a_4345_, v___y_4346_, v___y_4347_);
v_res_4351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4351_, 0, _res.v0);
}
lean_dec_ref(v___y_4346_);
lean_dec(v_as_x27_4343_);
lean_dec(v_as_4342_);
return v_res_4351_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(lean_object* v_00_u03b4_4352_, lean_object* v_t_4353_, lean_object* v_k_4354_){
_start:
{
lean_object* v___x_4355_; 
v___x_4355_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_4353_, v_k_4354_);
return v___x_4355_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___boxed(lean_object* v_00_u03b4_4356_, lean_object* v_t_4357_, lean_object* v_k_4358_){
_start:
{
lean_object* v_res_4359_; 
v_res_4359_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(v_00_u03b4_4356_, v_t_4357_, v_k_4358_);
lean_dec(v_k_4358_);
lean_dec(v_t_4357_);
return v_res_4359_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(uint8_t v___x_4360_, lean_object* v_val_4361_, lean_object* v_as_4362_, lean_object* v_as_x27_4363_, lean_object* v_b_4364_, lean_object* v_a_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_){
_start:
{
return l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_4360_, v_val_4361_, v_as_x27_4363_, v_b_4364_, v___y_4366_, v___y_4367_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___boxed(lean_object* v___x_4371_, lean_object* v_val_4372_, lean_object* v_as_4373_, lean_object* v_as_x27_4374_, lean_object* v_b_4375_, lean_object* v_a_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_){
_start:
{
uint8_t v___x_95319__boxed_4380_; lean_object* v_res_4381_; 
v___x_95319__boxed_4380_ = lean_unbox(v___x_4371_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(v___x_95319__boxed_4380_, v_val_4372_, v_as_4373_, v_as_x27_4374_, v_b_4375_, v_a_4376_, v___y_4377_, v___y_4378_);
v_res_4381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4381_, 0, _res.v0);
}
lean_dec_ref(v___y_4377_);
lean_dec(v_as_x27_4374_);
lean_dec(v_as_4373_);
lean_dec_ref(v_val_4372_);
return v_res_4381_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(lean_object* v_as_4382_, lean_object* v_as_x27_4383_, lean_object* v_b_4384_, lean_object* v_a_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_){
_start:
{
return l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4383_, v_b_4384_, v___y_4386_, v___y_4387_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___boxed(lean_object* v_as_4391_, lean_object* v_as_x27_4392_, lean_object* v_b_4393_, lean_object* v_a_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_){
_start:
{
lean_object* v_res_4398_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(v_as_4391_, v_as_x27_4392_, v_b_4393_, v_a_4394_, v___y_4395_, v___y_4396_);
v_res_4398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4398_, 0, _res.v0);
}
lean_dec_ref(v___y_4395_);
lean_dec(v_as_x27_4392_);
lean_dec(v_as_4391_);
return v_res_4398_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(lean_object* v_as_4399_, lean_object* v_as_x27_4400_, lean_object* v_b_4401_, lean_object* v_a_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_){
_start:
{
return l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4400_, v_b_4401_, v___y_4403_, v___y_4404_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___boxed(lean_object* v_as_4408_, lean_object* v_as_x27_4409_, lean_object* v_b_4410_, lean_object* v_a_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_){
_start:
{
lean_object* v_res_4415_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(v_as_4408_, v_as_x27_4409_, v_b_4410_, v_a_4411_, v___y_4412_, v___y_4413_);
v_res_4415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4415_, 0, _res.v0);
}
lean_dec_ref(v___y_4412_);
lean_dec(v_as_x27_4409_);
lean_dec(v_as_4408_);
return v_res_4415_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(lean_object* v_as_4416_, lean_object* v_as_x27_4417_, lean_object* v_b_4418_, lean_object* v_a_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4417_, v_b_4418_, v___y_4420_, v___y_4421_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___boxed(lean_object* v_as_4425_, lean_object* v_as_x27_4426_, lean_object* v_b_4427_, lean_object* v_a_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_, lean_object* v___y_4431_){
_start:
{
lean_object* v_res_4432_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(v_as_4425_, v_as_x27_4426_, v_b_4427_, v_a_4428_, v___y_4429_, v___y_4430_);
v_res_4432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4432_, 0, _res.v0);
}
lean_dec_ref(v___y_4429_);
lean_dec(v_as_x27_4426_);
lean_dec(v_as_4425_);
return v_res_4432_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1(void){
_start:
{
lean_object* v___x_4434_; lean_object* v___x_4435_; 
v___x_4434_ = l_Lean_versionString;
v___x_4435_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4435_, 0, v___x_4434_);
return v___x_4435_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2(void){
_start:
{
lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; 
v___x_4436_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1);
v___x_4437_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0));
v___x_4438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4438_, 0, v___x_4437_);
lean_ctor_set(v___x_4438_, 1, v___x_4436_);
return v___x_4438_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4(void){
_start:
{
lean_object* v___x_4440_; lean_object* v___x_4441_; 
v___x_4440_ = l_Lean_githash;
v___x_4441_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4441_, 0, v___x_4440_);
return v___x_4441_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5(void){
_start:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; 
v___x_4442_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4);
v___x_4443_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__3));
v___x_4444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4444_, 0, v___x_4443_);
lean_ctor_set(v___x_4444_, 1, v___x_4442_);
return v___x_4444_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6(void){
_start:
{
lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; 
v___x_4445_ = lean_box(0);
v___x_4446_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5);
v___x_4447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4447_, 0, v___x_4446_);
lean_ctor_set(v___x_4447_, 1, v___x_4445_);
return v___x_4447_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7(void){
_start:
{
lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; 
v___x_4448_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6);
v___x_4449_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2);
v___x_4450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4450_, 0, v___x_4449_);
lean_ctor_set(v___x_4450_, 1, v___x_4448_);
return v___x_4450_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8(void){
_start:
{
lean_object* v___x_4451_; lean_object* v_leanMeta_4452_; 
v___x_4451_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7);
v_leanMeta_4452_ = l_Lean_Json_mkObj(v___x_4451_);
return v_leanMeta_4452_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18(void){
_start:
{
lean_object* v___x_4472_; lean_object* v_exporterMeta_4473_; 
v___x_4472_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__17));
v_exporterMeta_4473_ = l_Lean_Json_mkObj(v___x_4472_);
return v_exporterMeta_4473_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19(void){
_start:
{
lean_object* v___x_4474_; lean_object* v_formatMeta_4475_; 
v___x_4474_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16));
v_formatMeta_4475_ = l_Lean_Json_mkObj(v___x_4474_);
return v_formatMeta_4475_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22(void){
_start:
{
lean_object* v_exporterMeta_4478_; lean_object* v___x_4479_; lean_object* v___x_4480_; 
v_exporterMeta_4478_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18);
v___x_4479_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__21));
v___x_4480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4480_, 0, v___x_4479_);
lean_ctor_set(v___x_4480_, 1, v_exporterMeta_4478_);
return v___x_4480_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24(void){
_start:
{
lean_object* v_leanMeta_4482_; lean_object* v___x_4483_; lean_object* v___x_4484_; 
v_leanMeta_4482_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8);
v___x_4483_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__23));
v___x_4484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4484_, 0, v___x_4483_);
lean_ctor_set(v___x_4484_, 1, v_leanMeta_4482_);
return v___x_4484_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26(void){
_start:
{
lean_object* v_formatMeta_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; 
v_formatMeta_4486_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19);
v___x_4487_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__25));
v___x_4488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4488_, 0, v___x_4487_);
lean_ctor_set(v___x_4488_, 1, v_formatMeta_4486_);
return v___x_4488_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27(void){
_start:
{
lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; 
v___x_4489_ = lean_box(0);
v___x_4490_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26);
v___x_4491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4491_, 0, v___x_4490_);
lean_ctor_set(v___x_4491_, 1, v___x_4489_);
return v___x_4491_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28(void){
_start:
{
lean_object* v___x_4492_; lean_object* v___x_4493_; lean_object* v___x_4494_; 
v___x_4492_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27);
v___x_4493_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24);
v___x_4494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4494_, 0, v___x_4493_);
lean_ctor_set(v___x_4494_, 1, v___x_4492_);
return v___x_4494_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29(void){
_start:
{
lean_object* v___x_4495_; lean_object* v___x_4496_; lean_object* v___x_4497_; 
v___x_4495_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28);
v___x_4496_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22);
v___x_4497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4497_, 0, v___x_4496_);
lean_ctor_set(v___x_4497_, 1, v___x_4495_);
return v___x_4497_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30(void){
_start:
{
lean_object* v___x_4498_; lean_object* v___x_4499_; 
v___x_4498_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29);
v___x_4499_ = l_Lean_Json_mkObj(v___x_4498_);
return v___x_4499_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31(void){
_start:
{
lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; 
v___x_4500_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30);
v___x_4501_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_4502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4502_, 0, v___x_4501_);
lean_ctor_set(v___x_4502_, 1, v___x_4500_);
return v___x_4502_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32(void){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; 
v___x_4503_ = lean_box(0);
v___x_4504_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31);
v___x_4505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4505_, 0, v___x_4504_);
lean_ctor_set(v___x_4505_, 1, v___x_4503_);
return v___x_4505_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33(void){
_start:
{
lean_object* v___x_4506_; lean_object* v___x_4507_; 
v___x_4506_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32);
v___x_4507_ = l_Lean_Json_mkObj(v___x_4506_);
return v___x_4507_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata(void){
_start:
{
lean_object* v___x_4508_; 
v___x_4508_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33);
return v___x_4508_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__0(void){
_start:
{
lean_object* v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; 
v___x_4509_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_4510_ = l___private_LeanExport_Basic_0__LeanExport_exportMetadata;
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___x_4510_, v___x_4509_);
v___x_4511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4511_, 0, _res.v0);
}
return v___x_4511_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__2(void){
_start:
{
lean_object* v___x_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; 
v___x_4513_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_4514_ = lean_unsigned_to_nat(63u);
v___x_4515_ = lean_unsigned_to_nat(428u);
v___x_4516_ = ((lean_object*)(l_LeanExport_dumpMetadata___closed__1));
v___x_4517_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4518_ = l_mkPanicMessageWithDecl(v___x_4517_, v___x_4516_, v___x_4515_, v___x_4514_, v___x_4513_);
return v___x_4518_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpMetadata(lean_object* v_a_4519_, lean_object* v_a_4520_){
_start:
{
lean_object* v___x_4522_; 
v___x_4522_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__0, &l_LeanExport_dumpMetadata___closed__0_once, _init_l_LeanExport_dumpMetadata___closed__0);
if (lean_ptr_tag(v___x_4522_) == 0)
{
lean_object* v___x_4523_; 
v___x_4523_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__2, &l_LeanExport_dumpMetadata___closed__2_once, _init_l_LeanExport_dumpMetadata___closed__2);
return l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_4523_, v_a_4519_, v_a_4520_);
}
else
{
lean_object* v_a_4526_; lean_object* v_out_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; uint8_t v___x_4535_; 
v_a_4526_ = lean_ctor_get(v___x_4522_, 0);
v_out_4527_ = lean_ctor_get(v_a_4519_, 1);
lean_inc(v_a_4526_);
v___x_4528_ = l_Lean_Json_compress(v_a_4526_);
v___x_4529_ = lean_st_ref_take(v_out_4527_);
v___x_4530_ = l_LeanExport_Scan_writeHeaderLine(v___x_4528_, v___x_4529_);
lean_dec_ref(v___x_4528_);
v___x_4531_ = lean_st_ref_put(v_out_4527_, v___x_4530_);
v___x_4532_ = lean_st_ref_get(v_out_4527_);
v___x_4533_ = lean_unsigned_to_nat(1048576u);
v___x_4534_ = lean_byte_array_size(v___x_4532_);
lean_dec(v___x_4532_);
v___x_4535_ = lean_nat_dec_le(v___x_4533_, v___x_4534_);
if (v___x_4535_ == 0)
{
lean_object* v___x_4536_; lean_object* v___x_4537_; uint8_t v_tag_4538_; 
v___x_4536_ = lean_box(0);
v___x_4537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4537_, 0, v___x_4536_);
lean_ctor_set(v___x_4537_, 1, v_a_4520_);
v_tag_4538_ = 0;
struct lean_results_1 _res = {v___x_4537_, v_tag_4538_};
return _res;
}
else
{
lean_object* v___y_4539_; uint8_t v___y_4540_; 
{
struct lean_results_1 _res = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_4527_);
v___y_4539_ = _res.v0;
v___y_4540_ = _res.v1;
}
if (v___y_4540_ == 0)
{
lean_object* v___x_4541_; uint8_t v_tag_4542_; 
v___x_4541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4541_, 0, v___y_4539_);
lean_ctor_set(v___x_4541_, 1, v_a_4520_);
v_tag_4542_ = 0;
struct lean_results_1 _res = {v___x_4541_, v_tag_4542_};
return _res;
}
else
{
uint8_t v_tag_4543_; 
lean_dec_ref(v_a_4520_);
v_tag_4543_ = 1;
struct lean_results_1 _res = {v___y_4539_, v_tag_4543_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata___boxed(lean_object* v_a_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_){
_start:
{
lean_object* v_res_4547_; 
{
struct lean_results_1 _res = l_LeanExport_dumpMetadata(v_a_4544_, v_a_4545_);
v_res_4547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4547_, 0, _res.v0);
}
lean_dec_ref(v_a_4544_);
return v_res_4547_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(lean_object* v_as_x27_4548_, lean_object* v_b_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_){
_start:
{
if (!lean_is_scalar(v_as_x27_4548_))
{
lean_object* v_head_4555_; lean_object* v_tail_4556_; lean_object* v_visitedNames_4557_; lean_object* v_visitedLevels_4558_; lean_object* v_visitedExprs_4559_; lean_object* v_visitedConstants_4560_; uint8_t v_exportMData_4561_; uint8_t v_exportUnsafe_4562_; uint8_t v_ignoreMissing_4563_; lean_object* v_recursorMap_4564_; lean_object* v___x_4566_; uint8_t v_isShared_4567_; uint8_t v_isSharedCheck_4578_; 
v_head_4555_ = lean_ctor_get(v_as_x27_4548_, 0);
v_tail_4556_ = lean_ctor_get(v_as_x27_4548_, 1);
v_visitedNames_4557_ = lean_ctor_get(v___y_4551_, 0);
v_visitedLevels_4558_ = lean_ctor_get(v___y_4551_, 1);
v_visitedExprs_4559_ = lean_ctor_get(v___y_4551_, 2);
v_visitedConstants_4560_ = lean_ctor_get(v___y_4551_, 3);
v_exportMData_4561_ = lean_ctor_get_uint8(v___y_4551_, sizeof(void*)*6);
v_exportUnsafe_4562_ = lean_ctor_get_uint8(v___y_4551_, sizeof(void*)*6 + 1);
v_ignoreMissing_4563_ = lean_ctor_get_uint8(v___y_4551_, sizeof(void*)*6 + 2);
v_recursorMap_4564_ = lean_ctor_get(v___y_4551_, 5);
v_isSharedCheck_4578_ = !lean_is_exclusive(v___y_4551_);
if (v_isSharedCheck_4578_ == 0)
{
lean_object* v_unused_4579_; 
v_unused_4579_ = lean_ctor_get(v___y_4551_, 4);
lean_dec(v_unused_4579_);
v___x_4566_ = v___y_4551_;
v_isShared_4567_ = v_isSharedCheck_4578_;
goto v_resetjp_4565_;
}
else
{
lean_inc(v_recursorMap_4564_);
lean_inc(v_visitedConstants_4560_);
lean_inc(v_visitedExprs_4559_);
lean_inc(v_visitedLevels_4558_);
lean_inc(v_visitedNames_4557_);
lean_dec(v___y_4551_);
v___x_4566_ = lean_box(0);
v_isShared_4567_ = v_isSharedCheck_4578_;
goto v_resetjp_4565_;
}
v_resetjp_4565_:
{
lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4571_; 
v___x_4568_ = lean_box(0);
v___x_4569_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_4567_ == 0)
{
lean_ctor_set(v___x_4566_, 4, v___x_4569_);
v___x_4571_ = v___x_4566_;
goto v_reusejp_4570_;
}
else
{
lean_object* v_reuseFailAlloc_4577_; 
v_reuseFailAlloc_4577_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4577_, 0, v_visitedNames_4557_);
lean_ctor_set(v_reuseFailAlloc_4577_, 1, v_visitedLevels_4558_);
lean_ctor_set(v_reuseFailAlloc_4577_, 2, v_visitedExprs_4559_);
lean_ctor_set(v_reuseFailAlloc_4577_, 3, v_visitedConstants_4560_);
lean_ctor_set(v_reuseFailAlloc_4577_, 4, v___x_4569_);
lean_ctor_set(v_reuseFailAlloc_4577_, 5, v_recursorMap_4564_);
lean_ctor_set_uint8(v_reuseFailAlloc_4577_, sizeof(void*)*6, v_exportMData_4561_);
lean_ctor_set_uint8(v_reuseFailAlloc_4577_, sizeof(void*)*6 + 1, v_exportUnsafe_4562_);
lean_ctor_set_uint8(v_reuseFailAlloc_4577_, sizeof(void*)*6 + 2, v_ignoreMissing_4563_);
v___x_4571_ = v_reuseFailAlloc_4577_;
goto v_reusejp_4570_;
}
v_reusejp_4570_:
{
lean_object* v___y_4572_; uint8_t v___y_4573_; 
lean_inc(v_head_4555_);
{
struct lean_results_1 _res = l_LeanExport_dumpConstant(v_head_4555_, v___y_4550_, v___x_4571_);
v___y_4572_ = _res.v0;
v___y_4573_ = _res.v1;
}
if (v___y_4573_ == 0)
{
lean_object* v_snd_4574_; 
v_snd_4574_ = lean_ctor_get(v___y_4572_, 1);
lean_inc(v_snd_4574_);
lean_dec(v___y_4572_);
v_as_x27_4548_ = v_tail_4556_;
v_b_4549_ = v___x_4568_;
v___y_4551_ = v_snd_4574_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4572_, v___y_4573_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4553_; uint8_t v_tag_4554_; 
v___x_4553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4553_, 0, v_b_4549_);
lean_ctor_set(v___x_4553_, 1, v___y_4551_);
v_tag_4554_ = 0;
struct lean_results_1 _res = {v___x_4553_, v_tag_4554_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg___boxed(lean_object* v_as_x27_4580_, lean_object* v_b_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_){
_start:
{
lean_object* v_res_4585_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_4580_, v_b_4581_, v___y_4582_, v___y_4583_);
v_res_4585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4585_, 0, _res.v0);
}
lean_dec_ref(v___y_4582_);
lean_dec(v_as_x27_4580_);
return v_res_4585_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpEnv___lam__0(lean_object* v_env_4586_, lean_object* v_cliOptions_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_){
_start:
{
lean_object* v___y_4592_; uint8_t v___y_4593_; 
{
struct lean_results_1 _res = l_LeanExport_initState(v_env_4586_, v_cliOptions_4587_, v___y_4589_, v___y_4590_);
v___y_4592_ = _res.v0;
v___y_4593_ = _res.v1;
}
if (v___y_4593_ == 0)
{
lean_object* v_snd_4594_; lean_object* v___y_4595_; uint8_t v___y_4596_; 
v_snd_4594_ = lean_ctor_get(v___y_4592_, 1);
lean_inc(v_snd_4594_);
lean_dec(v___y_4592_);
{
struct lean_results_1 _res = l_LeanExport_dumpMetadata(v___y_4589_, v_snd_4594_);
v___y_4595_ = _res.v0;
v___y_4596_ = _res.v1;
}
if (v___y_4596_ == 0)
{
lean_object* v_snd_4597_; lean_object* v___x_4598_; lean_object* v___y_4599_; uint8_t v___y_4600_; 
v_snd_4597_ = lean_ctor_get(v___y_4595_, 1);
lean_inc(v_snd_4597_);
lean_dec(v___y_4595_);
v___x_4598_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v___y_4588_, v___x_4598_, v___y_4589_, v_snd_4597_);
v___y_4599_ = _res.v0;
v___y_4600_ = _res.v1;
}
if (v___y_4600_ == 0)
{
lean_object* v_snd_4601_; lean_object* v___x_4603_; uint8_t v_isShared_4604_; uint8_t v_isSharedCheck_4609_; 
v_snd_4601_ = lean_ctor_get(v___y_4599_, 1);
v_isSharedCheck_4609_ = !lean_is_exclusive(v___y_4599_);
if (v_isSharedCheck_4609_ == 0)
{
lean_object* v_unused_4610_; 
v_unused_4610_ = lean_ctor_get(v___y_4599_, 0);
lean_dec(v_unused_4610_);
v___x_4603_ = v___y_4599_;
v_isShared_4604_ = v_isSharedCheck_4609_;
goto v_resetjp_4602_;
}
else
{
lean_inc(v_snd_4601_);
lean_dec(v___y_4599_);
v___x_4603_ = lean_box(0);
v_isShared_4604_ = v_isSharedCheck_4609_;
goto v_resetjp_4602_;
}
v_resetjp_4602_:
{
lean_object* v___x_4606_; 
if (v_isShared_4604_ == 0)
{
lean_ctor_set(v___x_4603_, 0, v___x_4598_);
v___x_4606_ = v___x_4603_;
goto v_reusejp_4605_;
}
else
{
lean_object* v_reuseFailAlloc_4608_; 
v_reuseFailAlloc_4608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4608_, 0, v___x_4598_);
lean_ctor_set(v_reuseFailAlloc_4608_, 1, v_snd_4601_);
v___x_4606_ = v_reuseFailAlloc_4608_;
goto v_reusejp_4605_;
}
v_reusejp_4605_:
{
uint8_t v_tag_4607_; 
v_tag_4607_ = 0;
struct lean_results_1 _res = {v___x_4606_, v_tag_4607_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_4599_, v___y_4600_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4595_, v___y_4596_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4592_, v___y_4593_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0___boxed(lean_object* v_env_4611_, lean_object* v_cliOptions_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_, lean_object* v___y_4615_, lean_object* v___y_4616_){
_start:
{
lean_object* v_res_4617_; 
{
struct lean_results_1 _res = l_LeanExport_dumpEnv___lam__0(v_env_4611_, v_cliOptions_4612_, v___y_4613_, v___y_4614_, v___y_4615_);
v_res_4617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4617_, 0, _res.v0);
}
lean_dec_ref(v___y_4614_);
lean_dec(v___y_4613_);
lean_dec(v_cliOptions_4612_);
lean_dec_ref(v_env_4611_);
return v_res_4617_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(lean_object* v_a_4618_, lean_object* v_a_4619_){
_start:
{
if (!lean_is_scalar(v_a_4618_))
{
lean_object* v_head_4621_; lean_object* v_tail_4622_; lean_object* v___x_4624_; uint8_t v_isShared_4625_; uint8_t v_isSharedCheck_4631_; 
v_head_4621_ = lean_ctor_get(v_a_4618_, 0);
v_tail_4622_ = lean_ctor_get(v_a_4618_, 1);
v_isSharedCheck_4631_ = !lean_is_exclusive(v_a_4618_);
if (v_isSharedCheck_4631_ == 0)
{
v___x_4624_ = v_a_4618_;
v_isShared_4625_ = v_isSharedCheck_4631_;
goto v_resetjp_4623_;
}
else
{
lean_inc(v_tail_4622_);
lean_inc(v_head_4621_);
lean_dec(v_a_4618_);
v___x_4624_ = lean_box(0);
v_isShared_4625_ = v_isSharedCheck_4631_;
goto v_resetjp_4623_;
}
v_resetjp_4623_:
{
lean_object* v_fst_4626_; lean_object* v___x_4628_; 
v_fst_4626_ = lean_ctor_get(v_head_4621_, 0);
lean_inc(v_fst_4626_);
lean_dec(v_head_4621_);
if (v_isShared_4625_ == 0)
{
lean_ctor_set(v___x_4624_, 1, v_a_4619_);
lean_ctor_set(v___x_4624_, 0, v_fst_4626_);
v___x_4628_ = v___x_4624_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4630_; 
v_reuseFailAlloc_4630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4630_, 0, v_fst_4626_);
lean_ctor_set(v_reuseFailAlloc_4630_, 1, v_a_4619_);
v___x_4628_ = v_reuseFailAlloc_4630_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
v_a_4618_ = v_tail_4622_;
v_a_4619_ = v___x_4628_;
goto _start;
}
}
}
else
{
lean_object* v___x_4620_; 
v___x_4620_ = l_List_reverse___redArg(v_a_4619_);
return v___x_4620_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_dumpEnv(lean_object* v_env_4632_, lean_object* v_constants_x3f_4633_, lean_object* v_cliOptions_4634_){
_start:
{
lean_object* v___y_4637_; 
if (!lean_is_scalar(v_constants_x3f_4633_))
{
lean_object* v_val_4645_; 
v_val_4645_ = lean_ctor_get(v_constants_x3f_4633_, 0);
lean_inc(v_val_4645_);
lean_dec_ref_known(v_constants_x3f_4633_, 1);
v___y_4637_ = v_val_4645_;
goto v___jp_4636_;
}
else
{
lean_object* v___x_4641_; lean_object* v___x_4642_; lean_object* v___x_4643_; lean_object* v___x_4644_; 
v___x_4641_ = l_Lean_Environment_constants(v_env_4632_);
v___x_4642_ = l_Lean_ConstMap_toList(v___x_4641_);
v___x_4643_ = lean_box(0);
v___x_4644_ = l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(v___x_4642_, v___x_4643_);
v___y_4637_ = v___x_4644_;
goto v___jp_4636_;
}
v___jp_4636_:
{
lean_object* v___f_4638_; 
lean_inc_ref(v_env_4632_);
v___f_4638_ = lean_alloc_closure((void*)(l_LeanExport_dumpEnv___lam__0___boxed), 6, 3);
lean_closure_set(v___f_4638_, 0, v_env_4632_);
lean_closure_set(v___f_4638_, 1, v_cliOptions_4634_);
lean_closure_set(v___f_4638_, 2, v___y_4637_);
return l_LeanExport_M_run___redArg(v_env_4632_, v___f_4638_);
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___boxed(lean_object* v_env_4646_, lean_object* v_constants_x3f_4647_, lean_object* v_cliOptions_4648_, lean_object* v_a_4649_){
_start:
{
lean_object* v_res_4650_; 
{
struct lean_results_1 _res = l_LeanExport_dumpEnv(v_env_4646_, v_constants_x3f_4647_, v_cliOptions_4648_);
v_res_4650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4650_, 0, _res.v0);
}
return v_res_4650_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(lean_object* v_as_4651_, lean_object* v_as_x27_4652_, lean_object* v_b_4653_, lean_object* v_a_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_){
_start:
{
return l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_4652_, v_b_4653_, v___y_4655_, v___y_4656_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___boxed(lean_object* v_as_4660_, lean_object* v_as_x27_4661_, lean_object* v_b_4662_, lean_object* v_a_4663_, lean_object* v___y_4664_, lean_object* v___y_4665_, lean_object* v___y_4666_){
_start:
{
lean_object* v_res_4667_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(v_as_4660_, v_as_x27_4661_, v_b_4662_, v_a_4663_, v___y_4664_, v___y_4665_);
v_res_4667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4667_, 0, _res.v0);
}
lean_dec_ref(v___y_4664_);
lean_dec(v_as_x27_4661_);
lean_dec(v_as_4660_);
return v_res_4667_;
}
}
lean_object* runtime_initialize_Lean(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_LeanExport_Scan_Writer(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_LeanExport_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_LeanExport_Scan_Writer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_LeanExport_Basic_0__LeanExport_chunkSize = _init_l___private_LeanExport_Basic_0__LeanExport_chunkSize();
lean_mark_persistent(l___private_LeanExport_Basic_0__LeanExport_chunkSize);
l___private_LeanExport_Basic_0__LeanExport_exportMetadata = _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata();
lean_mark_persistent(l___private_LeanExport_Basic_0__LeanExport_exportMetadata);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_LeanExport_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* initialize_LeanExport_Scan_Writer(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanExport_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanExport_Scan_Writer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_LeanExport_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_LeanExport_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_LeanExport_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
