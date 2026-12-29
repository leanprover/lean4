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
lean_object* l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_emit(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_M_run(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_any___at___00LeanExport_initState_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "--ignore-missing"};
static const lean_object* l_List_any___at___00LeanExport_initState_spec__2___closed__0 = (const lean_object*)&l_List_any___at___00LeanExport_initState_spec__2___closed__0_value;
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__2___boxed(lean_object*);
static const lean_string_object l_List_any___at___00LeanExport_initState_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "--export-mdata"};
static const lean_object* l_List_any___at___00LeanExport_initState_spec__0___closed__0 = (const lean_object*)&l_List_any___at___00LeanExport_initState_spec__0___closed__0_value;
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_any___at___00LeanExport_initState_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "--export-unsafe"};
static const lean_object* l_List_any___at___00LeanExport_initState_spec__1___closed__0 = (const lean_object*)&l_List_any___at___00LeanExport_initState_spec__1___closed__0_value;
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__1___boxed(lean_object*);
static const lean_closure_object l_LeanExport_initState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_LeanExport_initState___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_LeanExport_initState___closed__0 = (const lean_object*)&l_LeanExport_initState___closed__0_value;
LEAN_EXPORT lean_object* l_LeanExport_initState(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_initState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.LeanExport.Basic.0.LeanExport.dumpLevel"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0_value;
static lean_once_cell_t l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1;
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__5(lean_object*);
static lean_once_cell_t l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 135, .m_capacity = 135, .m_length = 134, .m_data = "assertion violation: ((!ctorVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1558.0 ).exportUnsafe)\n          "};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected a `ConstantInfo.ctorInfo`."};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_LeanExport_dumpExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExpr___closed__0;
static lean_once_cell_t l_LeanExport_dumpExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExpr___closed__1;
static const lean_string_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1 = (const lean_object*)&l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(lean_object*, lean_object*);
static const lean_string_object l_LeanExport_dumpExprAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "LeanExport.dumpExprAux"};
static const lean_object* l_LeanExport_dumpExprAux___closed__0 = (const lean_object*)&l_LeanExport_dumpExprAux___closed__0_value;
static lean_once_cell_t l_LeanExport_dumpExprAux___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExprAux___closed__1;
static const lean_string_object l_LeanExport_dumpExprAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "cannot export free variables or metavariables"};
static const lean_object* l_LeanExport_dumpExprAux___closed__2 = (const lean_object*)&l_LeanExport_dumpExprAux___closed__2_value;
static lean_once_cell_t l_LeanExport_dumpExprAux___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_dumpExprAux___closed__3;
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut(lean_object* v_out_89_){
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
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut___boxed(lean_object* v_out_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_97_);
lean_dec(v_out_97_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_emit(lean_object* v_f_100_, lean_object* v_a_101_, lean_object* v_a_102_){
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
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = lean_box(0);
v___x_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v_a_102_);
v___x_114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_114_, 0, v___x_113_);
return v___x_114_;
}
else
{
lean_object* v___x_115_; 
v___x_115_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_104_);
if (lean_ptr_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_124_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
v_isSharedCheck_124_ = !lean_is_exclusive(v___x_115_);
if (v_isSharedCheck_124_ == 0)
{
v___x_118_ = v___x_115_;
v_isShared_119_ = v_isSharedCheck_124_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_a_116_);
lean_dec(v___x_115_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_124_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v___x_120_; lean_object* v___x_122_; 
v___x_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_120_, 0, v_a_116_);
lean_ctor_set(v___x_120_, 1, v_a_102_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 0, v___x_120_);
v___x_122_ = v___x_118_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_120_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
return v___x_122_;
}
}
}
else
{
lean_object* v_a_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_132_; 
lean_dec_ref(v_a_102_);
v_a_125_ = lean_ctor_get(v___x_115_, 0);
v_isSharedCheck_132_ = !lean_is_exclusive(v___x_115_);
if (v_isSharedCheck_132_ == 0)
{
v___x_127_ = v___x_115_;
v_isShared_128_ = v_isSharedCheck_132_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_a_125_);
lean_dec(v___x_115_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_132_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
lean_object* v___x_130_; 
if (v_isShared_128_ == 0)
{
v___x_130_ = v___x_127_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_a_125_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_emit___boxed(lean_object* v_f_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l___private_LeanExport_Basic_0__LeanExport_emit(v_f_133_, v_a_134_, v_a_135_);
lean_dec_ref(v_a_134_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(lean_object* v_a_138_, lean_object* v_b_139_, lean_object* v_x_140_){
_start:
{
if (!lean_is_scalar(v_x_140_))
{
lean_object* v_key_141_; lean_object* v_value_142_; lean_object* v_tail_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_155_; 
v_key_141_ = lean_ctor_get(v_x_140_, 0);
v_value_142_ = lean_ctor_get(v_x_140_, 1);
v_tail_143_ = lean_ctor_get(v_x_140_, 2);
v_isSharedCheck_155_ = !lean_is_exclusive(v_x_140_);
if (v_isSharedCheck_155_ == 0)
{
v___x_145_ = v_x_140_;
v_isShared_146_ = v_isSharedCheck_155_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_tail_143_);
lean_inc(v_value_142_);
lean_inc(v_key_141_);
lean_dec(v_x_140_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_155_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
uint8_t v___x_147_; 
v___x_147_ = lean_name_eq(v_key_141_, v_a_138_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_150_; 
v___x_148_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_138_, v_b_139_, v_tail_143_);
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 2, v___x_148_);
v___x_150_ = v___x_145_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_key_141_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_value_142_);
lean_ctor_set(v_reuseFailAlloc_151_, 2, v___x_148_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
else
{
lean_object* v___x_153_; 
lean_dec(v_value_142_);
lean_dec(v_key_141_);
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 1, v_b_139_);
lean_ctor_set(v___x_145_, 0, v_a_138_);
v___x_153_ = v___x_145_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_a_138_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v_b_139_);
lean_ctor_set(v_reuseFailAlloc_154_, 2, v_tail_143_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
else
{
lean_dec(v_b_139_);
lean_dec(v_a_138_);
return v_x_140_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_156_, lean_object* v_x_157_){
_start:
{
if (!lean_is_scalar(v_x_157_))
{
lean_object* v_key_158_; lean_object* v_value_159_; lean_object* v_tail_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_186_; 
v_key_158_ = lean_ctor_get(v_x_157_, 0);
v_value_159_ = lean_ctor_get(v_x_157_, 1);
v_tail_160_ = lean_ctor_get(v_x_157_, 2);
v_isSharedCheck_186_ = !lean_is_exclusive(v_x_157_);
if (v_isSharedCheck_186_ == 0)
{
v___x_162_ = v_x_157_;
v_isShared_163_ = v_isSharedCheck_186_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_tail_160_);
lean_inc(v_value_159_);
lean_inc(v_key_158_);
lean_dec(v_x_157_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_186_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_164_; uint64_t v___y_166_; 
v___x_164_ = lean_array_get_size(v_x_156_);
if (lean_obj_tag(v_key_158_) == 0)
{
uint64_t v___x_184_; 
v___x_184_ = 1723ULL;
v___y_166_ = v___x_184_;
goto v___jp_165_;
}
else
{
uint64_t v_hash_185_; 
v_hash_185_ = lean_ctor_get_uint64(v_key_158_, sizeof(void*)*2);
v___y_166_ = v_hash_185_;
goto v___jp_165_;
}
v___jp_165_:
{
uint64_t v___x_167_; uint64_t v___x_168_; uint64_t v_fold_169_; uint64_t v___x_170_; uint64_t v___x_171_; uint64_t v___x_172_; size_t v___x_173_; size_t v___x_174_; size_t v___x_175_; size_t v___x_176_; size_t v___x_177_; lean_object* v___x_178_; lean_object* v___x_180_; 
v___x_167_ = 32ULL;
v___x_168_ = lean_uint64_shift_right(v___y_166_, v___x_167_);
v_fold_169_ = lean_uint64_xor(v___y_166_, v___x_168_);
v___x_170_ = 16ULL;
v___x_171_ = lean_uint64_shift_right(v_fold_169_, v___x_170_);
v___x_172_ = lean_uint64_xor(v_fold_169_, v___x_171_);
v___x_173_ = lean_uint64_to_usize(v___x_172_);
v___x_174_ = lean_usize_of_nat(v___x_164_);
v___x_175_ = ((size_t)1ULL);
v___x_176_ = lean_usize_sub(v___x_174_, v___x_175_);
v___x_177_ = lean_usize_land(v___x_173_, v___x_176_);
v___x_178_ = lean_array_uget_borrowed(v_x_156_, v___x_177_);
lean_inc(v___x_178_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 2, v___x_178_);
v___x_180_ = v___x_162_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v_key_158_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v_value_159_);
lean_ctor_set(v_reuseFailAlloc_183_, 2, v___x_178_);
v___x_180_ = v_reuseFailAlloc_183_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
lean_object* v___x_181_; 
v___x_181_ = lean_array_uset(v_x_156_, v___x_177_, v___x_180_);
v_x_156_ = v___x_181_;
v_x_157_ = v_tail_160_;
goto _start;
}
}
}
}
else
{
return v_x_156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(lean_object* v_i_187_, lean_object* v_source_188_, lean_object* v_target_189_){
_start:
{
lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_190_ = lean_array_get_size(v_source_188_);
v___x_191_ = lean_nat_dec_lt(v_i_187_, v___x_190_);
if (v___x_191_ == 0)
{
lean_dec_ref(v_source_188_);
lean_dec(v_i_187_);
return v_target_189_;
}
else
{
lean_object* v_xs_192_; lean_object* v_es_193_; lean_object* v___x_194_; lean_object* v_source_195_; lean_object* v_target_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v_xs_192_ = lean_ensure_exclusive_array(v_source_188_);
v_es_193_ = lean_array_fget_borrowed(v_xs_192_, v_i_187_);
v___x_194_ = lean_box(0);
v_source_195_ = lean_array_fset_exclusive_no_dec(v_xs_192_, v_i_187_, v___x_194_);
v_target_196_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_target_189_, v_es_193_);
v___x_197_ = lean_unsigned_to_nat(1u);
v___x_198_ = lean_nat_add(v_i_187_, v___x_197_);
lean_dec(v_i_187_);
v_i_187_ = v___x_198_;
v_source_188_ = v_source_195_;
v_target_189_ = v_target_196_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(lean_object* v_data_200_){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v_nbuckets_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_201_ = lean_array_get_size(v_data_200_);
v___x_202_ = lean_unsigned_to_nat(2u);
v_nbuckets_203_ = lean_nat_mul(v___x_201_, v___x_202_);
v___x_204_ = lean_unsigned_to_nat(0u);
v___x_205_ = lean_box(0);
v___x_206_ = lean_mk_array(v_nbuckets_203_, v___x_205_);
v___x_207_ = lean_array_propagate_mark(v_data_200_, v___x_206_);
v___x_208_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v___x_204_, v_data_200_, v___x_207_);
return v___x_208_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(lean_object* v_a_209_, lean_object* v_x_210_){
_start:
{
if (!lean_is_scalar(v_x_210_))
{
lean_object* v_key_212_; lean_object* v_tail_213_; uint8_t v___x_214_; 
v_key_212_ = lean_ctor_get(v_x_210_, 0);
v_tail_213_ = lean_ctor_get(v_x_210_, 2);
v___x_214_ = lean_name_eq(v_key_212_, v_a_209_);
if (v___x_214_ == 0)
{
v_x_210_ = v_tail_213_;
goto _start;
}
else
{
return v___x_214_;
}
}
else
{
uint8_t v___x_211_; 
v___x_211_ = 0;
return v___x_211_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg___boxed(lean_object* v_a_216_, lean_object* v_x_217_){
_start:
{
uint8_t v_res_218_; lean_object* v_r_219_; 
v_res_218_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_216_, v_x_217_);
lean_dec(v_x_217_);
lean_dec(v_a_216_);
v_r_219_ = lean_box(v_res_218_);
return v_r_219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(lean_object* v_m_220_, lean_object* v_a_221_, lean_object* v_b_222_){
_start:
{
lean_object* v_size_223_; lean_object* v_buckets_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_270_; 
v_size_223_ = lean_ctor_get(v_m_220_, 0);
v_buckets_224_ = lean_ctor_get(v_m_220_, 1);
v_isSharedCheck_270_ = !lean_is_exclusive(v_m_220_);
if (v_isSharedCheck_270_ == 0)
{
v___x_226_ = v_m_220_;
v_isShared_227_ = v_isSharedCheck_270_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_buckets_224_);
lean_inc(v_size_223_);
lean_dec(v_m_220_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_270_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_228_; uint64_t v___y_230_; 
v___x_228_ = lean_array_get_size(v_buckets_224_);
if (lean_obj_tag(v_a_221_) == 0)
{
uint64_t v___x_268_; 
v___x_268_ = 1723ULL;
v___y_230_ = v___x_268_;
goto v___jp_229_;
}
else
{
uint64_t v_hash_269_; 
v_hash_269_ = lean_ctor_get_uint64(v_a_221_, sizeof(void*)*2);
v___y_230_ = v_hash_269_;
goto v___jp_229_;
}
v___jp_229_:
{
uint64_t v___x_231_; uint64_t v___x_232_; uint64_t v_fold_233_; uint64_t v___x_234_; uint64_t v___x_235_; uint64_t v___x_236_; size_t v___x_237_; size_t v___x_238_; size_t v___x_239_; size_t v___x_240_; size_t v___x_241_; lean_object* v_bkt_242_; uint8_t v___x_243_; 
v___x_231_ = 32ULL;
v___x_232_ = lean_uint64_shift_right(v___y_230_, v___x_231_);
v_fold_233_ = lean_uint64_xor(v___y_230_, v___x_232_);
v___x_234_ = 16ULL;
v___x_235_ = lean_uint64_shift_right(v_fold_233_, v___x_234_);
v___x_236_ = lean_uint64_xor(v_fold_233_, v___x_235_);
v___x_237_ = lean_uint64_to_usize(v___x_236_);
v___x_238_ = lean_usize_of_nat(v___x_228_);
v___x_239_ = ((size_t)1ULL);
v___x_240_ = lean_usize_sub(v___x_238_, v___x_239_);
v___x_241_ = lean_usize_land(v___x_237_, v___x_240_);
v_bkt_242_ = lean_array_uget_borrowed(v_buckets_224_, v___x_241_);
v___x_243_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_221_, v_bkt_242_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; lean_object* v_size_x27_245_; lean_object* v___x_246_; lean_object* v_buckets_x27_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_244_ = lean_unsigned_to_nat(1u);
v_size_x27_245_ = lean_nat_add(v_size_223_, v___x_244_);
lean_dec(v_size_223_);
lean_inc(v_bkt_242_);
v___x_246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_246_, 0, v_a_221_);
lean_ctor_set(v___x_246_, 1, v_b_222_);
lean_ctor_set(v___x_246_, 2, v_bkt_242_);
v_buckets_x27_247_ = lean_array_uset(v_buckets_224_, v___x_241_, v___x_246_);
v___x_248_ = lean_unsigned_to_nat(4u);
v___x_249_ = lean_nat_mul(v_size_x27_245_, v___x_248_);
v___x_250_ = lean_unsigned_to_nat(3u);
v___x_251_ = lean_nat_div(v___x_249_, v___x_250_);
lean_dec(v___x_249_);
v___x_252_ = lean_array_get_size(v_buckets_x27_247_);
v___x_253_ = lean_nat_dec_le(v___x_251_, v___x_252_);
lean_dec(v___x_251_);
if (v___x_253_ == 0)
{
lean_object* v_val_254_; lean_object* v___x_256_; 
v_val_254_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_buckets_x27_247_);
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 1, v_val_254_);
lean_ctor_set(v___x_226_, 0, v_size_x27_245_);
v___x_256_ = v___x_226_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_size_x27_245_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_val_254_);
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
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 1, v_buckets_x27_247_);
lean_ctor_set(v___x_226_, 0, v_size_x27_245_);
v___x_259_ = v___x_226_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_size_x27_245_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_buckets_x27_247_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
else
{
lean_object* v___x_261_; lean_object* v_buckets_x27_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_266_; 
lean_inc(v_bkt_242_);
v___x_261_ = lean_box(0);
v_buckets_x27_262_ = lean_array_uset(v_buckets_224_, v___x_241_, v___x_261_);
v___x_263_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_221_, v_b_222_, v_bkt_242_);
v___x_264_ = lean_array_uset(v_buckets_x27_262_, v___x_241_, v___x_263_);
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 1, v___x_264_);
v___x_266_ = v___x_226_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_size_223_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v___x_264_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(lean_object* v_a_271_, lean_object* v_b_272_, lean_object* v_x_273_){
_start:
{
if (!lean_is_scalar(v_x_273_))
{
lean_object* v_key_274_; lean_object* v_value_275_; lean_object* v_tail_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_288_; 
v_key_274_ = lean_ctor_get(v_x_273_, 0);
v_value_275_ = lean_ctor_get(v_x_273_, 1);
v_tail_276_ = lean_ctor_get(v_x_273_, 2);
v_isSharedCheck_288_ = !lean_is_exclusive(v_x_273_);
if (v_isSharedCheck_288_ == 0)
{
v___x_278_ = v_x_273_;
v_isShared_279_ = v_isSharedCheck_288_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_tail_276_);
lean_inc(v_value_275_);
lean_inc(v_key_274_);
lean_dec(v_x_273_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_288_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
uint8_t v___x_280_; 
v___x_280_ = lean_level_eq(v_key_274_, v_a_271_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_281_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_271_, v_b_272_, v_tail_276_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 2, v___x_281_);
v___x_283_ = v___x_278_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v_key_274_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_value_275_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v___x_281_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
else
{
lean_object* v___x_286_; 
lean_dec(v_value_275_);
lean_dec(v_key_274_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_b_272_);
lean_ctor_set(v___x_278_, 0, v_a_271_);
v___x_286_ = v___x_278_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_a_271_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v_b_272_);
lean_ctor_set(v_reuseFailAlloc_287_, 2, v_tail_276_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
return v___x_286_;
}
}
}
}
else
{
lean_dec(v_b_272_);
lean_dec(v_a_271_);
return v_x_273_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(lean_object* v_x_289_, lean_object* v_x_290_){
_start:
{
if (!lean_is_scalar(v_x_290_))
{
lean_object* v_key_291_; lean_object* v_value_292_; lean_object* v_tail_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_316_; 
v_key_291_ = lean_ctor_get(v_x_290_, 0);
v_value_292_ = lean_ctor_get(v_x_290_, 1);
v_tail_293_ = lean_ctor_get(v_x_290_, 2);
v_isSharedCheck_316_ = !lean_is_exclusive(v_x_290_);
if (v_isSharedCheck_316_ == 0)
{
v___x_295_ = v_x_290_;
v_isShared_296_ = v_isSharedCheck_316_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_tail_293_);
lean_inc(v_value_292_);
lean_inc(v_key_291_);
lean_dec(v_x_290_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_316_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___x_297_; uint64_t v___x_298_; uint64_t v___x_299_; uint64_t v___x_300_; uint64_t v_fold_301_; uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; size_t v___x_305_; size_t v___x_306_; size_t v___x_307_; size_t v___x_308_; size_t v___x_309_; lean_object* v___x_310_; lean_object* v___x_312_; 
v___x_297_ = lean_array_get_size(v_x_289_);
v___x_298_ = l_Lean_Level_hash(v_key_291_);
v___x_299_ = 32ULL;
v___x_300_ = lean_uint64_shift_right(v___x_298_, v___x_299_);
v_fold_301_ = lean_uint64_xor(v___x_298_, v___x_300_);
v___x_302_ = 16ULL;
v___x_303_ = lean_uint64_shift_right(v_fold_301_, v___x_302_);
v___x_304_ = lean_uint64_xor(v_fold_301_, v___x_303_);
v___x_305_ = lean_uint64_to_usize(v___x_304_);
v___x_306_ = lean_usize_of_nat(v___x_297_);
v___x_307_ = ((size_t)1ULL);
v___x_308_ = lean_usize_sub(v___x_306_, v___x_307_);
v___x_309_ = lean_usize_land(v___x_305_, v___x_308_);
v___x_310_ = lean_array_uget_borrowed(v_x_289_, v___x_309_);
lean_inc(v___x_310_);
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 2, v___x_310_);
v___x_312_ = v___x_295_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_key_291_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_value_292_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v___x_310_);
v___x_312_ = v_reuseFailAlloc_315_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_313_; 
v___x_313_ = lean_array_uset(v_x_289_, v___x_309_, v___x_312_);
v_x_289_ = v___x_313_;
v_x_290_ = v_tail_293_;
goto _start;
}
}
}
else
{
return v_x_289_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(lean_object* v_i_317_, lean_object* v_source_318_, lean_object* v_target_319_){
_start:
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = lean_array_get_size(v_source_318_);
v___x_321_ = lean_nat_dec_lt(v_i_317_, v___x_320_);
if (v___x_321_ == 0)
{
lean_dec_ref(v_source_318_);
lean_dec(v_i_317_);
return v_target_319_;
}
else
{
lean_object* v_xs_322_; lean_object* v_es_323_; lean_object* v___x_324_; lean_object* v_source_325_; lean_object* v_target_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v_xs_322_ = lean_ensure_exclusive_array(v_source_318_);
v_es_323_ = lean_array_fget_borrowed(v_xs_322_, v_i_317_);
v___x_324_ = lean_box(0);
v_source_325_ = lean_array_fset_exclusive_no_dec(v_xs_322_, v_i_317_, v___x_324_);
v_target_326_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_target_319_, v_es_323_);
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = lean_nat_add(v_i_317_, v___x_327_);
lean_dec(v_i_317_);
v_i_317_ = v___x_328_;
v_source_318_ = v_source_325_;
v_target_319_ = v_target_326_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(lean_object* v_data_330_){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v_nbuckets_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_331_ = lean_array_get_size(v_data_330_);
v___x_332_ = lean_unsigned_to_nat(2u);
v_nbuckets_333_ = lean_nat_mul(v___x_331_, v___x_332_);
v___x_334_ = lean_unsigned_to_nat(0u);
v___x_335_ = lean_box(0);
v___x_336_ = lean_mk_array(v_nbuckets_333_, v___x_335_);
v___x_337_ = lean_array_propagate_mark(v_data_330_, v___x_336_);
v___x_338_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v___x_334_, v_data_330_, v___x_337_);
return v___x_338_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(lean_object* v_a_339_, lean_object* v_x_340_){
_start:
{
if (!lean_is_scalar(v_x_340_))
{
lean_object* v_key_342_; lean_object* v_tail_343_; uint8_t v___x_344_; 
v_key_342_ = lean_ctor_get(v_x_340_, 0);
v_tail_343_ = lean_ctor_get(v_x_340_, 2);
v___x_344_ = lean_level_eq(v_key_342_, v_a_339_);
if (v___x_344_ == 0)
{
v_x_340_ = v_tail_343_;
goto _start;
}
else
{
return v___x_344_;
}
}
else
{
uint8_t v___x_341_; 
v___x_341_ = 0;
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg___boxed(lean_object* v_a_346_, lean_object* v_x_347_){
_start:
{
uint8_t v_res_348_; lean_object* v_r_349_; 
v_res_348_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_346_, v_x_347_);
lean_dec(v_x_347_);
lean_dec(v_a_346_);
v_r_349_ = lean_box(v_res_348_);
return v_r_349_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(lean_object* v_m_350_, lean_object* v_a_351_, lean_object* v_b_352_){
_start:
{
lean_object* v_size_353_; lean_object* v_buckets_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_397_; 
v_size_353_ = lean_ctor_get(v_m_350_, 0);
v_buckets_354_ = lean_ctor_get(v_m_350_, 1);
v_isSharedCheck_397_ = !lean_is_exclusive(v_m_350_);
if (v_isSharedCheck_397_ == 0)
{
v___x_356_ = v_m_350_;
v_isShared_357_ = v_isSharedCheck_397_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_buckets_354_);
lean_inc(v_size_353_);
lean_dec(v_m_350_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_397_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_358_; uint64_t v___x_359_; uint64_t v___x_360_; uint64_t v___x_361_; uint64_t v_fold_362_; uint64_t v___x_363_; uint64_t v___x_364_; uint64_t v___x_365_; size_t v___x_366_; size_t v___x_367_; size_t v___x_368_; size_t v___x_369_; size_t v___x_370_; lean_object* v_bkt_371_; uint8_t v___x_372_; 
v___x_358_ = lean_array_get_size(v_buckets_354_);
v___x_359_ = l_Lean_Level_hash(v_a_351_);
v___x_360_ = 32ULL;
v___x_361_ = lean_uint64_shift_right(v___x_359_, v___x_360_);
v_fold_362_ = lean_uint64_xor(v___x_359_, v___x_361_);
v___x_363_ = 16ULL;
v___x_364_ = lean_uint64_shift_right(v_fold_362_, v___x_363_);
v___x_365_ = lean_uint64_xor(v_fold_362_, v___x_364_);
v___x_366_ = lean_uint64_to_usize(v___x_365_);
v___x_367_ = lean_usize_of_nat(v___x_358_);
v___x_368_ = ((size_t)1ULL);
v___x_369_ = lean_usize_sub(v___x_367_, v___x_368_);
v___x_370_ = lean_usize_land(v___x_366_, v___x_369_);
v_bkt_371_ = lean_array_uget_borrowed(v_buckets_354_, v___x_370_);
v___x_372_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_351_, v_bkt_371_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; lean_object* v_size_x27_374_; lean_object* v___x_375_; lean_object* v_buckets_x27_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_373_ = lean_unsigned_to_nat(1u);
v_size_x27_374_ = lean_nat_add(v_size_353_, v___x_373_);
lean_dec(v_size_353_);
lean_inc(v_bkt_371_);
v___x_375_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_375_, 0, v_a_351_);
lean_ctor_set(v___x_375_, 1, v_b_352_);
lean_ctor_set(v___x_375_, 2, v_bkt_371_);
v_buckets_x27_376_ = lean_array_uset(v_buckets_354_, v___x_370_, v___x_375_);
v___x_377_ = lean_unsigned_to_nat(4u);
v___x_378_ = lean_nat_mul(v_size_x27_374_, v___x_377_);
v___x_379_ = lean_unsigned_to_nat(3u);
v___x_380_ = lean_nat_div(v___x_378_, v___x_379_);
lean_dec(v___x_378_);
v___x_381_ = lean_array_get_size(v_buckets_x27_376_);
v___x_382_ = lean_nat_dec_le(v___x_380_, v___x_381_);
lean_dec(v___x_380_);
if (v___x_382_ == 0)
{
lean_object* v_val_383_; lean_object* v___x_385_; 
v_val_383_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_buckets_x27_376_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 1, v_val_383_);
lean_ctor_set(v___x_356_, 0, v_size_x27_374_);
v___x_385_ = v___x_356_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v_size_x27_374_);
lean_ctor_set(v_reuseFailAlloc_386_, 1, v_val_383_);
v___x_385_ = v_reuseFailAlloc_386_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
return v___x_385_;
}
}
else
{
lean_object* v___x_388_; 
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 1, v_buckets_x27_376_);
lean_ctor_set(v___x_356_, 0, v_size_x27_374_);
v___x_388_ = v___x_356_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_size_x27_374_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v_buckets_x27_376_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
else
{
lean_object* v___x_390_; lean_object* v_buckets_x27_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_395_; 
lean_inc(v_bkt_371_);
v___x_390_ = lean_box(0);
v_buckets_x27_391_ = lean_array_uset(v_buckets_354_, v___x_370_, v___x_390_);
v___x_392_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_351_, v_b_352_, v_bkt_371_);
v___x_393_ = lean_array_uset(v_buckets_x27_391_, v___x_370_, v___x_392_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 1, v___x_393_);
v___x_395_ = v___x_356_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_size_353_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v___x_393_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
}
}
}
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_box(0);
v___x_399_ = lean_unsigned_to_nat(524288u);
v___x_400_ = lean_mk_array(v___x_399_, v___x_398_);
return v___x_400_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_401_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__0, &l_LeanExport_M_run___redArg___closed__0_once, _init_l_LeanExport_M_run___redArg___closed__0);
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
lean_ctor_set(v___x_403_, 1, v___x_401_);
return v___x_403_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_404_ = lean_unsigned_to_nat(0u);
v___x_405_ = lean_box(0);
v___x_406_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__1, &l_LeanExport_M_run___redArg___closed__1_once, _init_l_LeanExport_M_run___redArg___closed__1);
v___x_407_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v___x_406_, v___x_405_, v___x_404_);
return v___x_407_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = lean_box(0);
v___x_409_ = lean_unsigned_to_nat(2048u);
v___x_410_ = lean_mk_array(v___x_409_, v___x_408_);
return v___x_410_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__4(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_411_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__3, &l_LeanExport_M_run___redArg___closed__3_once, _init_l_LeanExport_M_run___redArg___closed__3);
v___x_412_ = lean_unsigned_to_nat(0u);
v___x_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_413_, 0, v___x_412_);
lean_ctor_set(v___x_413_, 1, v___x_411_);
return v___x_413_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__5(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_414_ = lean_unsigned_to_nat(0u);
v___x_415_ = lean_box(0);
v___x_416_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__4, &l_LeanExport_M_run___redArg___closed__4_once, _init_l_LeanExport_M_run___redArg___closed__4);
v___x_417_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v___x_416_, v___x_415_, v___x_414_);
return v___x_417_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__6(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_418_ = lean_box(0);
v___x_419_ = lean_unsigned_to_nat(16777216u);
v___x_420_ = lean_mk_array(v___x_419_, v___x_418_);
return v___x_420_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__7(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_421_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__6, &l_LeanExport_M_run___redArg___closed__6_once, _init_l_LeanExport_M_run___redArg___closed__6);
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v___x_421_);
return v___x_423_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__8(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_424_ = lean_box(0);
v___x_425_ = lean_unsigned_to_nat(16u);
v___x_426_ = lean_mk_array(v___x_425_, v___x_424_);
return v___x_426_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__9(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_427_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__8, &l_LeanExport_M_run___redArg___closed__8_once, _init_l_LeanExport_M_run___redArg___closed__8);
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
lean_ctor_set(v___x_429_, 1, v___x_427_);
return v___x_429_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__10(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_430_ = lean_box(0);
v___x_431_ = lean_unsigned_to_nat(262144u);
v___x_432_ = lean_mk_array(v___x_431_, v___x_430_);
return v___x_432_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__11(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_433_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__10, &l_LeanExport_M_run___redArg___closed__10_once, _init_l_LeanExport_M_run___redArg___closed__10);
v___x_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_435_, 0, v___x_434_);
lean_ctor_set(v___x_435_, 1, v___x_433_);
return v___x_435_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__12(void){
_start:
{
lean_object* v___x_436_; uint8_t v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_436_ = lean_box(1);
v___x_437_ = 0;
v___x_438_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__11, &l_LeanExport_M_run___redArg___closed__11_once, _init_l_LeanExport_M_run___redArg___closed__11);
v___x_439_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__9, &l_LeanExport_M_run___redArg___closed__9_once, _init_l_LeanExport_M_run___redArg___closed__9);
v___x_440_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__7, &l_LeanExport_M_run___redArg___closed__7_once, _init_l_LeanExport_M_run___redArg___closed__7);
v___x_441_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__5, &l_LeanExport_M_run___redArg___closed__5_once, _init_l_LeanExport_M_run___redArg___closed__5);
v___x_442_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__2, &l_LeanExport_M_run___redArg___closed__2_once, _init_l_LeanExport_M_run___redArg___closed__2);
v___x_443_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_443_, 0, v___x_442_);
lean_ctor_set(v___x_443_, 1, v___x_441_);
lean_ctor_set(v___x_443_, 2, v___x_440_);
lean_ctor_set(v___x_443_, 3, v___x_439_);
lean_ctor_set(v___x_443_, 4, v___x_438_);
lean_ctor_set(v___x_443_, 5, v___x_436_);
lean_ctor_set_uint8(v___x_443_, sizeof(void*)*6, v___x_437_);
lean_ctor_set_uint8(v___x_443_, sizeof(void*)*6 + 1, v___x_437_);
lean_ctor_set_uint8(v___x_443_, sizeof(void*)*6 + 2, v___x_437_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg(lean_object* v_env_444_, lean_object* v_act_445_){
_start:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_447_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0, &l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0_once, _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0);
v___x_448_ = lean_st_mk_ref(v___x_447_);
lean_inc(v___x_448_);
v___x_449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_449_, 0, v_env_444_);
lean_ctor_set(v___x_449_, 1, v___x_448_);
v___x_450_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__12, &l_LeanExport_M_run___redArg___closed__12_once, _init_l_LeanExport_M_run___redArg___closed__12);
v___x_451_ = lean_apply_3(v_act_445_, v___x_449_, v___x_450_, lean_box(0));
if (lean_ptr_tag(v___x_451_) == 0)
{
lean_object* v_a_452_; lean_object* v_fst_453_; lean_object* v___x_454_; 
v_a_452_ = lean_ctor_get(v___x_451_, 0);
lean_inc(v_a_452_);
lean_dec_ref_known(v___x_451_, 1);
v_fst_453_ = lean_ctor_get(v_a_452_, 0);
lean_inc(v_fst_453_);
lean_dec(v_a_452_);
v___x_454_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v___x_448_);
lean_dec(v___x_448_);
if (lean_ptr_tag(v___x_454_) == 0)
{
lean_object* v___x_455_; lean_object* v_flush_456_; lean_object* v___x_457_; 
lean_dec_ref_known(v___x_454_, 1);
v___x_455_ = lean_get_stdout();
v_flush_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc_ref(v_flush_456_);
lean_dec_ref(v___x_455_);
v___x_457_ = lean_apply_1(v_flush_456_, lean_box(0));
if (lean_ptr_tag(v___x_457_) == 0)
{
lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_464_; 
v_isSharedCheck_464_ = !lean_is_exclusive(v___x_457_);
if (v_isSharedCheck_464_ == 0)
{
lean_object* v_unused_465_; 
v_unused_465_ = lean_ctor_get(v___x_457_, 0);
lean_dec(v_unused_465_);
v___x_459_ = v___x_457_;
v_isShared_460_ = v_isSharedCheck_464_;
goto v_resetjp_458_;
}
else
{
lean_dec(v___x_457_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_464_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v___x_462_; 
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 0, v_fst_453_);
v___x_462_ = v___x_459_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_fst_453_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
else
{
lean_object* v_a_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_473_; 
lean_dec(v_fst_453_);
v_a_466_ = lean_ctor_get(v___x_457_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v___x_457_);
if (v_isSharedCheck_473_ == 0)
{
v___x_468_ = v___x_457_;
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_a_466_);
lean_dec(v___x_457_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_471_; 
if (v_isShared_469_ == 0)
{
v___x_471_ = v___x_468_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_a_466_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
}
}
else
{
lean_object* v_a_474_; lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_481_; 
lean_dec(v_fst_453_);
v_a_474_ = lean_ctor_get(v___x_454_, 0);
v_isSharedCheck_481_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_481_ == 0)
{
v___x_476_ = v___x_454_;
v_isShared_477_ = v_isSharedCheck_481_;
goto v_resetjp_475_;
}
else
{
lean_inc(v_a_474_);
lean_dec(v___x_454_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_481_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v___x_479_; 
if (v_isShared_477_ == 0)
{
v___x_479_ = v___x_476_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_a_474_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
}
}
else
{
lean_object* v_a_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_489_; 
lean_dec(v___x_448_);
v_a_482_ = lean_ctor_get(v___x_451_, 0);
v_isSharedCheck_489_ = !lean_is_exclusive(v___x_451_);
if (v_isSharedCheck_489_ == 0)
{
v___x_484_ = v___x_451_;
v_isShared_485_ = v_isSharedCheck_489_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_a_482_);
lean_dec(v___x_451_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_489_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___x_487_; 
if (v_isShared_485_ == 0)
{
v___x_487_ = v___x_484_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_a_482_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg___boxed(lean_object* v_env_490_, lean_object* v_act_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_LeanExport_M_run___redArg(v_env_490_, v_act_491_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run(lean_object* v_00_u03b1_494_, lean_object* v_env_495_, lean_object* v_act_496_){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l_LeanExport_M_run___redArg(v_env_495_, v_act_496_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___boxed(lean_object* v_00_u03b1_499_, lean_object* v_env_500_, lean_object* v_act_501_, lean_object* v_a_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_LeanExport_M_run(v_00_u03b1_499_, v_env_500_, v_act_501_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0(lean_object* v_00_u03b2_504_, lean_object* v_m_505_, lean_object* v_a_506_, lean_object* v_b_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_m_505_, v_a_506_, v_b_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1(lean_object* v_00_u03b2_509_, lean_object* v_m_510_, lean_object* v_a_511_, lean_object* v_b_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_m_510_, v_a_511_, v_b_512_);
return v___x_513_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(lean_object* v_00_u03b2_514_, lean_object* v_a_515_, lean_object* v_x_516_){
_start:
{
uint8_t v___x_517_; 
v___x_517_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_515_, v_x_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___boxed(lean_object* v_00_u03b2_518_, lean_object* v_a_519_, lean_object* v_x_520_){
_start:
{
uint8_t v_res_521_; lean_object* v_r_522_; 
v_res_521_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(v_00_u03b2_518_, v_a_519_, v_x_520_);
lean_dec(v_x_520_);
lean_dec(v_a_519_);
v_r_522_ = lean_box(v_res_521_);
return v_r_522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1(lean_object* v_00_u03b2_523_, lean_object* v_data_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_data_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2(lean_object* v_00_u03b2_526_, lean_object* v_a_527_, lean_object* v_b_528_, lean_object* v_x_529_){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_527_, v_b_528_, v_x_529_);
return v___x_530_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(lean_object* v_00_u03b2_531_, lean_object* v_a_532_, lean_object* v_x_533_){
_start:
{
uint8_t v___x_534_; 
v___x_534_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_532_, v_x_533_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___boxed(lean_object* v_00_u03b2_535_, lean_object* v_a_536_, lean_object* v_x_537_){
_start:
{
uint8_t v_res_538_; lean_object* v_r_539_; 
v_res_538_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(v_00_u03b2_535_, v_a_536_, v_x_537_);
lean_dec(v_x_537_);
lean_dec(v_a_536_);
v_r_539_ = lean_box(v_res_538_);
return v_r_539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5(lean_object* v_00_u03b2_540_, lean_object* v_data_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_data_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6(lean_object* v_00_u03b2_543_, lean_object* v_a_544_, lean_object* v_b_545_, lean_object* v_x_546_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_544_, v_b_545_, v_x_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_548_, lean_object* v_i_549_, lean_object* v_source_550_, lean_object* v_target_551_){
_start:
{
lean_object* v___x_552_; 
v___x_552_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v_i_549_, v_source_550_, v_target_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7(lean_object* v_00_u03b2_553_, lean_object* v_i_554_, lean_object* v_source_555_, lean_object* v_target_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v_i_554_, v_source_555_, v_target_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_558_, lean_object* v_x_559_, lean_object* v_x_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_x_559_, v_x_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_562_, lean_object* v_x_563_, lean_object* v_x_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_x_563_, v_x_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(lean_object* v_val_566_, lean_object* v_x_567_){
_start:
{
if (!lean_is_scalar(v_x_567_))
{
lean_object* v_toConstantVal_573_; lean_object* v_val_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_583_; 
v_toConstantVal_573_ = lean_ctor_get(v_val_566_, 0);
lean_inc_ref(v_toConstantVal_573_);
lean_dec_ref(v_val_566_);
v_val_574_ = lean_ctor_get(v_x_567_, 0);
v_isSharedCheck_583_ = !lean_is_exclusive(v_x_567_);
if (v_isSharedCheck_583_ == 0)
{
v___x_576_ = v_x_567_;
v_isShared_577_ = v_isSharedCheck_583_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_val_574_);
lean_dec(v_x_567_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_583_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v_name_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
v_name_578_ = lean_ctor_get(v_toConstantVal_573_, 0);
lean_inc(v_name_578_);
lean_dec_ref(v_toConstantVal_573_);
v___x_579_ = l_Lean_NameSet_insert(v_val_574_, v_name_578_);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_579_);
v___x_581_ = v___x_576_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
else
{
lean_object* v_toConstantVal_568_; lean_object* v_name_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v_toConstantVal_568_ = lean_ctor_get(v_val_566_, 0);
lean_inc_ref(v_toConstantVal_568_);
lean_dec_ref(v_val_566_);
v_name_569_ = lean_ctor_get(v_toConstantVal_568_, 0);
lean_inc(v_name_569_);
lean_dec_ref(v_toConstantVal_568_);
v___x_570_ = l_Lean_NameSet_empty;
v___x_571_ = l_Lean_NameSet_insert(v___x_570_, v_name_569_);
v___x_572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
return v___x_572_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(lean_object* v_val_584_, lean_object* v_k_585_, lean_object* v_t_586_){
_start:
{
if (!lean_is_scalar(v_t_586_))
{
lean_object* v_size_587_; lean_object* v_k_588_; lean_object* v_v_589_; lean_object* v_l_590_; lean_object* v_r_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_606_; 
v_size_587_ = lean_ctor_get(v_t_586_, 0);
v_k_588_ = lean_ctor_get(v_t_586_, 1);
v_v_589_ = lean_ctor_get(v_t_586_, 2);
v_l_590_ = lean_ctor_get(v_t_586_, 3);
v_r_591_ = lean_ctor_get(v_t_586_, 4);
v_isSharedCheck_606_ = !lean_is_exclusive(v_t_586_);
if (v_isSharedCheck_606_ == 0)
{
v___x_593_ = v_t_586_;
v_isShared_594_ = v_isSharedCheck_606_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_r_591_);
lean_inc(v_l_590_);
lean_inc(v_v_589_);
lean_inc(v_k_588_);
lean_inc(v_size_587_);
lean_dec(v_t_586_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_606_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
uint8_t v___x_595_; 
v___x_595_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_585_, v_k_588_);
switch(v___x_595_)
{
case 0:
{
lean_object* v_impl_596_; lean_object* v___x_597_; 
lean_del_object(v___x_593_);
lean_dec(v_size_587_);
v_impl_596_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_584_, v_k_585_, v_l_590_);
v___x_597_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_588_, v_v_589_, v_impl_596_, v_r_591_);
return v___x_597_;
}
case 1:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v_val_600_; lean_object* v___x_602_; 
lean_dec(v_k_588_);
v___x_598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_598_, 0, v_v_589_);
v___x_599_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_584_, v___x_598_);
v_val_600_ = lean_ctor_get(v___x_599_, 0);
lean_inc(v_val_600_);
lean_dec(v___x_599_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 2, v_val_600_);
lean_ctor_set(v___x_593_, 1, v_k_585_);
v___x_602_ = v___x_593_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_size_587_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_k_585_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v_val_600_);
lean_ctor_set(v_reuseFailAlloc_603_, 3, v_l_590_);
lean_ctor_set(v_reuseFailAlloc_603_, 4, v_r_591_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
case 2:
{
lean_object* v_impl_604_; lean_object* v___x_605_; 
lean_del_object(v___x_593_);
lean_dec(v_size_587_);
v_impl_604_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_584_, v_k_585_, v_r_591_);
v___x_605_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_588_, v_v_589_, v_l_590_, v_impl_604_);
return v___x_605_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v_val_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_607_ = lean_box(0);
v___x_608_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_584_, v___x_607_);
v_val_609_ = lean_ctor_get(v___x_608_, 0);
lean_inc(v_val_609_);
lean_dec(v___x_608_);
v___x_610_ = lean_unsigned_to_nat(1u);
v___x_611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
lean_ctor_set(v___x_611_, 1, v_k_585_);
lean_ctor_set(v___x_611_, 2, v_val_609_);
lean_ctor_set(v___x_611_, 3, v_t_586_);
lean_ctor_set(v___x_611_, 4, v_t_586_);
return v___x_611_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(lean_object* v_val_612_, lean_object* v_as_x27_613_, lean_object* v_b_614_, lean_object* v___y_615_){
_start:
{
if (!lean_is_scalar(v_as_x27_613_))
{
lean_object* v_head_619_; lean_object* v_tail_620_; lean_object* v___x_621_; 
v_head_619_ = lean_ctor_get(v_as_x27_613_, 0);
v_tail_620_ = lean_ctor_get(v_as_x27_613_, 1);
lean_inc(v_head_619_);
lean_inc_ref(v_val_612_);
v___x_621_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_612_, v_head_619_, v_b_614_);
v_as_x27_613_ = v_tail_620_;
v_b_614_ = v___x_621_;
goto _start;
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; 
lean_dec_ref(v_val_612_);
v___x_617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_617_, 0, v_b_614_);
lean_ctor_set(v___x_617_, 1, v___y_615_);
v___x_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
return v___x_618_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg___boxed(lean_object* v_val_623_, lean_object* v_as_x27_624_, lean_object* v_b_625_, lean_object* v___y_626_, lean_object* v___y_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_623_, v_as_x27_624_, v_b_625_, v___y_626_);
lean_dec(v_as_x27_624_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0(lean_object* v_n_629_, lean_object* v_v_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
lean_object* v_a_636_; lean_object* v_snd_637_; 
if (lean_ptr_tag(v_v_630_) == 7)
{
lean_object* v_val_643_; lean_object* v_all_644_; lean_object* v___x_645_; lean_object* v_a_646_; lean_object* v_fst_647_; lean_object* v_snd_648_; 
v_val_643_ = lean_ctor_get(v_v_630_, 0);
lean_inc_ref(v_val_643_);
lean_dec_ref_known(v_v_630_, 1);
v_all_644_ = lean_ctor_get(v_val_643_, 1);
lean_inc(v_all_644_);
v___x_645_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_643_, v_all_644_, v___y_631_, v___y_633_);
lean_dec(v_all_644_);
v_a_646_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_a_646_);
lean_dec_ref(v___x_645_);
v_fst_647_ = lean_ctor_get(v_a_646_, 0);
lean_inc(v_fst_647_);
v_snd_648_ = lean_ctor_get(v_a_646_, 1);
lean_inc(v_snd_648_);
lean_dec(v_a_646_);
v_a_636_ = v_fst_647_;
v_snd_637_ = v_snd_648_;
goto v___jp_635_;
}
else
{
lean_dec_ref(v_v_630_);
v_a_636_ = v___y_631_;
v_snd_637_ = v___y_633_;
goto v___jp_635_;
}
v___jp_635_:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_638_ = lean_box(0);
v___x_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_639_, 0, v___x_638_);
lean_ctor_set(v___x_639_, 1, v_a_636_);
v___x_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
v___x_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_640_);
lean_ctor_set(v___x_641_, 1, v_snd_637_);
v___x_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_642_, 0, v___x_641_);
return v___x_642_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0___boxed(lean_object* v_n_649_, lean_object* v_v_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l_LeanExport_initState___lam__0(v_n_649_, v_v_650_, v___y_651_, v___y_652_, v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v_n_649_);
return v_res_655_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__2(lean_object* v_x_657_){
_start:
{
if (!lean_is_scalar(v_x_657_))
{
lean_object* v_head_659_; lean_object* v_tail_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v_head_659_ = lean_ctor_get(v_x_657_, 0);
v_tail_660_ = lean_ctor_get(v_x_657_, 1);
v___x_661_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__2___closed__0));
v___x_662_ = lean_string_dec_eq(v_head_659_, v___x_661_);
if (v___x_662_ == 0)
{
v_x_657_ = v_tail_660_;
goto _start;
}
else
{
return v___x_662_;
}
}
else
{
uint8_t v___x_658_; 
v___x_658_ = 0;
return v___x_658_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__2___boxed(lean_object* v_x_664_){
_start:
{
uint8_t v_res_665_; lean_object* v_r_666_; 
v_res_665_ = l_List_any___at___00LeanExport_initState_spec__2(v_x_664_);
lean_dec(v_x_664_);
v_r_666_ = lean_box(v_res_665_);
return v_r_666_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__0(lean_object* v_x_668_){
_start:
{
if (!lean_is_scalar(v_x_668_))
{
lean_object* v_head_670_; lean_object* v_tail_671_; lean_object* v___x_672_; uint8_t v___x_673_; 
v_head_670_ = lean_ctor_get(v_x_668_, 0);
v_tail_671_ = lean_ctor_get(v_x_668_, 1);
v___x_672_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__0___closed__0));
v___x_673_ = lean_string_dec_eq(v_head_670_, v___x_672_);
if (v___x_673_ == 0)
{
v_x_668_ = v_tail_671_;
goto _start;
}
else
{
return v___x_673_;
}
}
else
{
uint8_t v___x_669_; 
v___x_669_ = 0;
return v___x_669_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__0___boxed(lean_object* v_x_675_){
_start:
{
uint8_t v_res_676_; lean_object* v_r_677_; 
v_res_676_ = l_List_any___at___00LeanExport_initState_spec__0(v_x_675_);
lean_dec(v_x_675_);
v_r_677_ = lean_box(v_res_676_);
return v_r_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(lean_object* v_t_678_, lean_object* v_f_679_, lean_object* v_init_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
switch(lean_ptr_tag(v_t_678_))
{
case 0:
{
lean_object* v_key_685_; lean_object* v_val_686_; lean_object* v___x_687_; 
v_key_685_ = lean_ctor_get(v_t_678_, 0);
lean_inc(v_key_685_);
v_val_686_ = lean_ctor_get(v_t_678_, 1);
lean_inc(v_val_686_);
lean_dec_ref_known(v_t_678_, 2);
lean_inc_ref(v___y_682_);
v___x_687_ = lean_apply_7(v_f_679_, v_init_680_, v_key_685_, v_val_686_, v___y_681_, v___y_682_, v___y_683_, lean_box(0));
return v___x_687_;
}
case 1:
{
lean_object* v_children_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_704_; 
v_children_688_ = lean_ctor_get(v_t_678_, 1);
v_isSharedCheck_704_ = !lean_is_exclusive(v_t_678_);
if (v_isSharedCheck_704_ == 0)
{
lean_object* v_unused_705_; 
v_unused_705_ = lean_ctor_get(v_t_678_, 0);
lean_dec(v_unused_705_);
v___x_690_ = v_t_678_;
v_isShared_691_ = v_isSharedCheck_704_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_children_688_);
lean_dec(v_t_678_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_704_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v___x_692_ = lean_unsigned_to_nat(0u);
v___x_693_ = lean_array_get_size(v_children_688_);
v___x_694_ = lean_nat_dec_lt(v___x_692_, v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_696_; 
lean_dec_ref(v_children_688_);
lean_dec_ref(v_f_679_);
if (v_isShared_691_ == 0)
{
lean_ctor_set_tag(v___x_690_, 0);
lean_ctor_set(v___x_690_, 1, v___y_681_);
lean_ctor_set(v___x_690_, 0, v_init_680_);
v___x_696_ = v___x_690_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v_init_680_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v___y_681_);
v___x_696_ = v_reuseFailAlloc_700_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
v___x_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
lean_ctor_set(v___x_698_, 1, v___y_683_);
v___x_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_699_, 0, v___x_698_);
return v___x_699_;
}
}
else
{
size_t v___x_701_; size_t v___x_702_; lean_object* v___x_703_; 
lean_del_object(v___x_690_);
v___x_701_ = ((size_t)0ULL);
v___x_702_ = lean_usize_of_nat(v___x_693_);
v___x_703_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_679_, v_children_688_, v___x_701_, v___x_702_, v_init_680_, v___y_681_, v___y_682_, v___y_683_);
lean_dec_ref(v_children_688_);
return v___x_703_;
}
}
}
case 2:
{
lean_object* v_key_706_; lean_object* v_val_707_; lean_object* v_children_708_; lean_object* v___x_709_; 
v_key_706_ = lean_ctor_get(v_t_678_, 0);
lean_inc(v_key_706_);
v_val_707_ = lean_ctor_get(v_t_678_, 1);
lean_inc(v_val_707_);
v_children_708_ = lean_ctor_get(v_t_678_, 2);
lean_inc_ref(v_children_708_);
lean_dec_ref_known(v_t_678_, 3);
lean_inc_ref(v_f_679_);
lean_inc_ref(v___y_682_);
v___x_709_ = lean_apply_7(v_f_679_, v_init_680_, v_key_706_, v_val_707_, v___y_681_, v___y_682_, v___y_683_, lean_box(0));
if (lean_ptr_tag(v___x_709_) == 0)
{
lean_object* v_a_710_; lean_object* v_fst_711_; 
v_a_710_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_a_710_);
v_fst_711_ = lean_ctor_get(v_a_710_, 0);
if (lean_obj_tag(v_fst_711_) == 0)
{
lean_dec(v_a_710_);
lean_dec_ref(v_children_708_);
lean_dec_ref(v_f_679_);
return v___x_709_;
}
else
{
lean_object* v_a_712_; lean_object* v_snd_713_; lean_object* v_fst_714_; lean_object* v_snd_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v_a_712_ = lean_ctor_get(v_fst_711_, 0);
lean_inc(v_a_712_);
v_snd_713_ = lean_ctor_get(v_a_710_, 1);
lean_inc(v_snd_713_);
lean_dec(v_a_710_);
v_fst_714_ = lean_ctor_get(v_a_712_, 0);
lean_inc(v_fst_714_);
v_snd_715_ = lean_ctor_get(v_a_712_, 1);
lean_inc(v_snd_715_);
lean_dec(v_a_712_);
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = lean_array_get_size(v_children_708_);
v___x_718_ = lean_nat_dec_lt(v___x_716_, v___x_717_);
if (v___x_718_ == 0)
{
lean_dec(v_snd_715_);
lean_dec(v_fst_714_);
lean_dec(v_snd_713_);
lean_dec_ref(v_children_708_);
lean_dec_ref(v_f_679_);
return v___x_709_;
}
else
{
size_t v___x_719_; size_t v___x_720_; lean_object* v___x_721_; 
lean_dec_ref_known(v___x_709_, 1);
v___x_719_ = ((size_t)0ULL);
v___x_720_ = lean_usize_of_nat(v___x_717_);
v___x_721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_679_, v_children_708_, v___x_719_, v___x_720_, v_fst_714_, v_snd_715_, v___y_682_, v_snd_713_);
lean_dec_ref(v_children_708_);
return v___x_721_;
}
}
}
else
{
lean_dec_ref(v_children_708_);
lean_dec_ref(v_f_679_);
return v___x_709_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(lean_object* v_f_722_, lean_object* v_as_723_, size_t v_i_724_, size_t v_stop_725_, lean_object* v_b_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
uint8_t v___x_731_; 
v___x_731_ = lean_usize_dec_eq(v_i_724_, v_stop_725_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = lean_array_uget_borrowed(v_as_723_, v_i_724_);
lean_inc_ref(v_f_722_);
lean_inc(v___x_732_);
v___x_733_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v___x_732_, v_f_722_, v_b_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_ptr_tag(v___x_733_) == 0)
{
lean_object* v_a_734_; lean_object* v_fst_735_; 
v_a_734_ = lean_ctor_get(v___x_733_, 0);
v_fst_735_ = lean_ctor_get(v_a_734_, 0);
if (lean_obj_tag(v_fst_735_) == 0)
{
lean_dec_ref(v_f_722_);
return v___x_733_;
}
else
{
lean_object* v_a_736_; lean_object* v_snd_737_; lean_object* v_fst_738_; lean_object* v_snd_739_; size_t v___x_740_; size_t v___x_741_; 
lean_inc(v_a_734_);
lean_dec_ref_known(v___x_733_, 1);
v_a_736_ = lean_ctor_get(v_fst_735_, 0);
lean_inc(v_a_736_);
v_snd_737_ = lean_ctor_get(v_a_734_, 1);
lean_inc(v_snd_737_);
lean_dec(v_a_734_);
v_fst_738_ = lean_ctor_get(v_a_736_, 0);
lean_inc(v_fst_738_);
v_snd_739_ = lean_ctor_get(v_a_736_, 1);
lean_inc(v_snd_739_);
lean_dec(v_a_736_);
v___x_740_ = ((size_t)1ULL);
v___x_741_ = lean_usize_add(v_i_724_, v___x_740_);
v_i_724_ = v___x_741_;
v_b_726_ = v_fst_738_;
v___y_727_ = v_snd_739_;
v___y_729_ = v_snd_737_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_722_);
return v___x_733_;
}
}
else
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
lean_dec_ref(v_f_722_);
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v_b_726_);
lean_ctor_set(v___x_743_, 1, v___y_727_);
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v___y_729_);
v___x_746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_746_, 0, v___x_745_);
return v___x_746_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_f_747_, lean_object* v_as_748_, lean_object* v_i_749_, lean_object* v_stop_750_, lean_object* v_b_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
size_t v_i_boxed_756_; size_t v_stop_boxed_757_; lean_object* v_res_758_; 
v_i_boxed_756_ = lean_unbox_usize(v_i_749_);
lean_dec(v_i_749_);
v_stop_boxed_757_ = lean_unbox_usize(v_stop_750_);
lean_dec(v_stop_750_);
v_res_758_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_747_, v_as_748_, v_i_boxed_756_, v_stop_boxed_757_, v_b_751_, v___y_752_, v___y_753_, v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec_ref(v_as_748_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg___boxed(lean_object* v_t_759_, lean_object* v_f_760_, lean_object* v_init_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_759_, v_f_760_, v_init_761_, v___y_762_, v___y_763_, v___y_764_);
lean_dec_ref(v___y_763_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(lean_object* v_t_767_, lean_object* v_f_768_, lean_object* v_init_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
switch(lean_ptr_tag(v_t_767_))
{
case 0:
{
lean_object* v_tree_774_; lean_object* v___x_775_; 
v_tree_774_ = lean_ctor_get(v_t_767_, 1);
lean_inc_ref(v_tree_774_);
lean_dec_ref_known(v_t_767_, 2);
v___x_775_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_tree_774_, v_f_768_, v_init_769_, v___y_770_, v___y_771_, v___y_772_);
return v___x_775_;
}
case 1:
{
lean_object* v_key_776_; lean_object* v_entry_x3f_777_; lean_object* v_children_778_; lean_object* v_s_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; 
v_key_776_ = lean_ctor_get(v_t_767_, 0);
lean_inc(v_key_776_);
v_entry_x3f_777_ = lean_ctor_get(v_t_767_, 1);
lean_inc(v_entry_x3f_777_);
v_children_778_ = lean_ctor_get(v_t_767_, 2);
lean_inc_ref(v_children_778_);
lean_dec_ref_known(v_t_767_, 3);
if (lean_obj_tag(v_entry_x3f_777_) == 1)
{
lean_object* v_val_794_; lean_object* v_fst_795_; lean_object* v___x_796_; 
v_val_794_ = lean_ctor_get(v_entry_x3f_777_, 0);
lean_inc(v_val_794_);
lean_dec_ref_known(v_entry_x3f_777_, 1);
v_fst_795_ = lean_ctor_get(v_val_794_, 0);
lean_inc(v_fst_795_);
lean_dec(v_val_794_);
lean_inc_ref(v_f_768_);
lean_inc_ref(v___y_771_);
v___x_796_ = lean_apply_7(v_f_768_, v_init_769_, v_key_776_, v_fst_795_, v___y_770_, v___y_771_, v___y_772_, lean_box(0));
if (lean_ptr_tag(v___x_796_) == 0)
{
lean_object* v_a_797_; lean_object* v_fst_798_; 
v_a_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc(v_a_797_);
v_fst_798_ = lean_ctor_get(v_a_797_, 0);
if (lean_obj_tag(v_fst_798_) == 0)
{
lean_dec(v_a_797_);
lean_dec_ref(v_children_778_);
lean_dec_ref(v_f_768_);
return v___x_796_;
}
else
{
lean_object* v_a_799_; lean_object* v_snd_800_; lean_object* v_fst_801_; lean_object* v_snd_802_; 
lean_dec_ref_known(v___x_796_, 1);
v_a_799_ = lean_ctor_get(v_fst_798_, 0);
lean_inc(v_a_799_);
v_snd_800_ = lean_ctor_get(v_a_797_, 1);
lean_inc(v_snd_800_);
lean_dec(v_a_797_);
v_fst_801_ = lean_ctor_get(v_a_799_, 0);
lean_inc(v_fst_801_);
v_snd_802_ = lean_ctor_get(v_a_799_, 1);
lean_inc(v_snd_802_);
lean_dec(v_a_799_);
v_s_780_ = v_fst_801_;
v___y_781_ = v_snd_802_;
v___y_782_ = v___y_771_;
v___y_783_ = v_snd_800_;
goto v___jp_779_;
}
}
else
{
lean_dec_ref(v_children_778_);
lean_dec_ref(v_f_768_);
return v___x_796_;
}
}
else
{
lean_dec(v_entry_x3f_777_);
lean_dec(v_key_776_);
v_s_780_ = v_init_769_;
v___y_781_ = v___y_770_;
v___y_782_ = v___y_771_;
v___y_783_ = v___y_772_;
goto v___jp_779_;
}
v___jp_779_:
{
lean_object* v___x_784_; lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_785_ = lean_array_get_size(v_children_778_);
v___x_786_ = lean_nat_dec_lt(v___x_784_, v___x_785_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
lean_dec_ref(v_children_778_);
lean_dec_ref(v_f_768_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v_s_780_);
lean_ctor_set(v___x_787_, 1, v___y_781_);
v___x_788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
v___x_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
lean_ctor_set(v___x_789_, 1, v___y_783_);
v___x_790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_790_, 0, v___x_789_);
return v___x_790_;
}
else
{
size_t v___x_791_; size_t v___x_792_; lean_object* v___x_793_; 
v___x_791_ = ((size_t)0ULL);
v___x_792_ = lean_usize_of_nat(v___x_785_);
v___x_793_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_768_, v_children_778_, v___x_791_, v___x_792_, v_s_780_, v___y_781_, v___y_782_, v___y_783_);
lean_dec_ref(v_children_778_);
return v___x_793_;
}
}
}
case 2:
{
lean_object* v_key_803_; lean_object* v_entry_x3f_804_; lean_object* v_children_805_; lean_object* v_s_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; 
v_key_803_ = lean_ctor_get(v_t_767_, 0);
lean_inc(v_key_803_);
v_entry_x3f_804_ = lean_ctor_get(v_t_767_, 1);
lean_inc(v_entry_x3f_804_);
v_children_805_ = lean_ctor_get(v_t_767_, 2);
lean_inc_ref(v_children_805_);
lean_dec_ref_known(v_t_767_, 3);
if (lean_obj_tag(v_entry_x3f_804_) == 1)
{
lean_object* v_val_822_; lean_object* v_fst_823_; lean_object* v___x_824_; 
v_val_822_ = lean_ctor_get(v_entry_x3f_804_, 0);
lean_inc(v_val_822_);
lean_dec_ref_known(v_entry_x3f_804_, 1);
v_fst_823_ = lean_ctor_get(v_val_822_, 0);
lean_inc(v_fst_823_);
lean_dec(v_val_822_);
lean_inc_ref(v_f_768_);
lean_inc_ref(v___y_771_);
v___x_824_ = lean_apply_7(v_f_768_, v_init_769_, v_key_803_, v_fst_823_, v___y_770_, v___y_771_, v___y_772_, lean_box(0));
if (lean_ptr_tag(v___x_824_) == 0)
{
lean_object* v_a_825_; lean_object* v_fst_826_; 
v_a_825_ = lean_ctor_get(v___x_824_, 0);
lean_inc(v_a_825_);
v_fst_826_ = lean_ctor_get(v_a_825_, 0);
if (lean_obj_tag(v_fst_826_) == 0)
{
lean_dec(v_a_825_);
lean_dec_ref(v_children_805_);
lean_dec_ref(v_f_768_);
return v___x_824_;
}
else
{
lean_object* v_a_827_; lean_object* v_snd_828_; lean_object* v_fst_829_; lean_object* v_snd_830_; 
lean_dec_ref_known(v___x_824_, 1);
v_a_827_ = lean_ctor_get(v_fst_826_, 0);
lean_inc(v_a_827_);
v_snd_828_ = lean_ctor_get(v_a_825_, 1);
lean_inc(v_snd_828_);
lean_dec(v_a_825_);
v_fst_829_ = lean_ctor_get(v_a_827_, 0);
lean_inc(v_fst_829_);
v_snd_830_ = lean_ctor_get(v_a_827_, 1);
lean_inc(v_snd_830_);
lean_dec(v_a_827_);
v_s_807_ = v_fst_829_;
v___y_808_ = v_snd_830_;
v___y_809_ = v___y_771_;
v___y_810_ = v_snd_828_;
goto v___jp_806_;
}
}
else
{
lean_dec_ref(v_children_805_);
lean_dec_ref(v_f_768_);
return v___x_824_;
}
}
else
{
lean_dec(v_entry_x3f_804_);
lean_dec(v_key_803_);
v_s_807_ = v_init_769_;
v___y_808_ = v___y_770_;
v___y_809_ = v___y_771_;
v___y_810_ = v___y_772_;
goto v___jp_806_;
}
v___jp_806_:
{
lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; uint8_t v___x_814_; 
v___x_811_ = lean_thunk_get_own(v_children_805_);
lean_dec_ref(v_children_805_);
v___x_812_ = lean_unsigned_to_nat(0u);
v___x_813_ = lean_array_get_size(v___x_811_);
v___x_814_ = lean_nat_dec_lt(v___x_812_, v___x_813_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
lean_dec(v___x_811_);
lean_dec_ref(v_f_768_);
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v_s_807_);
lean_ctor_set(v___x_815_, 1, v___y_808_);
v___x_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
v___x_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
lean_ctor_set(v___x_817_, 1, v___y_810_);
v___x_818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
return v___x_818_;
}
else
{
size_t v___x_819_; size_t v___x_820_; lean_object* v___x_821_; 
v___x_819_ = ((size_t)0ULL);
v___x_820_ = lean_usize_of_nat(v___x_813_);
v___x_821_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_768_, v___x_811_, v___x_819_, v___x_820_, v_s_807_, v___y_808_, v___y_809_, v___y_810_);
lean_dec(v___x_811_);
return v___x_821_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(lean_object* v_f_831_, lean_object* v_as_832_, size_t v_i_833_, size_t v_stop_834_, lean_object* v_b_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
uint8_t v___x_840_; 
v___x_840_ = lean_usize_dec_eq(v_i_833_, v_stop_834_);
if (v___x_840_ == 0)
{
lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_841_ = lean_array_uget_borrowed(v_as_832_, v_i_833_);
lean_inc_ref(v_f_831_);
lean_inc(v___x_841_);
v___x_842_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v___x_841_, v_f_831_, v_b_835_, v___y_836_, v___y_837_, v___y_838_);
if (lean_ptr_tag(v___x_842_) == 0)
{
lean_object* v_a_843_; lean_object* v_fst_844_; 
v_a_843_ = lean_ctor_get(v___x_842_, 0);
v_fst_844_ = lean_ctor_get(v_a_843_, 0);
if (lean_obj_tag(v_fst_844_) == 0)
{
lean_dec_ref(v_f_831_);
return v___x_842_;
}
else
{
lean_object* v_a_845_; lean_object* v_snd_846_; lean_object* v_fst_847_; lean_object* v_snd_848_; size_t v___x_849_; size_t v___x_850_; 
lean_inc(v_a_843_);
lean_dec_ref_known(v___x_842_, 1);
v_a_845_ = lean_ctor_get(v_fst_844_, 0);
lean_inc(v_a_845_);
v_snd_846_ = lean_ctor_get(v_a_843_, 1);
lean_inc(v_snd_846_);
lean_dec(v_a_843_);
v_fst_847_ = lean_ctor_get(v_a_845_, 0);
lean_inc(v_fst_847_);
v_snd_848_ = lean_ctor_get(v_a_845_, 1);
lean_inc(v_snd_848_);
lean_dec(v_a_845_);
v___x_849_ = ((size_t)1ULL);
v___x_850_ = lean_usize_add(v_i_833_, v___x_849_);
v_i_833_ = v___x_850_;
v_b_835_ = v_fst_847_;
v___y_836_ = v_snd_848_;
v___y_838_ = v_snd_846_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_831_);
return v___x_842_;
}
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
lean_dec_ref(v_f_831_);
v___x_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_852_, 0, v_b_835_);
lean_ctor_set(v___x_852_, 1, v___y_836_);
v___x_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
v___x_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_854_, 0, v___x_853_);
lean_ctor_set(v___x_854_, 1, v___y_838_);
v___x_855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_855_, 0, v___x_854_);
return v___x_855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_f_856_, lean_object* v_as_857_, lean_object* v_i_858_, lean_object* v_stop_859_, lean_object* v_b_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_){
_start:
{
size_t v_i_boxed_865_; size_t v_stop_boxed_866_; lean_object* v_res_867_; 
v_i_boxed_865_ = lean_unbox_usize(v_i_858_);
lean_dec(v_i_858_);
v_stop_boxed_866_ = lean_unbox_usize(v_stop_859_);
lean_dec(v_stop_859_);
v_res_867_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_856_, v_as_857_, v_i_boxed_865_, v_stop_boxed_866_, v_b_860_, v___y_861_, v___y_862_, v___y_863_);
lean_dec_ref(v___y_862_);
lean_dec_ref(v_as_857_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_t_868_, lean_object* v_f_869_, lean_object* v_init_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_868_, v_f_869_, v_init_870_, v___y_871_, v___y_872_, v___y_873_);
lean_dec_ref(v___y_872_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(lean_object* v_t_876_, lean_object* v_f_877_, lean_object* v_init_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
lean_object* v_tree_883_; lean_object* v___x_884_; 
v_tree_883_ = lean_ctor_get(v_t_876_, 1);
lean_inc_ref(v_tree_883_);
lean_dec_ref(v_t_876_);
v___x_884_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_tree_883_, v_f_877_, v_init_878_, v___y_879_, v___y_880_, v___y_881_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg___boxed(lean_object* v_t_885_, lean_object* v_f_886_, lean_object* v_init_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_){
_start:
{
lean_object* v_res_892_; 
v_res_892_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_885_, v_f_886_, v_init_887_, v___y_888_, v___y_889_, v___y_890_);
lean_dec_ref(v___y_889_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(lean_object* v_f_893_, lean_object* v_x_894_, lean_object* v_n_895_, lean_object* v_v_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_){
_start:
{
lean_object* v___x_901_; 
lean_inc_ref(v___y_898_);
v___x_901_ = lean_apply_6(v_f_893_, v_n_895_, v_v_896_, v___y_897_, v___y_898_, v___y_899_, lean_box(0));
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed(lean_object* v_f_902_, lean_object* v_x_903_, lean_object* v_n_904_, lean_object* v_v_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(v_f_902_, v_x_903_, v_n_904_, v_v_905_, v___y_906_, v___y_907_, v___y_908_);
lean_dec_ref(v___y_907_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(lean_object* v_t_911_, lean_object* v_f_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
lean_object* v___f_917_; lean_object* v___x_918_; lean_object* v___x_919_; 
v___f_917_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_917_, 0, v_f_912_);
v___x_918_ = lean_box(0);
v___x_919_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_911_, v___f_917_, v___x_918_, v___y_913_, v___y_914_, v___y_915_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___boxed(lean_object* v_t_920_, lean_object* v_f_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_920_, v_f_921_, v___y_922_, v___y_923_, v___y_924_);
lean_dec_ref(v___y_923_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(lean_object* v_f_927_, lean_object* v_keys_928_, lean_object* v_vals_929_, lean_object* v_i_930_, lean_object* v_acc_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_936_ = lean_array_get_size(v_keys_928_);
v___x_937_ = lean_nat_dec_lt(v_i_930_, v___x_936_);
if (v___x_937_ == 0)
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; 
lean_dec(v_i_930_);
lean_dec_ref(v_f_927_);
v___x_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_938_, 0, v_acc_931_);
lean_ctor_set(v___x_938_, 1, v___y_932_);
v___x_939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
v___x_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
lean_ctor_set(v___x_940_, 1, v___y_934_);
v___x_941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_941_, 0, v___x_940_);
return v___x_941_;
}
else
{
lean_object* v_k_942_; lean_object* v_v_943_; lean_object* v___x_944_; 
v_k_942_ = lean_array_fget_borrowed(v_keys_928_, v_i_930_);
v_v_943_ = lean_array_fget_borrowed(v_vals_929_, v_i_930_);
lean_inc_ref(v_f_927_);
lean_inc_ref(v___y_933_);
lean_inc(v_v_943_);
lean_inc(v_k_942_);
v___x_944_ = lean_apply_7(v_f_927_, v_acc_931_, v_k_942_, v_v_943_, v___y_932_, v___y_933_, v___y_934_, lean_box(0));
if (lean_ptr_tag(v___x_944_) == 0)
{
lean_object* v_a_945_; lean_object* v_fst_946_; 
v_a_945_ = lean_ctor_get(v___x_944_, 0);
lean_inc(v_a_945_);
v_fst_946_ = lean_ctor_get(v_a_945_, 0);
if (lean_obj_tag(v_fst_946_) == 0)
{
lean_dec(v_a_945_);
lean_dec(v_i_930_);
lean_dec_ref(v_f_927_);
return v___x_944_;
}
else
{
lean_object* v_a_947_; lean_object* v_snd_948_; lean_object* v_fst_949_; lean_object* v_snd_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
lean_dec_ref_known(v___x_944_, 1);
v_a_947_ = lean_ctor_get(v_fst_946_, 0);
lean_inc(v_a_947_);
v_snd_948_ = lean_ctor_get(v_a_945_, 1);
lean_inc(v_snd_948_);
lean_dec(v_a_945_);
v_fst_949_ = lean_ctor_get(v_a_947_, 0);
lean_inc(v_fst_949_);
v_snd_950_ = lean_ctor_get(v_a_947_, 1);
lean_inc(v_snd_950_);
lean_dec(v_a_947_);
v___x_951_ = lean_unsigned_to_nat(1u);
v___x_952_ = lean_nat_add(v_i_930_, v___x_951_);
lean_dec(v_i_930_);
v_i_930_ = v___x_952_;
v_acc_931_ = v_fst_949_;
v___y_932_ = v_snd_950_;
v___y_934_ = v_snd_948_;
goto _start;
}
}
else
{
lean_dec(v_i_930_);
lean_dec_ref(v_f_927_);
return v___x_944_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg___boxed(lean_object* v_f_954_, lean_object* v_keys_955_, lean_object* v_vals_956_, lean_object* v_i_957_, lean_object* v_acc_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_){
_start:
{
lean_object* v_res_963_; 
v_res_963_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_954_, v_keys_955_, v_vals_956_, v_i_957_, v_acc_958_, v___y_959_, v___y_960_, v___y_961_);
lean_dec_ref(v___y_960_);
lean_dec_ref(v_vals_956_);
lean_dec_ref(v_keys_955_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(lean_object* v_f_964_, lean_object* v_as_965_, size_t v_i_966_, size_t v_stop_967_, lean_object* v_b_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_fst_974_; lean_object* v_snd_975_; lean_object* v_snd_976_; lean_object* v___y_981_; uint8_t v___x_988_; 
v___x_988_ = lean_usize_dec_eq(v_i_966_, v_stop_967_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; 
v___x_989_ = lean_array_uget_borrowed(v_as_965_, v_i_966_);
switch(lean_obj_tag(v___x_989_))
{
case 0:
{
lean_object* v_key_990_; lean_object* v_val_991_; lean_object* v___x_992_; 
v_key_990_ = lean_ctor_get(v___x_989_, 0);
v_val_991_ = lean_ctor_get(v___x_989_, 1);
lean_inc_ref(v_f_964_);
lean_inc_ref(v___y_970_);
lean_inc(v_val_991_);
lean_inc(v_key_990_);
v___x_992_ = lean_apply_7(v_f_964_, v_b_968_, v_key_990_, v_val_991_, v___y_969_, v___y_970_, v___y_971_, lean_box(0));
v___y_981_ = v___x_992_;
goto v___jp_980_;
}
case 1:
{
lean_object* v_node_993_; lean_object* v___x_994_; 
v_node_993_ = lean_ctor_get(v___x_989_, 0);
lean_inc(v_node_993_);
lean_inc_ref(v_f_964_);
v___x_994_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_964_, v_node_993_, v_b_968_, v___y_969_, v___y_970_, v___y_971_);
v___y_981_ = v___x_994_;
goto v___jp_980_;
}
case 2:
{
v_fst_974_ = v_b_968_;
v_snd_975_ = v___y_969_;
v_snd_976_ = v___y_971_;
goto v___jp_973_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; 
lean_dec_ref(v_f_964_);
v___x_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_995_, 0, v_b_968_);
lean_ctor_set(v___x_995_, 1, v___y_969_);
v___x_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
v___x_997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_996_);
lean_ctor_set(v___x_997_, 1, v___y_971_);
v___x_998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
return v___x_998_;
}
v___jp_973_:
{
size_t v___x_977_; size_t v___x_978_; 
v___x_977_ = ((size_t)1ULL);
v___x_978_ = lean_usize_add(v_i_966_, v___x_977_);
v_i_966_ = v___x_978_;
v_b_968_ = v_fst_974_;
v___y_969_ = v_snd_975_;
v___y_971_ = v_snd_976_;
goto _start;
}
v___jp_980_:
{
if (lean_ptr_tag(v___y_981_) == 0)
{
lean_object* v_a_982_; lean_object* v_fst_983_; 
v_a_982_ = lean_ctor_get(v___y_981_, 0);
v_fst_983_ = lean_ctor_get(v_a_982_, 0);
if (lean_obj_tag(v_fst_983_) == 0)
{
lean_dec_ref(v_f_964_);
return v___y_981_;
}
else
{
lean_object* v_a_984_; lean_object* v_snd_985_; lean_object* v_fst_986_; lean_object* v_snd_987_; 
lean_inc(v_a_982_);
lean_dec_ref_known(v___y_981_, 1);
v_a_984_ = lean_ctor_get(v_fst_983_, 0);
lean_inc(v_a_984_);
v_snd_985_ = lean_ctor_get(v_a_982_, 1);
lean_inc(v_snd_985_);
lean_dec(v_a_982_);
v_fst_986_ = lean_ctor_get(v_a_984_, 0);
lean_inc(v_fst_986_);
v_snd_987_ = lean_ctor_get(v_a_984_, 1);
lean_inc(v_snd_987_);
lean_dec(v_a_984_);
v_fst_974_ = v_fst_986_;
v_snd_975_ = v_snd_987_;
v_snd_976_ = v_snd_985_;
goto v___jp_973_;
}
}
else
{
lean_dec_ref(v_f_964_);
return v___y_981_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(lean_object* v_f_999_, lean_object* v_x_1000_, lean_object* v_x_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_){
_start:
{
if (lean_ptr_tag(v_x_1000_) == 0)
{
lean_object* v_es_1006_; lean_object* v___x_1008_; uint8_t v_isShared_1009_; uint8_t v_isSharedCheck_1022_; 
v_es_1006_ = lean_ctor_get(v_x_1000_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v_x_1000_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_1008_ = v_x_1000_;
v_isShared_1009_ = v_isSharedCheck_1022_;
goto v_resetjp_1007_;
}
else
{
lean_inc(v_es_1006_);
lean_dec(v_x_1000_);
v___x_1008_ = lean_box(0);
v_isShared_1009_ = v_isSharedCheck_1022_;
goto v_resetjp_1007_;
}
v_resetjp_1007_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = lean_array_get_size(v_es_1006_);
v___x_1012_ = lean_nat_dec_lt(v___x_1010_, v___x_1011_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1013_; lean_object* v___x_1015_; 
lean_dec_ref(v_es_1006_);
lean_dec_ref(v_f_999_);
v___x_1013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1013_, 0, v_x_1001_);
lean_ctor_set(v___x_1013_, 1, v___y_1002_);
if (v_isShared_1009_ == 0)
{
lean_ctor_set_tag(v___x_1008_, 1);
lean_ctor_set(v___x_1008_, 0, v___x_1013_);
v___x_1015_ = v___x_1008_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1013_);
v___x_1015_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
lean_ctor_set(v___x_1016_, 1, v___y_1004_);
v___x_1017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
return v___x_1017_;
}
}
else
{
size_t v___x_1019_; size_t v___x_1020_; lean_object* v___x_1021_; 
lean_del_object(v___x_1008_);
v___x_1019_ = ((size_t)0ULL);
v___x_1020_ = lean_usize_of_nat(v___x_1011_);
v___x_1021_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_999_, v_es_1006_, v___x_1019_, v___x_1020_, v_x_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
lean_dec_ref(v_es_1006_);
return v___x_1021_;
}
}
}
else
{
lean_object* v_ks_1023_; lean_object* v_vs_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v_ks_1023_ = lean_ctor_get(v_x_1000_, 0);
lean_inc_ref(v_ks_1023_);
v_vs_1024_ = lean_ctor_get(v_x_1000_, 1);
lean_inc_ref(v_vs_1024_);
lean_dec_ref_known(v_x_1000_, 2);
v___x_1025_ = lean_unsigned_to_nat(0u);
v___x_1026_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_999_, v_ks_1023_, v_vs_1024_, v___x_1025_, v_x_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
lean_dec_ref(v_vs_1024_);
lean_dec_ref(v_ks_1023_);
return v___x_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v_f_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1027_, v_x_1028_, v_x_1029_, v___y_1030_, v___y_1031_, v___y_1032_);
lean_dec_ref(v___y_1031_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg___boxed(lean_object* v_f_1035_, lean_object* v_as_1036_, lean_object* v_i_1037_, lean_object* v_stop_1038_, lean_object* v_b_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
size_t v_i_boxed_1044_; size_t v_stop_boxed_1045_; lean_object* v_res_1046_; 
v_i_boxed_1044_ = lean_unbox_usize(v_i_1037_);
lean_dec(v_i_1037_);
v_stop_boxed_1045_ = lean_unbox_usize(v_stop_1038_);
lean_dec(v_stop_1038_);
v_res_1046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1035_, v_as_1036_, v_i_boxed_1044_, v_stop_boxed_1045_, v_b_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec_ref(v_as_1036_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(lean_object* v_f_1047_, lean_object* v_x_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v___x_1055_; 
lean_inc_ref(v___y_1052_);
v___x_1055_ = lean_apply_6(v_f_1047_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, lean_box(0));
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed(lean_object* v_f_1056_, lean_object* v_x_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(v_f_1056_, v_x_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
lean_dec_ref(v___y_1061_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(lean_object* v_map_1065_, lean_object* v_f_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___f_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___f_1071_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1071_, 0, v_f_1066_);
v___x_1072_ = lean_box(0);
v___x_1073_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v___f_1071_, v_map_1065_, v___x_1072_, v___y_1067_, v___y_1068_, v___y_1069_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___boxed(lean_object* v_map_1074_, lean_object* v_f_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
v_res_1080_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1074_, v_f_1075_, v___y_1076_, v___y_1077_, v___y_1078_);
lean_dec_ref(v___y_1077_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(lean_object* v_map_1081_, lean_object* v_f_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_map_u2081_1087_; lean_object* v_map_u2082_1088_; lean_object* v___x_1089_; 
v_map_u2081_1087_ = lean_ctor_get(v_map_1081_, 0);
lean_inc_ref(v_map_u2081_1087_);
v_map_u2082_1088_ = lean_ctor_get(v_map_1081_, 1);
lean_inc_ref(v_map_u2082_1088_);
lean_dec_ref(v_map_1081_);
lean_inc_ref(v_f_1082_);
v___x_1089_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_map_u2081_1087_, v_f_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
if (lean_ptr_tag(v___x_1089_) == 0)
{
lean_object* v_a_1090_; lean_object* v_fst_1091_; 
v_a_1090_ = lean_ctor_get(v___x_1089_, 0);
v_fst_1091_ = lean_ctor_get(v_a_1090_, 0);
if (lean_obj_tag(v_fst_1091_) == 0)
{
lean_dec_ref(v_map_u2082_1088_);
lean_dec_ref(v_f_1082_);
return v___x_1089_;
}
else
{
lean_object* v_a_1092_; lean_object* v_snd_1093_; lean_object* v_snd_1094_; lean_object* v___x_1095_; 
lean_inc(v_a_1090_);
lean_dec_ref_known(v___x_1089_, 1);
v_a_1092_ = lean_ctor_get(v_fst_1091_, 0);
lean_inc(v_a_1092_);
v_snd_1093_ = lean_ctor_get(v_a_1090_, 1);
lean_inc(v_snd_1093_);
lean_dec(v_a_1090_);
v_snd_1094_ = lean_ctor_get(v_a_1092_, 1);
lean_inc(v_snd_1094_);
lean_dec(v_a_1092_);
v___x_1095_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_u2082_1088_, v_f_1082_, v_snd_1094_, v___y_1084_, v_snd_1093_);
return v___x_1095_;
}
}
else
{
lean_dec_ref(v_map_u2082_1088_);
lean_dec_ref(v_f_1082_);
return v___x_1089_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5___boxed(lean_object* v_map_1096_, lean_object* v_f_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v_map_1096_, v_f_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
lean_dec_ref(v___y_1099_);
return v_res_1102_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__1(lean_object* v_x_1104_){
_start:
{
if (!lean_is_scalar(v_x_1104_))
{
lean_object* v_head_1106_; lean_object* v_tail_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v_head_1106_ = lean_ctor_get(v_x_1104_, 0);
v_tail_1107_ = lean_ctor_get(v_x_1104_, 1);
v___x_1108_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__1___closed__0));
v___x_1109_ = lean_string_dec_eq(v_head_1106_, v___x_1108_);
if (v___x_1109_ == 0)
{
v_x_1104_ = v_tail_1107_;
goto _start;
}
else
{
return v___x_1109_;
}
}
else
{
uint8_t v___x_1105_; 
v___x_1105_ = 0;
return v___x_1105_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__1___boxed(lean_object* v_x_1111_){
_start:
{
uint8_t v_res_1112_; lean_object* v_r_1113_; 
v_res_1112_ = l_List_any___at___00LeanExport_initState_spec__1(v_x_1111_);
lean_dec(v_x_1111_);
v_r_1113_ = lean_box(v_res_1112_);
return v_r_1113_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState(lean_object* v_env_1115_, lean_object* v_cliOptions_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_){
_start:
{
lean_object* v_fst_1121_; lean_object* v_snd_1122_; lean_object* v___f_1142_; lean_object* v_recursorMap_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___f_1142_ = ((lean_object*)(l_LeanExport_initState___closed__0));
v_recursorMap_1143_ = lean_box(1);
v___x_1144_ = l_Lean_Environment_constants(v_env_1115_);
v___x_1145_ = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v___x_1144_, v___f_1142_, v_recursorMap_1143_, v_a_1117_, v_a_1118_);
if (lean_ptr_tag(v___x_1145_) == 0)
{
lean_object* v_a_1146_; lean_object* v_fst_1147_; 
v_a_1146_ = lean_ctor_get(v___x_1145_, 0);
lean_inc(v_a_1146_);
lean_dec_ref_known(v___x_1145_, 1);
v_fst_1147_ = lean_ctor_get(v_a_1146_, 0);
if (lean_obj_tag(v_fst_1147_) == 0)
{
lean_object* v_snd_1148_; lean_object* v_a_1149_; 
lean_inc_ref(v_fst_1147_);
v_snd_1148_ = lean_ctor_get(v_a_1146_, 1);
lean_inc(v_snd_1148_);
lean_dec(v_a_1146_);
v_a_1149_ = lean_ctor_get(v_fst_1147_, 0);
lean_inc(v_a_1149_);
lean_dec_ref_known(v_fst_1147_, 1);
v_fst_1121_ = v_a_1149_;
v_snd_1122_ = v_snd_1148_;
goto v___jp_1120_;
}
else
{
lean_object* v_a_1150_; lean_object* v_snd_1151_; lean_object* v_snd_1152_; 
v_a_1150_ = lean_ctor_get(v_fst_1147_, 0);
lean_inc(v_a_1150_);
v_snd_1151_ = lean_ctor_get(v_a_1146_, 1);
lean_inc(v_snd_1151_);
lean_dec(v_a_1146_);
v_snd_1152_ = lean_ctor_get(v_a_1150_, 1);
lean_inc(v_snd_1152_);
lean_dec(v_a_1150_);
v_fst_1121_ = v_snd_1152_;
v_snd_1122_ = v_snd_1151_;
goto v___jp_1120_;
}
}
else
{
lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1160_; 
v_a_1153_ = lean_ctor_get(v___x_1145_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1155_ = v___x_1145_;
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v___x_1145_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
if (v_isShared_1156_ == 0)
{
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_a_1153_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
v___jp_1120_:
{
lean_object* v_visitedNames_1123_; lean_object* v_visitedLevels_1124_; lean_object* v_visitedExprs_1125_; lean_object* v_visitedConstants_1126_; lean_object* v_noMDataExprs_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1140_; 
v_visitedNames_1123_ = lean_ctor_get(v_snd_1122_, 0);
v_visitedLevels_1124_ = lean_ctor_get(v_snd_1122_, 1);
v_visitedExprs_1125_ = lean_ctor_get(v_snd_1122_, 2);
v_visitedConstants_1126_ = lean_ctor_get(v_snd_1122_, 3);
v_noMDataExprs_1127_ = lean_ctor_get(v_snd_1122_, 4);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_snd_1122_);
if (v_isSharedCheck_1140_ == 0)
{
lean_object* v_unused_1141_; 
v_unused_1141_ = lean_ctor_get(v_snd_1122_, 5);
lean_dec(v_unused_1141_);
v___x_1129_ = v_snd_1122_;
v_isShared_1130_ = v_isSharedCheck_1140_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_noMDataExprs_1127_);
lean_inc(v_visitedConstants_1126_);
lean_inc(v_visitedExprs_1125_);
lean_inc(v_visitedLevels_1124_);
lean_inc(v_visitedNames_1123_);
lean_dec(v_snd_1122_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1140_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1131_; uint8_t v___x_1132_; uint8_t v___x_1133_; uint8_t v___x_1134_; lean_object* v___x_1136_; 
v___x_1131_ = lean_box(0);
v___x_1132_ = l_List_any___at___00LeanExport_initState_spec__0(v_cliOptions_1116_);
v___x_1133_ = l_List_any___at___00LeanExport_initState_spec__1(v_cliOptions_1116_);
v___x_1134_ = l_List_any___at___00LeanExport_initState_spec__2(v_cliOptions_1116_);
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 5, v_fst_1121_);
v___x_1136_ = v___x_1129_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_visitedNames_1123_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_visitedLevels_1124_);
lean_ctor_set(v_reuseFailAlloc_1139_, 2, v_visitedExprs_1125_);
lean_ctor_set(v_reuseFailAlloc_1139_, 3, v_visitedConstants_1126_);
lean_ctor_set(v_reuseFailAlloc_1139_, 4, v_noMDataExprs_1127_);
lean_ctor_set(v_reuseFailAlloc_1139_, 5, v_fst_1121_);
v___x_1136_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*6, v___x_1132_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*6 + 1, v___x_1133_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*6 + 2, v___x_1134_);
v___x_1137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1137_, 0, v___x_1131_);
lean_ctor_set(v___x_1137_, 1, v___x_1136_);
v___x_1138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
return v___x_1138_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___boxed(lean_object* v_env_1161_, lean_object* v_cliOptions_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l_LeanExport_initState(v_env_1161_, v_cliOptions_1162_, v_a_1163_, v_a_1164_);
lean_dec_ref(v_a_1163_);
lean_dec(v_cliOptions_1162_);
lean_dec_ref(v_env_1161_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3(lean_object* v_val_1167_, lean_object* v_k_1168_, lean_object* v_t_1169_, lean_object* v_hl_1170_){
_start:
{
lean_object* v___x_1171_; 
v___x_1171_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_1167_, v_k_1168_, v_t_1169_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(lean_object* v_val_1172_, lean_object* v_as_1173_, lean_object* v_as_x27_1174_, lean_object* v_b_1175_, lean_object* v_a_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_1172_, v_as_x27_1174_, v_b_1175_, v___y_1178_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___boxed(lean_object* v_val_1181_, lean_object* v_as_1182_, lean_object* v_as_x27_1183_, lean_object* v_b_1184_, lean_object* v_a_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(v_val_1181_, v_as_1182_, v_as_x27_1183_, v_b_1184_, v_a_1185_, v___y_1186_, v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v_as_x27_1183_);
lean_dec(v_as_1182_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(lean_object* v_00_u03b1_1190_, lean_object* v_t_1191_, lean_object* v_f_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_1191_, v_f_1192_, v___y_1193_, v___y_1194_, v___y_1195_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___boxed(lean_object* v_00_u03b1_1198_, lean_object* v_t_1199_, lean_object* v_f_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(v_00_u03b1_1198_, v_t_1199_, v_f_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
lean_dec_ref(v___y_1202_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(lean_object* v_00_u03b2_1206_, lean_object* v_map_1207_, lean_object* v_f_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1207_, v_f_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1214_, lean_object* v_map_1215_, lean_object* v_f_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(v_00_u03b2_1214_, v_map_1215_, v_f_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
lean_dec_ref(v___y_1218_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(lean_object* v_00_u03b1_1222_, lean_object* v_00_u03c3_1223_, lean_object* v_t_1224_, lean_object* v_f_1225_, lean_object* v_init_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_1224_, v_f_1225_, v_init_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___boxed(lean_object* v_00_u03b1_1232_, lean_object* v_00_u03c3_1233_, lean_object* v_t_1234_, lean_object* v_f_1235_, lean_object* v_init_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(v_00_u03b1_1232_, v_00_u03c3_1233_, v_t_1234_, v_f_1235_, v_init_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
lean_dec_ref(v___y_1238_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(lean_object* v_map_1242_, lean_object* v_f_1243_, lean_object* v_init_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1243_, v_map_1242_, v_init_1244_, v___y_1245_, v___y_1246_, v___y_1247_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg___boxed(lean_object* v_map_1250_, lean_object* v_f_1251_, lean_object* v_init_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
lean_object* v_res_1257_; 
v_res_1257_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(v_map_1250_, v_f_1251_, v_init_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
lean_dec_ref(v___y_1254_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(lean_object* v_00_u03c3_1258_, lean_object* v_00_u03b2_1259_, lean_object* v_map_1260_, lean_object* v_f_1261_, lean_object* v_init_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
lean_object* v___x_1267_; 
v___x_1267_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1261_, v_map_1260_, v_init_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___boxed(lean_object* v_00_u03c3_1268_, lean_object* v_00_u03b2_1269_, lean_object* v_map_1270_, lean_object* v_f_1271_, lean_object* v_init_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
lean_object* v_res_1277_; 
v_res_1277_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(v_00_u03c3_1268_, v_00_u03b2_1269_, v_map_1270_, v_f_1271_, v_init_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
lean_dec_ref(v___y_1274_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(lean_object* v_00_u03b1_1278_, lean_object* v_00_u03c3_1279_, lean_object* v_t_1280_, lean_object* v_f_1281_, lean_object* v_init_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_){
_start:
{
lean_object* v___x_1287_; 
v___x_1287_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_1280_, v_f_1281_, v_init_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___boxed(lean_object* v_00_u03b1_1288_, lean_object* v_00_u03c3_1289_, lean_object* v_t_1290_, lean_object* v_f_1291_, lean_object* v_init_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(v_00_u03b1_1288_, v_00_u03c3_1289_, v_t_1290_, v_f_1291_, v_init_1292_, v___y_1293_, v___y_1294_, v___y_1295_);
lean_dec_ref(v___y_1294_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(lean_object* v_00_u03c3_1298_, lean_object* v_00_u03b1_1299_, lean_object* v_00_u03b2_1300_, lean_object* v_f_1301_, lean_object* v_x_1302_, lean_object* v_x_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
lean_object* v___x_1308_; 
v___x_1308_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1301_, v_x_1302_, v_x_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___boxed(lean_object* v_00_u03c3_1309_, lean_object* v_00_u03b1_1310_, lean_object* v_00_u03b2_1311_, lean_object* v_f_1312_, lean_object* v_x_1313_, lean_object* v_x_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_){
_start:
{
lean_object* v_res_1319_; 
v_res_1319_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(v_00_u03c3_1309_, v_00_u03b1_1310_, v_00_u03b2_1311_, v_f_1312_, v_x_1313_, v_x_1314_, v___y_1315_, v___y_1316_, v___y_1317_);
lean_dec_ref(v___y_1316_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(lean_object* v_00_u03b1_1320_, lean_object* v_00_u03c3_1321_, lean_object* v_t_1322_, lean_object* v_f_1323_, lean_object* v_init_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_1322_, v_f_1323_, v_init_1324_, v___y_1325_, v___y_1326_, v___y_1327_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1330_, lean_object* v_00_u03c3_1331_, lean_object* v_t_1332_, lean_object* v_f_1333_, lean_object* v_init_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(v_00_u03b1_1330_, v_00_u03c3_1331_, v_t_1332_, v_f_1333_, v_init_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
lean_dec_ref(v___y_1336_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(lean_object* v_00_u03b1_1340_, lean_object* v_00_u03c3_1341_, lean_object* v_f_1342_, lean_object* v_as_1343_, size_t v_i_1344_, size_t v_stop_1345_, lean_object* v_b_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_1342_, v_as_1343_, v_i_1344_, v_stop_1345_, v_b_1346_, v___y_1347_, v___y_1348_, v___y_1349_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1352_, lean_object* v_00_u03c3_1353_, lean_object* v_f_1354_, lean_object* v_as_1355_, lean_object* v_i_1356_, lean_object* v_stop_1357_, lean_object* v_b_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
size_t v_i_boxed_1363_; size_t v_stop_boxed_1364_; lean_object* v_res_1365_; 
v_i_boxed_1363_ = lean_unbox_usize(v_i_1356_);
lean_dec(v_i_1356_);
v_stop_boxed_1364_ = lean_unbox_usize(v_stop_1357_);
lean_dec(v_stop_1357_);
v_res_1365_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(v_00_u03b1_1352_, v_00_u03c3_1353_, v_f_1354_, v_as_1355_, v_i_boxed_1363_, v_stop_boxed_1364_, v_b_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec_ref(v_as_1355_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(lean_object* v_00_u03b1_1366_, lean_object* v_00_u03b2_1367_, lean_object* v_00_u03c3_1368_, lean_object* v_f_1369_, lean_object* v_as_1370_, size_t v_i_1371_, size_t v_stop_1372_, lean_object* v_b_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1369_, v_as_1370_, v_i_1371_, v_stop_1372_, v_b_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___boxed(lean_object* v_00_u03b1_1379_, lean_object* v_00_u03b2_1380_, lean_object* v_00_u03c3_1381_, lean_object* v_f_1382_, lean_object* v_as_1383_, lean_object* v_i_1384_, lean_object* v_stop_1385_, lean_object* v_b_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
size_t v_i_boxed_1391_; size_t v_stop_boxed_1392_; lean_object* v_res_1393_; 
v_i_boxed_1391_ = lean_unbox_usize(v_i_1384_);
lean_dec(v_i_1384_);
v_stop_boxed_1392_ = lean_unbox_usize(v_stop_1385_);
lean_dec(v_stop_1385_);
v_res_1393_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(v_00_u03b1_1379_, v_00_u03b2_1380_, v_00_u03c3_1381_, v_f_1382_, v_as_1383_, v_i_boxed_1391_, v_stop_boxed_1392_, v_b_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec_ref(v_as_1383_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(lean_object* v_00_u03c3_1394_, lean_object* v_00_u03b1_1395_, lean_object* v_00_u03b2_1396_, lean_object* v_f_1397_, lean_object* v_keys_1398_, lean_object* v_vals_1399_, lean_object* v_heq_1400_, lean_object* v_i_1401_, lean_object* v_acc_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
lean_object* v___x_1407_; 
v___x_1407_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_1397_, v_keys_1398_, v_vals_1399_, v_i_1401_, v_acc_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___boxed(lean_object* v_00_u03c3_1408_, lean_object* v_00_u03b1_1409_, lean_object* v_00_u03b2_1410_, lean_object* v_f_1411_, lean_object* v_keys_1412_, lean_object* v_vals_1413_, lean_object* v_heq_1414_, lean_object* v_i_1415_, lean_object* v_acc_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(v_00_u03c3_1408_, v_00_u03b1_1409_, v_00_u03b2_1410_, v_f_1411_, v_keys_1412_, v_vals_1413_, v_heq_1414_, v_i_1415_, v_acc_1416_, v___y_1417_, v___y_1418_, v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec_ref(v_vals_1413_);
lean_dec_ref(v_keys_1412_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_1422_, lean_object* v_00_u03c3_1423_, lean_object* v_f_1424_, lean_object* v_as_1425_, size_t v_i_1426_, size_t v_stop_1427_, lean_object* v_b_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_1424_, v_as_1425_, v_i_1426_, v_stop_1427_, v_b_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_1434_, lean_object* v_00_u03c3_1435_, lean_object* v_f_1436_, lean_object* v_as_1437_, lean_object* v_i_1438_, lean_object* v_stop_1439_, lean_object* v_b_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
size_t v_i_boxed_1445_; size_t v_stop_boxed_1446_; lean_object* v_res_1447_; 
v_i_boxed_1445_ = lean_unbox_usize(v_i_1438_);
lean_dec(v_i_1438_);
v_stop_boxed_1446_ = lean_unbox_usize(v_stop_1439_);
lean_dec(v_stop_1439_);
v_res_1447_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(v_00_u03b1_1434_, v_00_u03c3_1435_, v_f_1436_, v_as_1437_, v_i_boxed_1445_, v_stop_boxed_1446_, v_b_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
lean_dec_ref(v___y_1442_);
lean_dec_ref(v_as_1437_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(lean_object* v_inst_1448_, lean_object* v_inst_1449_, lean_object* v_x_1450_, lean_object* v_getM_1451_, lean_object* v_setM_1452_, lean_object* v_rec_1453_, lean_object* v_write_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_){
_start:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_inc_ref(v_getM_1451_);
lean_inc_ref(v_a_1456_);
v___x_1458_ = lean_apply_1(v_getM_1451_, v_a_1456_);
lean_inc(v_x_1450_);
lean_inc_ref(v_inst_1448_);
lean_inc_ref(v_inst_1449_);
v___x_1459_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1449_, v_inst_1448_, v___x_1458_, v_x_1450_);
lean_dec_ref(v___x_1458_);
if (lean_obj_tag(v___x_1459_) == 1)
{
lean_object* v_val_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1468_; 
lean_dec_ref(v_write_1454_);
lean_dec_ref(v_rec_1453_);
lean_dec_ref(v_setM_1452_);
lean_dec_ref(v_getM_1451_);
lean_dec(v_x_1450_);
lean_dec_ref(v_inst_1449_);
lean_dec_ref(v_inst_1448_);
v_val_1460_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1468_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1462_ = v___x_1459_;
v_isShared_1463_ = v_isSharedCheck_1468_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_val_1460_);
lean_dec(v___x_1459_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1468_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v___x_1464_; lean_object* v___x_1466_; 
v___x_1464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1464_, 0, v_val_1460_);
lean_ctor_set(v___x_1464_, 1, v_a_1456_);
if (v_isShared_1463_ == 0)
{
lean_ctor_set_tag(v___x_1462_, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1464_);
v___x_1466_ = v___x_1462_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v___x_1464_);
v___x_1466_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
return v___x_1466_;
}
}
}
else
{
lean_object* v___x_1469_; 
lean_dec(v___x_1459_);
lean_inc_ref(v_a_1455_);
v___x_1469_ = lean_apply_3(v_rec_1453_, v_a_1455_, v_a_1456_, lean_box(0));
if (lean_ptr_tag(v___x_1469_) == 0)
{
lean_object* v_a_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1510_; 
v_a_1470_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1510_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1510_ == 0)
{
v___x_1472_ = v___x_1469_;
v_isShared_1473_ = v_isSharedCheck_1510_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_a_1470_);
lean_dec(v___x_1469_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1510_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v_fst_1474_; lean_object* v_snd_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1509_; 
v_fst_1474_ = lean_ctor_get(v_a_1470_, 0);
v_snd_1475_ = lean_ctor_get(v_a_1470_, 1);
v_isSharedCheck_1509_ = !lean_is_exclusive(v_a_1470_);
if (v_isSharedCheck_1509_ == 0)
{
v___x_1477_ = v_a_1470_;
v_isShared_1478_ = v_isSharedCheck_1509_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_snd_1475_);
lean_inc(v_fst_1474_);
lean_dec(v_a_1470_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1509_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v___x_1479_; lean_object* v_size_1480_; lean_object* v_snd_1482_; lean_object* v_out_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
lean_inc_ref(v_getM_1451_);
lean_inc(v_snd_1475_);
v___x_1479_ = lean_apply_1(v_getM_1451_, v_snd_1475_);
v_size_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc_n(v_size_1480_, 2);
lean_dec_ref(v___x_1479_);
v_out_1492_ = lean_ctor_get(v_a_1455_, 1);
v___x_1493_ = lean_st_ref_take(v_out_1492_);
v___x_1494_ = lean_apply_3(v_write_1454_, v_size_1480_, v_fst_1474_, v___x_1493_);
v___x_1495_ = lean_st_ref_put(v_out_1492_, v___x_1494_);
v___x_1496_ = lean_st_ref_get(v_out_1492_);
v___x_1497_ = lean_unsigned_to_nat(1048576u);
v___x_1498_ = lean_byte_array_size(v___x_1496_);
lean_dec(v___x_1496_);
v___x_1499_ = lean_nat_dec_le(v___x_1497_, v___x_1498_);
if (v___x_1499_ == 0)
{
v_snd_1482_ = v_snd_1475_;
goto v___jp_1481_;
}
else
{
lean_object* v___x_1500_; 
v___x_1500_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1492_);
if (lean_ptr_tag(v___x_1500_) == 0)
{
lean_dec_ref_known(v___x_1500_, 1);
v_snd_1482_ = v_snd_1475_;
goto v___jp_1481_;
}
else
{
lean_object* v_a_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1508_; 
lean_dec(v_size_1480_);
lean_del_object(v___x_1477_);
lean_dec(v_snd_1475_);
lean_del_object(v___x_1472_);
lean_dec_ref(v_setM_1452_);
lean_dec_ref(v_getM_1451_);
lean_dec(v_x_1450_);
lean_dec_ref(v_inst_1449_);
lean_dec_ref(v_inst_1448_);
v_a_1501_ = lean_ctor_get(v___x_1500_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v___x_1500_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1503_ = v___x_1500_;
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_a_1501_);
lean_dec(v___x_1500_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v___x_1506_; 
if (v_isShared_1504_ == 0)
{
v___x_1506_ = v___x_1503_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_a_1501_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
}
}
v___jp_1481_:
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
lean_inc_ref(v_snd_1482_);
v___x_1483_ = lean_apply_1(v_getM_1451_, v_snd_1482_);
lean_inc(v_size_1480_);
v___x_1484_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1449_, v_inst_1448_, v___x_1483_, v_x_1450_, v_size_1480_);
v___x_1485_ = lean_apply_2(v_setM_1452_, v_snd_1482_, v___x_1484_);
if (v_isShared_1478_ == 0)
{
lean_ctor_set(v___x_1477_, 1, v___x_1485_);
lean_ctor_set(v___x_1477_, 0, v_size_1480_);
v___x_1487_ = v___x_1477_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_size_1480_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
lean_object* v___x_1489_; 
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 0, v___x_1487_);
v___x_1489_ = v___x_1472_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1487_);
v___x_1489_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
return v___x_1489_;
}
}
}
}
}
}
else
{
lean_object* v_a_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1518_; 
lean_dec_ref(v_write_1454_);
lean_dec_ref(v_setM_1452_);
lean_dec_ref(v_getM_1451_);
lean_dec(v_x_1450_);
lean_dec_ref(v_inst_1449_);
lean_dec_ref(v_inst_1448_);
v_a_1511_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1518_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1518_ == 0)
{
v___x_1513_ = v___x_1469_;
v_isShared_1514_ = v_isSharedCheck_1518_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_a_1511_);
lean_dec(v___x_1469_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1518_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1516_; 
if (v_isShared_1514_ == 0)
{
v___x_1516_ = v___x_1513_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v_a_1511_);
v___x_1516_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
return v___x_1516_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg___boxed(lean_object* v_inst_1519_, lean_object* v_inst_1520_, lean_object* v_x_1521_, lean_object* v_getM_1522_, lean_object* v_setM_1523_, lean_object* v_rec_1524_, lean_object* v_write_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(v_inst_1519_, v_inst_1520_, v_x_1521_, v_getM_1522_, v_setM_1523_, v_rec_1524_, v_write_1525_, v_a_1526_, v_a_1527_);
lean_dec_ref(v_a_1526_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx(lean_object* v_00_u03b1_1530_, lean_object* v_00_u03c3_1531_, lean_object* v_inst_1532_, lean_object* v_inst_1533_, lean_object* v_x_1534_, lean_object* v_getM_1535_, lean_object* v_setM_1536_, lean_object* v_rec_1537_, lean_object* v_write_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_){
_start:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; 
lean_inc_ref(v_getM_1535_);
lean_inc_ref(v_a_1540_);
v___x_1542_ = lean_apply_1(v_getM_1535_, v_a_1540_);
lean_inc(v_x_1534_);
lean_inc_ref(v_inst_1532_);
lean_inc_ref(v_inst_1533_);
v___x_1543_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1533_, v_inst_1532_, v___x_1542_, v_x_1534_);
lean_dec_ref(v___x_1542_);
if (lean_obj_tag(v___x_1543_) == 1)
{
lean_object* v_val_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1552_; 
lean_dec_ref(v_write_1538_);
lean_dec_ref(v_rec_1537_);
lean_dec_ref(v_setM_1536_);
lean_dec_ref(v_getM_1535_);
lean_dec(v_x_1534_);
lean_dec_ref(v_inst_1533_);
lean_dec_ref(v_inst_1532_);
v_val_1544_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1552_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1552_ == 0)
{
v___x_1546_ = v___x_1543_;
v_isShared_1547_ = v_isSharedCheck_1552_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_val_1544_);
lean_dec(v___x_1543_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1552_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1548_; lean_object* v___x_1550_; 
v___x_1548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1548_, 0, v_val_1544_);
lean_ctor_set(v___x_1548_, 1, v_a_1540_);
if (v_isShared_1547_ == 0)
{
lean_ctor_set_tag(v___x_1546_, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1548_);
v___x_1550_ = v___x_1546_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v___x_1548_);
v___x_1550_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
return v___x_1550_;
}
}
}
else
{
lean_object* v___x_1553_; 
lean_dec(v___x_1543_);
lean_inc_ref(v_a_1539_);
v___x_1553_ = lean_apply_3(v_rec_1537_, v_a_1539_, v_a_1540_, lean_box(0));
if (lean_ptr_tag(v___x_1553_) == 0)
{
lean_object* v_a_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1594_; 
v_a_1554_ = lean_ctor_get(v___x_1553_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v___x_1553_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1556_ = v___x_1553_;
v_isShared_1557_ = v_isSharedCheck_1594_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_a_1554_);
lean_dec(v___x_1553_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1594_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v_fst_1558_; lean_object* v_snd_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1593_; 
v_fst_1558_ = lean_ctor_get(v_a_1554_, 0);
v_snd_1559_ = lean_ctor_get(v_a_1554_, 1);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_a_1554_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1561_ = v_a_1554_;
v_isShared_1562_ = v_isSharedCheck_1593_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_snd_1559_);
lean_inc(v_fst_1558_);
lean_dec(v_a_1554_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1593_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1563_; lean_object* v_size_1564_; lean_object* v_snd_1566_; lean_object* v_out_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
lean_inc_ref(v_getM_1535_);
lean_inc(v_snd_1559_);
v___x_1563_ = lean_apply_1(v_getM_1535_, v_snd_1559_);
v_size_1564_ = lean_ctor_get(v___x_1563_, 0);
lean_inc_n(v_size_1564_, 2);
lean_dec_ref(v___x_1563_);
v_out_1576_ = lean_ctor_get(v_a_1539_, 1);
v___x_1577_ = lean_st_ref_take(v_out_1576_);
v___x_1578_ = lean_apply_3(v_write_1538_, v_size_1564_, v_fst_1558_, v___x_1577_);
v___x_1579_ = lean_st_ref_put(v_out_1576_, v___x_1578_);
v___x_1580_ = lean_st_ref_get(v_out_1576_);
v___x_1581_ = lean_unsigned_to_nat(1048576u);
v___x_1582_ = lean_byte_array_size(v___x_1580_);
lean_dec(v___x_1580_);
v___x_1583_ = lean_nat_dec_le(v___x_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
v_snd_1566_ = v_snd_1559_;
goto v___jp_1565_;
}
else
{
lean_object* v___x_1584_; 
v___x_1584_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1576_);
if (lean_ptr_tag(v___x_1584_) == 0)
{
lean_dec_ref_known(v___x_1584_, 1);
v_snd_1566_ = v_snd_1559_;
goto v___jp_1565_;
}
else
{
lean_object* v_a_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1592_; 
lean_dec(v_size_1564_);
lean_del_object(v___x_1561_);
lean_dec(v_snd_1559_);
lean_del_object(v___x_1556_);
lean_dec_ref(v_setM_1536_);
lean_dec_ref(v_getM_1535_);
lean_dec(v_x_1534_);
lean_dec_ref(v_inst_1533_);
lean_dec_ref(v_inst_1532_);
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
v_isSharedCheck_1592_ = !lean_is_exclusive(v___x_1584_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1587_ = v___x_1584_;
v_isShared_1588_ = v_isSharedCheck_1592_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_a_1585_);
lean_dec(v___x_1584_);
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
v___jp_1565_:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1571_; 
lean_inc_ref(v_snd_1566_);
v___x_1567_ = lean_apply_1(v_getM_1535_, v_snd_1566_);
lean_inc(v_size_1564_);
v___x_1568_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1533_, v_inst_1532_, v___x_1567_, v_x_1534_, v_size_1564_);
v___x_1569_ = lean_apply_2(v_setM_1536_, v_snd_1566_, v___x_1568_);
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 1, v___x_1569_);
lean_ctor_set(v___x_1561_, 0, v_size_1564_);
v___x_1571_ = v___x_1561_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v_size_1564_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v___x_1569_);
v___x_1571_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1573_; 
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 0, v___x_1571_);
v___x_1573_ = v___x_1556_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v___x_1571_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
}
}
}
}
else
{
lean_object* v_a_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1602_; 
lean_dec_ref(v_write_1538_);
lean_dec_ref(v_setM_1536_);
lean_dec_ref(v_getM_1535_);
lean_dec(v_x_1534_);
lean_dec_ref(v_inst_1533_);
lean_dec_ref(v_inst_1532_);
v_a_1595_ = lean_ctor_get(v___x_1553_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1553_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1597_ = v___x_1553_;
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_a_1595_);
lean_dec(v___x_1553_);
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
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___boxed(lean_object* v_00_u03b1_1603_, lean_object* v_00_u03c3_1604_, lean_object* v_inst_1605_, lean_object* v_inst_1606_, lean_object* v_x_1607_, lean_object* v_getM_1608_, lean_object* v_setM_1609_, lean_object* v_rec_1610_, lean_object* v_write_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l___private_LeanExport_Basic_0__LeanExport_getIdx(v_00_u03b1_1603_, v_00_u03c3_1604_, v_inst_1605_, v_inst_1606_, v_x_1607_, v_getM_1608_, v_setM_1609_, v_rec_1610_, v_write_1611_, v_a_1612_, v_a_1613_);
lean_dec_ref(v_a_1612_);
return v_res_1615_;
}
}
static lean_object* _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1616_; 
v___x_1616_ = l_instMonadEIO___redArg();
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(lean_object* v_msg_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
lean_object* v___x_1621_; lean_object* v___f_1622_; lean_object* v___f_1623_; lean_object* v___f_1624_; lean_object* v___f_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___f_1634_; lean_object* v___x_671__overap_1635_; lean_object* v___x_1636_; 
v___x_1621_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1622_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1622_, 0, v___x_1621_);
v___f_1623_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1623_, 0, v___x_1621_);
v___f_1624_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1624_, 0, v___x_1621_);
v___f_1625_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1625_, 0, v___x_1621_);
v___x_1626_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1626_, 0, lean_box(0));
lean_closure_set(v___x_1626_, 1, lean_box(0));
lean_closure_set(v___x_1626_, 2, v___x_1621_);
v___x_1627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1626_);
lean_ctor_set(v___x_1627_, 1, v___f_1622_);
v___x_1628_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1628_, 0, lean_box(0));
lean_closure_set(v___x_1628_, 1, lean_box(0));
lean_closure_set(v___x_1628_, 2, v___x_1621_);
v___x_1629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1627_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
lean_ctor_set(v___x_1629_, 2, v___f_1623_);
lean_ctor_set(v___x_1629_, 3, v___f_1624_);
lean_ctor_set(v___x_1629_, 4, v___f_1625_);
v___x_1630_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1630_, 0, lean_box(0));
lean_closure_set(v___x_1630_, 1, lean_box(0));
lean_closure_set(v___x_1630_, 2, v___x_1621_);
v___x_1631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1629_);
lean_ctor_set(v___x_1631_, 1, v___x_1630_);
v___x_1632_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedNameRec));
v___x_1633_ = l_instInhabitedOfMonad___redArg(v___x_1631_, v___x_1632_);
v___f_1634_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1634_, 0, v___x_1633_);
v___x_671__overap_1635_ = lean_panic_fn_borrowed(v___f_1634_, v_msg_1617_);
lean_dec_ref(v___f_1634_);
lean_inc_ref(v___y_1618_);
v___x_1636_ = lean_apply_3(v___x_671__overap_1635_, v___y_1618_, v___y_1619_, lean_box(0));
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___boxed(lean_object* v_msg_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v_res_1641_; 
v_res_1641_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v_msg_1637_, v___y_1638_, v___y_1639_);
lean_dec_ref(v___y_1638_);
return v_res_1641_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(lean_object* v_a_1642_, lean_object* v_x_1643_){
_start:
{
if (!lean_is_scalar(v_x_1643_))
{
lean_object* v_key_1645_; lean_object* v_value_1646_; lean_object* v_tail_1647_; uint8_t v___x_1648_; 
v_key_1645_ = lean_ctor_get(v_x_1643_, 0);
v_value_1646_ = lean_ctor_get(v_x_1643_, 1);
v_tail_1647_ = lean_ctor_get(v_x_1643_, 2);
v___x_1648_ = lean_name_eq(v_key_1645_, v_a_1642_);
if (v___x_1648_ == 0)
{
v_x_1643_ = v_tail_1647_;
goto _start;
}
else
{
lean_object* v___x_1650_; 
lean_inc(v_value_1646_);
v___x_1650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1650_, 0, v_value_1646_);
return v___x_1650_;
}
}
else
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_box(0);
return v___x_1644_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg___boxed(lean_object* v_a_1651_, lean_object* v_x_1652_){
_start:
{
lean_object* v_res_1653_; 
v_res_1653_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1651_, v_x_1652_);
lean_dec(v_x_1652_);
lean_dec(v_a_1651_);
return v_res_1653_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(lean_object* v_m_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v_buckets_1656_; lean_object* v___x_1657_; uint64_t v___y_1659_; 
v_buckets_1656_ = lean_ctor_get(v_m_1654_, 1);
v___x_1657_ = lean_array_get_size(v_buckets_1656_);
if (lean_obj_tag(v_a_1655_) == 0)
{
uint64_t v___x_1673_; 
v___x_1673_ = 1723ULL;
v___y_1659_ = v___x_1673_;
goto v___jp_1658_;
}
else
{
uint64_t v_hash_1674_; 
v_hash_1674_ = lean_ctor_get_uint64(v_a_1655_, sizeof(void*)*2);
v___y_1659_ = v_hash_1674_;
goto v___jp_1658_;
}
v___jp_1658_:
{
uint64_t v___x_1660_; uint64_t v___x_1661_; uint64_t v_fold_1662_; uint64_t v___x_1663_; uint64_t v___x_1664_; uint64_t v___x_1665_; size_t v___x_1666_; size_t v___x_1667_; size_t v___x_1668_; size_t v___x_1669_; size_t v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___x_1660_ = 32ULL;
v___x_1661_ = lean_uint64_shift_right(v___y_1659_, v___x_1660_);
v_fold_1662_ = lean_uint64_xor(v___y_1659_, v___x_1661_);
v___x_1663_ = 16ULL;
v___x_1664_ = lean_uint64_shift_right(v_fold_1662_, v___x_1663_);
v___x_1665_ = lean_uint64_xor(v_fold_1662_, v___x_1664_);
v___x_1666_ = lean_uint64_to_usize(v___x_1665_);
v___x_1667_ = lean_usize_of_nat(v___x_1657_);
v___x_1668_ = ((size_t)1ULL);
v___x_1669_ = lean_usize_sub(v___x_1667_, v___x_1668_);
v___x_1670_ = lean_usize_land(v___x_1666_, v___x_1669_);
v___x_1671_ = lean_array_uget_borrowed(v_buckets_1656_, v___x_1670_);
v___x_1672_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1655_, v___x_1671_);
return v___x_1672_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg___boxed(lean_object* v_m_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1675_, v_a_1676_);
lean_dec(v_a_1676_);
lean_dec_ref(v_m_1675_);
return v_res_1677_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1681_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1682_ = lean_unsigned_to_nat(18u);
v___x_1683_ = lean_unsigned_to_nat(154u);
v___x_1684_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__1));
v___x_1685_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1686_ = l_mkPanicMessageWithDecl(v___x_1685_, v___x_1684_, v___x_1683_, v___x_1682_, v___x_1681_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName(lean_object* v_n_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_){
_start:
{
lean_object* v___y_1692_; lean_object* v_visitedNames_1693_; lean_object* v_visitedLevels_1694_; lean_object* v_visitedExprs_1695_; lean_object* v_visitedConstants_1696_; lean_object* v_noMDataExprs_1697_; uint8_t v_exportMData_1698_; uint8_t v_exportUnsafe_1699_; uint8_t v_ignoreMissing_1700_; lean_object* v_recursorMap_1701_; lean_object* v_fst_1707_; lean_object* v_snd_1708_; lean_object* v_visitedNames_1736_; lean_object* v___x_1737_; 
v_visitedNames_1736_ = lean_ctor_get(v_a_1689_, 0);
v___x_1737_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_visitedNames_1736_, v_n_1687_);
if (lean_obj_tag(v___x_1737_) == 1)
{
lean_object* v_val_1738_; lean_object* v___x_1740_; uint8_t v_isShared_1741_; uint8_t v_isSharedCheck_1746_; 
lean_dec(v_n_1687_);
v_val_1738_ = lean_ctor_get(v___x_1737_, 0);
v_isSharedCheck_1746_ = !lean_is_exclusive(v___x_1737_);
if (v_isSharedCheck_1746_ == 0)
{
v___x_1740_ = v___x_1737_;
v_isShared_1741_ = v_isSharedCheck_1746_;
goto v_resetjp_1739_;
}
else
{
lean_inc(v_val_1738_);
lean_dec(v___x_1737_);
v___x_1740_ = lean_box(0);
v_isShared_1741_ = v_isSharedCheck_1746_;
goto v_resetjp_1739_;
}
v_resetjp_1739_:
{
lean_object* v___x_1742_; lean_object* v___x_1744_; 
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v_val_1738_);
lean_ctor_set(v___x_1742_, 1, v_a_1689_);
if (v_isShared_1741_ == 0)
{
lean_ctor_set_tag(v___x_1740_, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1742_);
v___x_1744_ = v___x_1740_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1742_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
return v___x_1744_;
}
}
}
else
{
lean_dec(v___x_1737_);
switch(lean_obj_tag(v_n_1687_))
{
case 0:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1747_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3, &l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3);
v___x_1748_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v___x_1747_, v_a_1688_, v_a_1689_);
if (lean_ptr_tag(v___x_1748_) == 0)
{
lean_object* v_a_1749_; lean_object* v_fst_1750_; lean_object* v_snd_1751_; 
v_a_1749_ = lean_ctor_get(v___x_1748_, 0);
lean_inc(v_a_1749_);
lean_dec_ref_known(v___x_1748_, 1);
v_fst_1750_ = lean_ctor_get(v_a_1749_, 0);
lean_inc(v_fst_1750_);
v_snd_1751_ = lean_ctor_get(v_a_1749_, 1);
lean_inc(v_snd_1751_);
lean_dec(v_a_1749_);
v_fst_1707_ = v_fst_1750_;
v_snd_1708_ = v_snd_1751_;
goto v___jp_1706_;
}
else
{
lean_object* v_a_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1759_; 
v_a_1752_ = lean_ctor_get(v___x_1748_, 0);
v_isSharedCheck_1759_ = !lean_is_exclusive(v___x_1748_);
if (v_isSharedCheck_1759_ == 0)
{
v___x_1754_ = v___x_1748_;
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_a_1752_);
lean_dec(v___x_1748_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1757_; 
if (v_isShared_1755_ == 0)
{
v___x_1757_ = v___x_1754_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v_a_1752_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
return v___x_1757_;
}
}
}
}
case 1:
{
lean_object* v_pre_1760_; lean_object* v_str_1761_; lean_object* v___x_1762_; 
v_pre_1760_ = lean_ctor_get(v_n_1687_, 0);
v_str_1761_ = lean_ctor_get(v_n_1687_, 1);
lean_inc(v_pre_1760_);
v___x_1762_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1760_, v_a_1688_, v_a_1689_);
if (lean_ptr_tag(v___x_1762_) == 0)
{
lean_object* v_a_1763_; lean_object* v_fst_1764_; lean_object* v_snd_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1772_; 
v_a_1763_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_a_1763_);
lean_dec_ref_known(v___x_1762_, 1);
v_fst_1764_ = lean_ctor_get(v_a_1763_, 0);
v_snd_1765_ = lean_ctor_get(v_a_1763_, 1);
v_isSharedCheck_1772_ = !lean_is_exclusive(v_a_1763_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1767_ = v_a_1763_;
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_snd_1765_);
lean_inc(v_fst_1764_);
lean_dec(v_a_1763_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1770_; 
lean_inc_ref(v_str_1761_);
if (v_isShared_1768_ == 0)
{
lean_ctor_set(v___x_1767_, 1, v_str_1761_);
v___x_1770_ = v___x_1767_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_fst_1764_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_str_1761_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
v_fst_1707_ = v___x_1770_;
v_snd_1708_ = v_snd_1765_;
goto v___jp_1706_;
}
}
}
else
{
lean_dec_ref_known(v_n_1687_, 2);
return v___x_1762_;
}
}
case 2:
{
lean_object* v_pre_1773_; lean_object* v_i_1774_; lean_object* v___x_1775_; 
v_pre_1773_ = lean_ctor_get(v_n_1687_, 0);
v_i_1774_ = lean_ctor_get(v_n_1687_, 1);
lean_inc(v_pre_1773_);
v___x_1775_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1773_, v_a_1688_, v_a_1689_);
if (lean_ptr_tag(v___x_1775_) == 0)
{
lean_object* v_a_1776_; lean_object* v_fst_1777_; lean_object* v_snd_1778_; lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1785_; 
v_a_1776_ = lean_ctor_get(v___x_1775_, 0);
lean_inc(v_a_1776_);
lean_dec_ref_known(v___x_1775_, 1);
v_fst_1777_ = lean_ctor_get(v_a_1776_, 0);
v_snd_1778_ = lean_ctor_get(v_a_1776_, 1);
v_isSharedCheck_1785_ = !lean_is_exclusive(v_a_1776_);
if (v_isSharedCheck_1785_ == 0)
{
v___x_1780_ = v_a_1776_;
v_isShared_1781_ = v_isSharedCheck_1785_;
goto v_resetjp_1779_;
}
else
{
lean_inc(v_snd_1778_);
lean_inc(v_fst_1777_);
lean_dec(v_a_1776_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1785_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___x_1783_; 
lean_inc(v_i_1774_);
if (v_isShared_1781_ == 0)
{
lean_ctor_set_tag(v___x_1780_, 1);
lean_ctor_set(v___x_1780_, 1, v_i_1774_);
v___x_1783_ = v___x_1780_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v_fst_1777_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v_i_1774_);
v___x_1783_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
v_fst_1707_ = v___x_1783_;
v_snd_1708_ = v_snd_1778_;
goto v___jp_1706_;
}
}
}
else
{
lean_dec_ref_known(v_n_1687_, 2);
return v___x_1775_;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1691_:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
lean_inc(v___y_1692_);
v___x_1702_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_visitedNames_1693_, v_n_1687_, v___y_1692_);
v___x_1703_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1703_, 0, v___x_1702_);
lean_ctor_set(v___x_1703_, 1, v_visitedLevels_1694_);
lean_ctor_set(v___x_1703_, 2, v_visitedExprs_1695_);
lean_ctor_set(v___x_1703_, 3, v_visitedConstants_1696_);
lean_ctor_set(v___x_1703_, 4, v_noMDataExprs_1697_);
lean_ctor_set(v___x_1703_, 5, v_recursorMap_1701_);
lean_ctor_set_uint8(v___x_1703_, sizeof(void*)*6, v_exportMData_1698_);
lean_ctor_set_uint8(v___x_1703_, sizeof(void*)*6 + 1, v_exportUnsafe_1699_);
lean_ctor_set_uint8(v___x_1703_, sizeof(void*)*6 + 2, v_ignoreMissing_1700_);
v___x_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1704_, 0, v___y_1692_);
lean_ctor_set(v___x_1704_, 1, v___x_1703_);
v___x_1705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1704_);
return v___x_1705_;
}
v___jp_1706_:
{
lean_object* v_visitedNames_1709_; lean_object* v_visitedLevels_1710_; lean_object* v_visitedExprs_1711_; lean_object* v_visitedConstants_1712_; lean_object* v_noMDataExprs_1713_; uint8_t v_exportMData_1714_; uint8_t v_exportUnsafe_1715_; uint8_t v_ignoreMissing_1716_; lean_object* v_recursorMap_1717_; lean_object* v_size_1718_; lean_object* v_out_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; uint8_t v___x_1726_; 
v_visitedNames_1709_ = lean_ctor_get(v_snd_1708_, 0);
lean_inc_ref(v_visitedNames_1709_);
v_visitedLevels_1710_ = lean_ctor_get(v_snd_1708_, 1);
lean_inc_ref(v_visitedLevels_1710_);
v_visitedExprs_1711_ = lean_ctor_get(v_snd_1708_, 2);
lean_inc_ref(v_visitedExprs_1711_);
v_visitedConstants_1712_ = lean_ctor_get(v_snd_1708_, 3);
lean_inc_ref(v_visitedConstants_1712_);
v_noMDataExprs_1713_ = lean_ctor_get(v_snd_1708_, 4);
lean_inc_ref(v_noMDataExprs_1713_);
v_exportMData_1714_ = lean_ctor_get_uint8(v_snd_1708_, sizeof(void*)*6);
v_exportUnsafe_1715_ = lean_ctor_get_uint8(v_snd_1708_, sizeof(void*)*6 + 1);
v_ignoreMissing_1716_ = lean_ctor_get_uint8(v_snd_1708_, sizeof(void*)*6 + 2);
v_recursorMap_1717_ = lean_ctor_get(v_snd_1708_, 5);
lean_inc(v_recursorMap_1717_);
lean_dec_ref(v_snd_1708_);
v_size_1718_ = lean_ctor_get(v_visitedNames_1709_, 0);
lean_inc(v_size_1718_);
v_out_1719_ = lean_ctor_get(v_a_1688_, 1);
v___x_1720_ = lean_st_ref_take(v_out_1719_);
v___x_1721_ = l_LeanExport_Scan_writeNameLine(v_size_1718_, v_fst_1707_, v___x_1720_);
lean_dec_ref(v_fst_1707_);
v___x_1722_ = lean_st_ref_put(v_out_1719_, v___x_1721_);
v___x_1723_ = lean_st_ref_get(v_out_1719_);
v___x_1724_ = lean_unsigned_to_nat(1048576u);
v___x_1725_ = lean_byte_array_size(v___x_1723_);
lean_dec(v___x_1723_);
v___x_1726_ = lean_nat_dec_le(v___x_1724_, v___x_1725_);
if (v___x_1726_ == 0)
{
v___y_1692_ = v_size_1718_;
v_visitedNames_1693_ = v_visitedNames_1709_;
v_visitedLevels_1694_ = v_visitedLevels_1710_;
v_visitedExprs_1695_ = v_visitedExprs_1711_;
v_visitedConstants_1696_ = v_visitedConstants_1712_;
v_noMDataExprs_1697_ = v_noMDataExprs_1713_;
v_exportMData_1698_ = v_exportMData_1714_;
v_exportUnsafe_1699_ = v_exportUnsafe_1715_;
v_ignoreMissing_1700_ = v_ignoreMissing_1716_;
v_recursorMap_1701_ = v_recursorMap_1717_;
goto v___jp_1691_;
}
else
{
lean_object* v___x_1727_; 
v___x_1727_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1719_);
if (lean_ptr_tag(v___x_1727_) == 0)
{
lean_dec_ref_known(v___x_1727_, 1);
v___y_1692_ = v_size_1718_;
v_visitedNames_1693_ = v_visitedNames_1709_;
v_visitedLevels_1694_ = v_visitedLevels_1710_;
v_visitedExprs_1695_ = v_visitedExprs_1711_;
v_visitedConstants_1696_ = v_visitedConstants_1712_;
v_noMDataExprs_1697_ = v_noMDataExprs_1713_;
v_exportMData_1698_ = v_exportMData_1714_;
v_exportUnsafe_1699_ = v_exportUnsafe_1715_;
v_ignoreMissing_1700_ = v_ignoreMissing_1716_;
v_recursorMap_1701_ = v_recursorMap_1717_;
goto v___jp_1691_;
}
else
{
lean_object* v_a_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1735_; 
lean_dec(v_size_1718_);
lean_dec(v_recursorMap_1717_);
lean_dec_ref(v_noMDataExprs_1713_);
lean_dec_ref(v_visitedConstants_1712_);
lean_dec_ref(v_visitedExprs_1711_);
lean_dec_ref(v_visitedLevels_1710_);
lean_dec_ref(v_visitedNames_1709_);
lean_dec(v_n_1687_);
v_a_1728_ = lean_ctor_get(v___x_1727_, 0);
v_isSharedCheck_1735_ = !lean_is_exclusive(v___x_1727_);
if (v_isSharedCheck_1735_ == 0)
{
v___x_1730_ = v___x_1727_;
v_isShared_1731_ = v_isSharedCheck_1735_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_a_1728_);
lean_dec(v___x_1727_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1735_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v___x_1733_; 
if (v_isShared_1731_ == 0)
{
v___x_1733_ = v___x_1730_;
goto v_reusejp_1732_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v_a_1728_);
v___x_1733_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1732_;
}
v_reusejp_1732_:
{
return v___x_1733_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___boxed(lean_object* v_n_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_n_1786_, v_a_1787_, v_a_1788_);
lean_dec_ref(v_a_1787_);
return v_res_1790_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(lean_object* v_00_u03b2_1791_, lean_object* v_m_1792_, lean_object* v_a_1793_){
_start:
{
lean_object* v___x_1794_; 
v___x_1794_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1792_, v_a_1793_);
return v___x_1794_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___boxed(lean_object* v_00_u03b2_1795_, lean_object* v_m_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(v_00_u03b2_1795_, v_m_1796_, v_a_1797_);
lean_dec(v_a_1797_);
lean_dec_ref(v_m_1796_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(lean_object* v_00_u03b2_1799_, lean_object* v_a_1800_, lean_object* v_x_1801_){
_start:
{
lean_object* v___x_1802_; 
v___x_1802_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1800_, v_x_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1803_, lean_object* v_a_1804_, lean_object* v_x_1805_){
_start:
{
lean_object* v_res_1806_; 
v_res_1806_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(v_00_u03b2_1803_, v_a_1804_, v_x_1805_);
lean_dec(v_x_1805_);
lean_dec(v_a_1804_);
return v_res_1806_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(lean_object* v_msg_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_){
_start:
{
lean_object* v___x_1811_; lean_object* v___f_1812_; lean_object* v___f_1813_; lean_object* v___f_1814_; lean_object* v___f_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___f_1824_; lean_object* v___x_1426__overap_1825_; lean_object* v___x_1826_; 
v___x_1811_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1812_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1812_, 0, v___x_1811_);
v___f_1813_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1813_, 0, v___x_1811_);
v___f_1814_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1814_, 0, v___x_1811_);
v___f_1815_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1815_, 0, v___x_1811_);
v___x_1816_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1816_, 0, lean_box(0));
lean_closure_set(v___x_1816_, 1, lean_box(0));
lean_closure_set(v___x_1816_, 2, v___x_1811_);
v___x_1817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1816_);
lean_ctor_set(v___x_1817_, 1, v___f_1812_);
v___x_1818_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1818_, 0, lean_box(0));
lean_closure_set(v___x_1818_, 1, lean_box(0));
lean_closure_set(v___x_1818_, 2, v___x_1811_);
v___x_1819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1817_);
lean_ctor_set(v___x_1819_, 1, v___x_1818_);
lean_ctor_set(v___x_1819_, 2, v___f_1813_);
lean_ctor_set(v___x_1819_, 3, v___f_1814_);
lean_ctor_set(v___x_1819_, 4, v___f_1815_);
v___x_1820_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1820_, 0, lean_box(0));
lean_closure_set(v___x_1820_, 1, lean_box(0));
lean_closure_set(v___x_1820_, 2, v___x_1811_);
v___x_1821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1821_, 0, v___x_1819_);
lean_ctor_set(v___x_1821_, 1, v___x_1820_);
v___x_1822_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedLevelRec));
v___x_1823_ = l_instInhabitedOfMonad___redArg(v___x_1821_, v___x_1822_);
v___f_1824_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1824_, 0, v___x_1823_);
v___x_1426__overap_1825_ = lean_panic_fn_borrowed(v___f_1824_, v_msg_1807_);
lean_dec_ref(v___f_1824_);
lean_inc_ref(v___y_1808_);
v___x_1826_ = lean_apply_3(v___x_1426__overap_1825_, v___y_1808_, v___y_1809_, lean_box(0));
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1___boxed(lean_object* v_msg_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v_msg_1827_, v___y_1828_, v___y_1829_);
lean_dec_ref(v___y_1828_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(lean_object* v_a_1832_, lean_object* v_x_1833_){
_start:
{
if (!lean_is_scalar(v_x_1833_))
{
lean_object* v_key_1835_; lean_object* v_value_1836_; lean_object* v_tail_1837_; uint8_t v___x_1838_; 
v_key_1835_ = lean_ctor_get(v_x_1833_, 0);
v_value_1836_ = lean_ctor_get(v_x_1833_, 1);
v_tail_1837_ = lean_ctor_get(v_x_1833_, 2);
v___x_1838_ = lean_level_eq(v_key_1835_, v_a_1832_);
if (v___x_1838_ == 0)
{
v_x_1833_ = v_tail_1837_;
goto _start;
}
else
{
lean_object* v___x_1840_; 
lean_inc(v_value_1836_);
v___x_1840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1840_, 0, v_value_1836_);
return v___x_1840_;
}
}
else
{
lean_object* v___x_1834_; 
v___x_1834_ = lean_box(0);
return v___x_1834_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg___boxed(lean_object* v_a_1841_, lean_object* v_x_1842_){
_start:
{
lean_object* v_res_1843_; 
v_res_1843_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1841_, v_x_1842_);
lean_dec(v_x_1842_);
lean_dec(v_a_1841_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(lean_object* v_m_1844_, lean_object* v_a_1845_){
_start:
{
lean_object* v_buckets_1846_; lean_object* v___x_1847_; uint64_t v___x_1848_; uint64_t v___x_1849_; uint64_t v___x_1850_; uint64_t v_fold_1851_; uint64_t v___x_1852_; uint64_t v___x_1853_; uint64_t v___x_1854_; size_t v___x_1855_; size_t v___x_1856_; size_t v___x_1857_; size_t v___x_1858_; size_t v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v_buckets_1846_ = lean_ctor_get(v_m_1844_, 1);
v___x_1847_ = lean_array_get_size(v_buckets_1846_);
v___x_1848_ = l_Lean_Level_hash(v_a_1845_);
v___x_1849_ = 32ULL;
v___x_1850_ = lean_uint64_shift_right(v___x_1848_, v___x_1849_);
v_fold_1851_ = lean_uint64_xor(v___x_1848_, v___x_1850_);
v___x_1852_ = 16ULL;
v___x_1853_ = lean_uint64_shift_right(v_fold_1851_, v___x_1852_);
v___x_1854_ = lean_uint64_xor(v_fold_1851_, v___x_1853_);
v___x_1855_ = lean_uint64_to_usize(v___x_1854_);
v___x_1856_ = lean_usize_of_nat(v___x_1847_);
v___x_1857_ = ((size_t)1ULL);
v___x_1858_ = lean_usize_sub(v___x_1856_, v___x_1857_);
v___x_1859_ = lean_usize_land(v___x_1855_, v___x_1858_);
v___x_1860_ = lean_array_uget_borrowed(v_buckets_1846_, v___x_1859_);
v___x_1861_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1845_, v___x_1860_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg___boxed(lean_object* v_m_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v_res_1864_; 
v_res_1864_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_1862_, v_a_1863_);
lean_dec(v_a_1863_);
lean_dec_ref(v_m_1862_);
return v_res_1864_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1(void){
_start:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1866_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1867_ = lean_unsigned_to_nat(23u);
v___x_1868_ = lean_unsigned_to_nat(162u);
v___x_1869_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0));
v___x_1870_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1871_ = l_mkPanicMessageWithDecl(v___x_1870_, v___x_1869_, v___x_1868_, v___x_1867_, v___x_1866_);
return v___x_1871_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel(lean_object* v_l_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_){
_start:
{
lean_object* v___y_1877_; lean_object* v_visitedNames_1878_; lean_object* v_visitedLevels_1879_; lean_object* v_visitedExprs_1880_; lean_object* v_visitedConstants_1881_; lean_object* v_noMDataExprs_1882_; uint8_t v_exportMData_1883_; uint8_t v_exportUnsafe_1884_; uint8_t v_ignoreMissing_1885_; lean_object* v_recursorMap_1886_; lean_object* v_fst_1892_; lean_object* v_snd_1893_; lean_object* v_visitedLevels_1921_; lean_object* v___x_1922_; 
v_visitedLevels_1921_ = lean_ctor_get(v_a_1874_, 1);
v___x_1922_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_visitedLevels_1921_, v_l_1872_);
if (lean_obj_tag(v___x_1922_) == 1)
{
lean_object* v_val_1923_; lean_object* v___x_1925_; uint8_t v_isShared_1926_; uint8_t v_isSharedCheck_1931_; 
lean_dec(v_l_1872_);
v_val_1923_ = lean_ctor_get(v___x_1922_, 0);
v_isSharedCheck_1931_ = !lean_is_exclusive(v___x_1922_);
if (v_isSharedCheck_1931_ == 0)
{
v___x_1925_ = v___x_1922_;
v_isShared_1926_ = v_isSharedCheck_1931_;
goto v_resetjp_1924_;
}
else
{
lean_inc(v_val_1923_);
lean_dec(v___x_1922_);
v___x_1925_ = lean_box(0);
v_isShared_1926_ = v_isSharedCheck_1931_;
goto v_resetjp_1924_;
}
v_resetjp_1924_:
{
lean_object* v___x_1927_; lean_object* v___x_1929_; 
v___x_1927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1927_, 0, v_val_1923_);
lean_ctor_set(v___x_1927_, 1, v_a_1874_);
if (v_isShared_1926_ == 0)
{
lean_ctor_set_tag(v___x_1925_, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1927_);
v___x_1929_ = v___x_1925_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v___x_1927_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
return v___x_1929_;
}
}
}
else
{
lean_dec(v___x_1922_);
switch(lean_obj_tag(v_l_1872_))
{
case 1:
{
lean_object* v_a_1932_; lean_object* v___x_1933_; 
v_a_1932_ = lean_ctor_get(v_l_1872_, 0);
lean_inc(v_a_1932_);
v___x_1933_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1932_, v_a_1873_, v_a_1874_);
if (lean_ptr_tag(v___x_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1943_; 
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1943_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1943_ == 0)
{
v___x_1936_ = v___x_1933_;
v_isShared_1937_ = v_isSharedCheck_1943_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v___x_1933_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1943_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v_fst_1938_; lean_object* v_snd_1939_; lean_object* v___x_1941_; 
v_fst_1938_ = lean_ctor_get(v_a_1934_, 0);
lean_inc(v_fst_1938_);
v_snd_1939_ = lean_ctor_get(v_a_1934_, 1);
lean_inc(v_snd_1939_);
lean_dec(v_a_1934_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 0, v_fst_1938_);
v___x_1941_ = v___x_1936_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_fst_1938_);
v___x_1941_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
v_fst_1892_ = v___x_1941_;
v_snd_1893_ = v_snd_1939_;
goto v___jp_1891_;
}
}
}
else
{
lean_dec_ref_known(v_l_1872_, 1);
return v___x_1933_;
}
}
case 2:
{
lean_object* v_a_1944_; lean_object* v_a_1945_; lean_object* v___x_1946_; 
v_a_1944_ = lean_ctor_get(v_l_1872_, 0);
v_a_1945_ = lean_ctor_get(v_l_1872_, 1);
lean_inc(v_a_1944_);
v___x_1946_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1944_, v_a_1873_, v_a_1874_);
if (lean_ptr_tag(v___x_1946_) == 0)
{
lean_object* v_a_1947_; lean_object* v_fst_1948_; lean_object* v_snd_1949_; lean_object* v___x_1950_; 
v_a_1947_ = lean_ctor_get(v___x_1946_, 0);
lean_inc(v_a_1947_);
lean_dec_ref_known(v___x_1946_, 1);
v_fst_1948_ = lean_ctor_get(v_a_1947_, 0);
lean_inc(v_fst_1948_);
v_snd_1949_ = lean_ctor_get(v_a_1947_, 1);
lean_inc(v_snd_1949_);
lean_dec(v_a_1947_);
lean_inc(v_a_1945_);
v___x_1950_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1945_, v_a_1873_, v_snd_1949_);
if (lean_ptr_tag(v___x_1950_) == 0)
{
lean_object* v_a_1951_; lean_object* v_fst_1952_; lean_object* v_snd_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1960_; 
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
lean_inc(v_a_1951_);
lean_dec_ref_known(v___x_1950_, 1);
v_fst_1952_ = lean_ctor_get(v_a_1951_, 0);
v_snd_1953_ = lean_ctor_get(v_a_1951_, 1);
v_isSharedCheck_1960_ = !lean_is_exclusive(v_a_1951_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1955_ = v_a_1951_;
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_snd_1953_);
lean_inc(v_fst_1952_);
lean_dec(v_a_1951_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1958_; 
if (v_isShared_1956_ == 0)
{
lean_ctor_set_tag(v___x_1955_, 1);
lean_ctor_set(v___x_1955_, 1, v_fst_1952_);
lean_ctor_set(v___x_1955_, 0, v_fst_1948_);
v___x_1958_ = v___x_1955_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_fst_1948_);
lean_ctor_set(v_reuseFailAlloc_1959_, 1, v_fst_1952_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
v_fst_1892_ = v___x_1958_;
v_snd_1893_ = v_snd_1953_;
goto v___jp_1891_;
}
}
}
else
{
lean_dec(v_fst_1948_);
lean_dec_ref_known(v_l_1872_, 2);
return v___x_1950_;
}
}
else
{
lean_dec_ref_known(v_l_1872_, 2);
return v___x_1946_;
}
}
case 3:
{
lean_object* v_a_1961_; lean_object* v_a_1962_; lean_object* v___x_1963_; 
v_a_1961_ = lean_ctor_get(v_l_1872_, 0);
v_a_1962_ = lean_ctor_get(v_l_1872_, 1);
lean_inc(v_a_1961_);
v___x_1963_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1961_, v_a_1873_, v_a_1874_);
if (lean_ptr_tag(v___x_1963_) == 0)
{
lean_object* v_a_1964_; lean_object* v_fst_1965_; lean_object* v_snd_1966_; lean_object* v___x_1967_; 
v_a_1964_ = lean_ctor_get(v___x_1963_, 0);
lean_inc(v_a_1964_);
lean_dec_ref_known(v___x_1963_, 1);
v_fst_1965_ = lean_ctor_get(v_a_1964_, 0);
lean_inc(v_fst_1965_);
v_snd_1966_ = lean_ctor_get(v_a_1964_, 1);
lean_inc(v_snd_1966_);
lean_dec(v_a_1964_);
lean_inc(v_a_1962_);
v___x_1967_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1962_, v_a_1873_, v_snd_1966_);
if (lean_ptr_tag(v___x_1967_) == 0)
{
lean_object* v_a_1968_; lean_object* v_fst_1969_; lean_object* v_snd_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1977_; 
v_a_1968_ = lean_ctor_get(v___x_1967_, 0);
lean_inc(v_a_1968_);
lean_dec_ref_known(v___x_1967_, 1);
v_fst_1969_ = lean_ctor_get(v_a_1968_, 0);
v_snd_1970_ = lean_ctor_get(v_a_1968_, 1);
v_isSharedCheck_1977_ = !lean_is_exclusive(v_a_1968_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1972_ = v_a_1968_;
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_snd_1970_);
lean_inc(v_fst_1969_);
lean_dec(v_a_1968_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1975_; 
if (v_isShared_1973_ == 0)
{
lean_ctor_set_tag(v___x_1972_, 2);
lean_ctor_set(v___x_1972_, 1, v_fst_1969_);
lean_ctor_set(v___x_1972_, 0, v_fst_1965_);
v___x_1975_ = v___x_1972_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v_fst_1965_);
lean_ctor_set(v_reuseFailAlloc_1976_, 1, v_fst_1969_);
v___x_1975_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
v_fst_1892_ = v___x_1975_;
v_snd_1893_ = v_snd_1970_;
goto v___jp_1891_;
}
}
}
else
{
lean_dec(v_fst_1965_);
lean_dec_ref_known(v_l_1872_, 2);
return v___x_1967_;
}
}
else
{
lean_dec_ref_known(v_l_1872_, 2);
return v___x_1963_;
}
}
case 4:
{
lean_object* v_a_1978_; lean_object* v___x_1979_; 
v_a_1978_ = lean_ctor_get(v_l_1872_, 0);
lean_inc(v_a_1978_);
v___x_1979_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_a_1978_, v_a_1873_, v_a_1874_);
if (lean_ptr_tag(v___x_1979_) == 0)
{
lean_object* v_a_1980_; lean_object* v___x_1982_; uint8_t v_isShared_1983_; uint8_t v_isSharedCheck_1989_; 
v_a_1980_ = lean_ctor_get(v___x_1979_, 0);
v_isSharedCheck_1989_ = !lean_is_exclusive(v___x_1979_);
if (v_isSharedCheck_1989_ == 0)
{
v___x_1982_ = v___x_1979_;
v_isShared_1983_ = v_isSharedCheck_1989_;
goto v_resetjp_1981_;
}
else
{
lean_inc(v_a_1980_);
lean_dec(v___x_1979_);
v___x_1982_ = lean_box(0);
v_isShared_1983_ = v_isSharedCheck_1989_;
goto v_resetjp_1981_;
}
v_resetjp_1981_:
{
lean_object* v_fst_1984_; lean_object* v_snd_1985_; lean_object* v___x_1987_; 
v_fst_1984_ = lean_ctor_get(v_a_1980_, 0);
lean_inc(v_fst_1984_);
v_snd_1985_ = lean_ctor_get(v_a_1980_, 1);
lean_inc(v_snd_1985_);
lean_dec(v_a_1980_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set_tag(v___x_1982_, 3);
lean_ctor_set(v___x_1982_, 0, v_fst_1984_);
v___x_1987_ = v___x_1982_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v_fst_1984_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
v_fst_1892_ = v___x_1987_;
v_snd_1893_ = v_snd_1985_;
goto v___jp_1891_;
}
}
}
else
{
lean_dec_ref_known(v_l_1872_, 1);
return v___x_1979_;
}
}
default: 
{
lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1990_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1, &l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1);
v___x_1991_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v___x_1990_, v_a_1873_, v_a_1874_);
if (lean_ptr_tag(v___x_1991_) == 0)
{
lean_object* v_a_1992_; lean_object* v_fst_1993_; lean_object* v_snd_1994_; 
v_a_1992_ = lean_ctor_get(v___x_1991_, 0);
lean_inc(v_a_1992_);
lean_dec_ref_known(v___x_1991_, 1);
v_fst_1993_ = lean_ctor_get(v_a_1992_, 0);
lean_inc(v_fst_1993_);
v_snd_1994_ = lean_ctor_get(v_a_1992_, 1);
lean_inc(v_snd_1994_);
lean_dec(v_a_1992_);
v_fst_1892_ = v_fst_1993_;
v_snd_1893_ = v_snd_1994_;
goto v___jp_1891_;
}
else
{
lean_object* v_a_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2002_; 
lean_dec(v_l_1872_);
v_a_1995_ = lean_ctor_get(v___x_1991_, 0);
v_isSharedCheck_2002_ = !lean_is_exclusive(v___x_1991_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1997_ = v___x_1991_;
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_a_1995_);
lean_dec(v___x_1991_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_2000_; 
if (v_isShared_1998_ == 0)
{
v___x_2000_ = v___x_1997_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v_a_1995_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
}
}
}
}
v___jp_1876_:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
lean_inc(v___y_1877_);
v___x_1887_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_visitedLevels_1879_, v_l_1872_, v___y_1877_);
v___x_1888_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1888_, 0, v_visitedNames_1878_);
lean_ctor_set(v___x_1888_, 1, v___x_1887_);
lean_ctor_set(v___x_1888_, 2, v_visitedExprs_1880_);
lean_ctor_set(v___x_1888_, 3, v_visitedConstants_1881_);
lean_ctor_set(v___x_1888_, 4, v_noMDataExprs_1882_);
lean_ctor_set(v___x_1888_, 5, v_recursorMap_1886_);
lean_ctor_set_uint8(v___x_1888_, sizeof(void*)*6, v_exportMData_1883_);
lean_ctor_set_uint8(v___x_1888_, sizeof(void*)*6 + 1, v_exportUnsafe_1884_);
lean_ctor_set_uint8(v___x_1888_, sizeof(void*)*6 + 2, v_ignoreMissing_1885_);
v___x_1889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___y_1877_);
lean_ctor_set(v___x_1889_, 1, v___x_1888_);
v___x_1890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1889_);
return v___x_1890_;
}
v___jp_1891_:
{
lean_object* v_visitedLevels_1894_; lean_object* v_visitedNames_1895_; lean_object* v_visitedExprs_1896_; lean_object* v_visitedConstants_1897_; lean_object* v_noMDataExprs_1898_; uint8_t v_exportMData_1899_; uint8_t v_exportUnsafe_1900_; uint8_t v_ignoreMissing_1901_; lean_object* v_recursorMap_1902_; lean_object* v_size_1903_; lean_object* v_out_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; uint8_t v___x_1911_; 
v_visitedLevels_1894_ = lean_ctor_get(v_snd_1893_, 1);
lean_inc_ref(v_visitedLevels_1894_);
v_visitedNames_1895_ = lean_ctor_get(v_snd_1893_, 0);
lean_inc_ref(v_visitedNames_1895_);
v_visitedExprs_1896_ = lean_ctor_get(v_snd_1893_, 2);
lean_inc_ref(v_visitedExprs_1896_);
v_visitedConstants_1897_ = lean_ctor_get(v_snd_1893_, 3);
lean_inc_ref(v_visitedConstants_1897_);
v_noMDataExprs_1898_ = lean_ctor_get(v_snd_1893_, 4);
lean_inc_ref(v_noMDataExprs_1898_);
v_exportMData_1899_ = lean_ctor_get_uint8(v_snd_1893_, sizeof(void*)*6);
v_exportUnsafe_1900_ = lean_ctor_get_uint8(v_snd_1893_, sizeof(void*)*6 + 1);
v_ignoreMissing_1901_ = lean_ctor_get_uint8(v_snd_1893_, sizeof(void*)*6 + 2);
v_recursorMap_1902_ = lean_ctor_get(v_snd_1893_, 5);
lean_inc(v_recursorMap_1902_);
lean_dec_ref(v_snd_1893_);
v_size_1903_ = lean_ctor_get(v_visitedLevels_1894_, 0);
lean_inc(v_size_1903_);
v_out_1904_ = lean_ctor_get(v_a_1873_, 1);
v___x_1905_ = lean_st_ref_take(v_out_1904_);
v___x_1906_ = l_LeanExport_Scan_writeLevelLine(v_size_1903_, v_fst_1892_, v___x_1905_);
v___x_1907_ = lean_st_ref_put(v_out_1904_, v___x_1906_);
v___x_1908_ = lean_st_ref_get(v_out_1904_);
v___x_1909_ = lean_unsigned_to_nat(1048576u);
v___x_1910_ = lean_byte_array_size(v___x_1908_);
lean_dec(v___x_1908_);
v___x_1911_ = lean_nat_dec_le(v___x_1909_, v___x_1910_);
if (v___x_1911_ == 0)
{
v___y_1877_ = v_size_1903_;
v_visitedNames_1878_ = v_visitedNames_1895_;
v_visitedLevels_1879_ = v_visitedLevels_1894_;
v_visitedExprs_1880_ = v_visitedExprs_1896_;
v_visitedConstants_1881_ = v_visitedConstants_1897_;
v_noMDataExprs_1882_ = v_noMDataExprs_1898_;
v_exportMData_1883_ = v_exportMData_1899_;
v_exportUnsafe_1884_ = v_exportUnsafe_1900_;
v_ignoreMissing_1885_ = v_ignoreMissing_1901_;
v_recursorMap_1886_ = v_recursorMap_1902_;
goto v___jp_1876_;
}
else
{
lean_object* v___x_1912_; 
v___x_1912_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1904_);
if (lean_ptr_tag(v___x_1912_) == 0)
{
lean_dec_ref_known(v___x_1912_, 1);
v___y_1877_ = v_size_1903_;
v_visitedNames_1878_ = v_visitedNames_1895_;
v_visitedLevels_1879_ = v_visitedLevels_1894_;
v_visitedExprs_1880_ = v_visitedExprs_1896_;
v_visitedConstants_1881_ = v_visitedConstants_1897_;
v_noMDataExprs_1882_ = v_noMDataExprs_1898_;
v_exportMData_1883_ = v_exportMData_1899_;
v_exportUnsafe_1884_ = v_exportUnsafe_1900_;
v_ignoreMissing_1885_ = v_ignoreMissing_1901_;
v_recursorMap_1886_ = v_recursorMap_1902_;
goto v___jp_1876_;
}
else
{
lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1920_; 
lean_dec(v_size_1903_);
lean_dec(v_recursorMap_1902_);
lean_dec_ref(v_noMDataExprs_1898_);
lean_dec_ref(v_visitedConstants_1897_);
lean_dec_ref(v_visitedExprs_1896_);
lean_dec_ref(v_visitedNames_1895_);
lean_dec_ref(v_visitedLevels_1894_);
lean_dec(v_l_1872_);
v_a_1913_ = lean_ctor_get(v___x_1912_, 0);
v_isSharedCheck_1920_ = !lean_is_exclusive(v___x_1912_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1915_ = v___x_1912_;
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_dec(v___x_1912_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1918_; 
if (v_isShared_1916_ == 0)
{
v___x_1918_ = v___x_1915_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_a_1913_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___boxed(lean_object* v_l_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_){
_start:
{
lean_object* v_res_2007_; 
v_res_2007_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_l_2003_, v_a_2004_, v_a_2005_);
lean_dec_ref(v_a_2004_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(lean_object* v_00_u03b2_2008_, lean_object* v_m_2009_, lean_object* v_a_2010_){
_start:
{
lean_object* v___x_2011_; 
v___x_2011_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_2009_, v_a_2010_);
return v___x_2011_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___boxed(lean_object* v_00_u03b2_2012_, lean_object* v_m_2013_, lean_object* v_a_2014_){
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(v_00_u03b2_2012_, v_m_2013_, v_a_2014_);
lean_dec(v_a_2014_);
lean_dec_ref(v_m_2013_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(lean_object* v_00_u03b2_2016_, lean_object* v_a_2017_, lean_object* v_x_2018_){
_start:
{
lean_object* v___x_2019_; 
v___x_2019_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_2017_, v_x_2018_);
return v___x_2019_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2020_, lean_object* v_a_2021_, lean_object* v_x_2022_){
_start:
{
lean_object* v_res_2023_; 
v_res_2023_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(v_00_u03b2_2020_, v_a_2021_, v_x_2022_);
lean_dec(v_x_2022_);
lean_dec(v_a_2021_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(lean_object* v_a_2024_, lean_object* v_a_2025_){
_start:
{
if (!lean_is_scalar(v_a_2024_))
{
lean_object* v_head_2027_; lean_object* v_tail_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2037_; 
v_head_2027_ = lean_ctor_get(v_a_2024_, 0);
v_tail_2028_ = lean_ctor_get(v_a_2024_, 1);
v_isSharedCheck_2037_ = !lean_is_exclusive(v_a_2024_);
if (v_isSharedCheck_2037_ == 0)
{
v___x_2030_ = v_a_2024_;
v_isShared_2031_ = v_isSharedCheck_2037_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_tail_2028_);
lean_inc(v_head_2027_);
lean_dec(v_a_2024_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2037_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2032_; lean_object* v___x_2034_; 
v___x_2032_ = l_Lean_Level_param___override(v_head_2027_);
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 1, v_a_2025_);
lean_ctor_set(v___x_2030_, 0, v___x_2032_);
v___x_2034_ = v___x_2030_;
goto v_reusejp_2033_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v___x_2032_);
lean_ctor_set(v_reuseFailAlloc_2036_, 1, v_a_2025_);
v___x_2034_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2033_;
}
v_reusejp_2033_:
{
v_a_2024_ = v_tail_2028_;
v_a_2025_ = v___x_2034_;
goto _start;
}
}
}
else
{
lean_object* v___x_2026_; 
v___x_2026_ = l_List_reverse___redArg(v_a_2025_);
return v___x_2026_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(lean_object* v_x_2038_, lean_object* v_x_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_){
_start:
{
if (!lean_is_scalar(v_x_2038_))
{
lean_object* v_head_2046_; lean_object* v_tail_2047_; lean_object* v___x_2049_; uint8_t v_isShared_2050_; uint8_t v_isSharedCheck_2067_; 
v_head_2046_ = lean_ctor_get(v_x_2038_, 0);
v_tail_2047_ = lean_ctor_get(v_x_2038_, 1);
v_isSharedCheck_2067_ = !lean_is_exclusive(v_x_2038_);
if (v_isSharedCheck_2067_ == 0)
{
v___x_2049_ = v_x_2038_;
v_isShared_2050_ = v_isSharedCheck_2067_;
goto v_resetjp_2048_;
}
else
{
lean_inc(v_tail_2047_);
lean_inc(v_head_2046_);
lean_dec(v_x_2038_);
v___x_2049_ = lean_box(0);
v_isShared_2050_ = v_isSharedCheck_2067_;
goto v_resetjp_2048_;
}
v_resetjp_2048_:
{
lean_object* v___x_2051_; 
v___x_2051_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_head_2046_, v___y_2040_, v___y_2041_);
if (lean_ptr_tag(v___x_2051_) == 0)
{
lean_object* v_a_2052_; lean_object* v_fst_2053_; lean_object* v_snd_2054_; lean_object* v___x_2056_; 
v_a_2052_ = lean_ctor_get(v___x_2051_, 0);
lean_inc(v_a_2052_);
lean_dec_ref_known(v___x_2051_, 1);
v_fst_2053_ = lean_ctor_get(v_a_2052_, 0);
lean_inc(v_fst_2053_);
v_snd_2054_ = lean_ctor_get(v_a_2052_, 1);
lean_inc(v_snd_2054_);
lean_dec(v_a_2052_);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 1, v_x_2039_);
lean_ctor_set(v___x_2049_, 0, v_fst_2053_);
v___x_2056_ = v___x_2049_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v_fst_2053_);
lean_ctor_set(v_reuseFailAlloc_2058_, 1, v_x_2039_);
v___x_2056_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
v_x_2038_ = v_tail_2047_;
v_x_2039_ = v___x_2056_;
v___y_2041_ = v_snd_2054_;
goto _start;
}
}
else
{
lean_object* v_a_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2066_; 
lean_del_object(v___x_2049_);
lean_dec(v_tail_2047_);
lean_dec(v_x_2039_);
v_a_2059_ = lean_ctor_get(v___x_2051_, 0);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_2051_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2061_ = v___x_2051_;
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_a_2059_);
lean_dec(v___x_2051_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2064_; 
if (v_isShared_2062_ == 0)
{
v___x_2064_ = v___x_2061_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_a_2059_);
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
}
else
{
lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2043_ = l_List_reverse___redArg(v_x_2039_);
v___x_2044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2043_);
lean_ctor_set(v___x_2044_, 1, v___y_2041_);
v___x_2045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2045_, 0, v___x_2044_);
return v___x_2045_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2___boxed(lean_object* v_x_2068_, lean_object* v_x_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_x_2068_, v_x_2069_, v___y_2070_, v___y_2071_);
lean_dec_ref(v___y_2070_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(lean_object* v_x_2074_, lean_object* v_x_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
if (!lean_is_scalar(v_x_2074_))
{
lean_object* v_head_2082_; lean_object* v_tail_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2103_; 
v_head_2082_ = lean_ctor_get(v_x_2074_, 0);
v_tail_2083_ = lean_ctor_get(v_x_2074_, 1);
v_isSharedCheck_2103_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2103_ == 0)
{
v___x_2085_ = v_x_2074_;
v_isShared_2086_ = v_isSharedCheck_2103_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_tail_2083_);
lean_inc(v_head_2082_);
lean_dec(v_x_2074_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2103_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2087_; 
v___x_2087_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_head_2082_, v___y_2076_, v___y_2077_);
if (lean_ptr_tag(v___x_2087_) == 0)
{
lean_object* v_a_2088_; lean_object* v_fst_2089_; lean_object* v_snd_2090_; lean_object* v___x_2092_; 
v_a_2088_ = lean_ctor_get(v___x_2087_, 0);
lean_inc(v_a_2088_);
lean_dec_ref_known(v___x_2087_, 1);
v_fst_2089_ = lean_ctor_get(v_a_2088_, 0);
lean_inc(v_fst_2089_);
v_snd_2090_ = lean_ctor_get(v_a_2088_, 1);
lean_inc(v_snd_2090_);
lean_dec(v_a_2088_);
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 1, v_x_2075_);
lean_ctor_set(v___x_2085_, 0, v_fst_2089_);
v___x_2092_ = v___x_2085_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v_fst_2089_);
lean_ctor_set(v_reuseFailAlloc_2094_, 1, v_x_2075_);
v___x_2092_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
v_x_2074_ = v_tail_2083_;
v_x_2075_ = v___x_2092_;
v___y_2077_ = v_snd_2090_;
goto _start;
}
}
else
{
lean_object* v_a_2095_; lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2102_; 
lean_del_object(v___x_2085_);
lean_dec(v_tail_2083_);
lean_dec(v_x_2075_);
v_a_2095_ = lean_ctor_get(v___x_2087_, 0);
v_isSharedCheck_2102_ = !lean_is_exclusive(v___x_2087_);
if (v_isSharedCheck_2102_ == 0)
{
v___x_2097_ = v___x_2087_;
v_isShared_2098_ = v_isSharedCheck_2102_;
goto v_resetjp_2096_;
}
else
{
lean_inc(v_a_2095_);
lean_dec(v___x_2087_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2102_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v___x_2100_; 
if (v_isShared_2098_ == 0)
{
v___x_2100_ = v___x_2097_;
goto v_reusejp_2099_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v_a_2095_);
v___x_2100_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2099_;
}
v_reusejp_2099_:
{
return v___x_2100_;
}
}
}
}
}
else
{
lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2079_ = l_List_reverse___redArg(v_x_2075_);
v___x_2080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2080_, 0, v___x_2079_);
lean_ctor_set(v___x_2080_, 1, v___y_2077_);
v___x_2081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2080_);
return v___x_2081_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0___boxed(lean_object* v_x_2104_, lean_object* v_x_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_){
_start:
{
lean_object* v_res_2109_; 
v_res_2109_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_x_2104_, v_x_2105_, v___y_2106_, v___y_2107_);
lean_dec_ref(v___y_2106_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams(lean_object* v_uparams_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_){
_start:
{
lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2114_ = lean_box(0);
lean_inc(v_uparams_2110_);
v___x_2115_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_2110_, v___x_2114_, v_a_2111_, v_a_2112_);
if (lean_ptr_tag(v___x_2115_) == 0)
{
lean_object* v_a_2116_; lean_object* v_fst_2117_; lean_object* v_snd_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; 
v_a_2116_ = lean_ctor_get(v___x_2115_, 0);
lean_inc(v_a_2116_);
lean_dec_ref_known(v___x_2115_, 1);
v_fst_2117_ = lean_ctor_get(v_a_2116_, 0);
lean_inc(v_fst_2117_);
v_snd_2118_ = lean_ctor_get(v_a_2116_, 1);
lean_inc(v_snd_2118_);
lean_dec(v_a_2116_);
v___x_2119_ = l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(v_uparams_2110_, v___x_2114_);
v___x_2120_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v___x_2119_, v___x_2114_, v_a_2111_, v_snd_2118_);
if (lean_ptr_tag(v___x_2120_) == 0)
{
lean_object* v_a_2121_; lean_object* v___x_2123_; uint8_t v_isShared_2124_; uint8_t v_isSharedCheck_2137_; 
v_a_2121_ = lean_ctor_get(v___x_2120_, 0);
v_isSharedCheck_2137_ = !lean_is_exclusive(v___x_2120_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2123_ = v___x_2120_;
v_isShared_2124_ = v_isSharedCheck_2137_;
goto v_resetjp_2122_;
}
else
{
lean_inc(v_a_2121_);
lean_dec(v___x_2120_);
v___x_2123_ = lean_box(0);
v_isShared_2124_ = v_isSharedCheck_2137_;
goto v_resetjp_2122_;
}
v_resetjp_2122_:
{
lean_object* v_snd_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2135_; 
v_snd_2125_ = lean_ctor_get(v_a_2121_, 1);
v_isSharedCheck_2135_ = !lean_is_exclusive(v_a_2121_);
if (v_isSharedCheck_2135_ == 0)
{
lean_object* v_unused_2136_; 
v_unused_2136_ = lean_ctor_get(v_a_2121_, 0);
lean_dec(v_unused_2136_);
v___x_2127_ = v_a_2121_;
v_isShared_2128_ = v_isSharedCheck_2135_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_snd_2125_);
lean_dec(v_a_2121_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2135_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2130_; 
if (v_isShared_2128_ == 0)
{
lean_ctor_set(v___x_2127_, 0, v_fst_2117_);
v___x_2130_ = v___x_2127_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v_fst_2117_);
lean_ctor_set(v_reuseFailAlloc_2134_, 1, v_snd_2125_);
v___x_2130_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
lean_object* v___x_2132_; 
if (v_isShared_2124_ == 0)
{
lean_ctor_set(v___x_2123_, 0, v___x_2130_);
v___x_2132_ = v___x_2123_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v___x_2130_);
v___x_2132_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
return v___x_2132_;
}
}
}
}
}
else
{
lean_dec(v_fst_2117_);
return v___x_2120_;
}
}
else
{
lean_dec(v_uparams_2110_);
return v___x_2115_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams___boxed(lean_object* v_uparams_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_uparams_2138_, v_a_2139_, v_a_2140_);
lean_dec_ref(v_a_2139_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames(lean_object* v_uparams_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_){
_start:
{
lean_object* v___x_2147_; lean_object* v___x_2148_; 
v___x_2147_ = lean_box(0);
v___x_2148_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_2143_, v___x_2147_, v_a_2144_, v_a_2145_);
return v___x_2148_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames___boxed(lean_object* v_uparams_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_uparams_2149_, v_a_2150_, v_a_2151_);
lean_dec_ref(v_a_2150_);
return v_res_2153_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(lean_object* v_msg_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
lean_object* v___x_2158_; lean_object* v___f_2159_; lean_object* v___f_2160_; lean_object* v___f_2161_; lean_object* v___f_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___f_2171_; lean_object* v___x_7299__overap_2172_; lean_object* v___x_2173_; 
v___x_2158_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2159_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2159_, 0, v___x_2158_);
v___f_2160_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2160_, 0, v___x_2158_);
v___f_2161_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2161_, 0, v___x_2158_);
v___f_2162_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2162_, 0, v___x_2158_);
v___x_2163_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2163_, 0, lean_box(0));
lean_closure_set(v___x_2163_, 1, lean_box(0));
lean_closure_set(v___x_2163_, 2, v___x_2158_);
v___x_2164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2164_, 0, v___x_2163_);
lean_ctor_set(v___x_2164_, 1, v___f_2159_);
v___x_2165_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2165_, 0, lean_box(0));
lean_closure_set(v___x_2165_, 1, lean_box(0));
lean_closure_set(v___x_2165_, 2, v___x_2158_);
v___x_2166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2166_, 0, v___x_2164_);
lean_ctor_set(v___x_2166_, 1, v___x_2165_);
lean_ctor_set(v___x_2166_, 2, v___f_2160_);
lean_ctor_set(v___x_2166_, 3, v___f_2161_);
lean_ctor_set(v___x_2166_, 4, v___f_2162_);
v___x_2167_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2167_, 0, lean_box(0));
lean_closure_set(v___x_2167_, 1, lean_box(0));
lean_closure_set(v___x_2167_, 2, v___x_2158_);
v___x_2168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2168_, 0, v___x_2166_);
lean_ctor_set(v___x_2168_, 1, v___x_2167_);
v___x_2169_ = l_Lean_instInhabitedExpr;
v___x_2170_ = l_instInhabitedOfMonad___redArg(v___x_2168_, v___x_2169_);
v___f_2171_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2171_, 0, v___x_2170_);
v___x_7299__overap_2172_ = lean_panic_fn_borrowed(v___f_2171_, v_msg_2154_);
lean_dec_ref(v___f_2171_);
lean_inc_ref(v___y_2155_);
v___x_2173_ = lean_apply_3(v___x_7299__overap_2172_, v___y_2155_, v___y_2156_, lean_box(0));
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2___boxed(lean_object* v_msg_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
lean_object* v_res_2178_; 
v_res_2178_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v_msg_2174_, v___y_2175_, v___y_2176_);
lean_dec_ref(v___y_2175_);
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(lean_object* v_a_2179_, lean_object* v_b_2180_, lean_object* v_x_2181_){
_start:
{
if (!lean_is_scalar(v_x_2181_))
{
lean_object* v_key_2182_; lean_object* v_value_2183_; lean_object* v_tail_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2196_; 
v_key_2182_ = lean_ctor_get(v_x_2181_, 0);
v_value_2183_ = lean_ctor_get(v_x_2181_, 1);
v_tail_2184_ = lean_ctor_get(v_x_2181_, 2);
v_isSharedCheck_2196_ = !lean_is_exclusive(v_x_2181_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2186_ = v_x_2181_;
v_isShared_2187_ = v_isSharedCheck_2196_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_tail_2184_);
lean_inc(v_value_2183_);
lean_inc(v_key_2182_);
lean_dec(v_x_2181_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2196_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
uint8_t v___x_2188_; 
v___x_2188_ = lean_expr_equal(v_key_2182_, v_a_2179_);
if (v___x_2188_ == 0)
{
lean_object* v___x_2189_; lean_object* v___x_2191_; 
v___x_2189_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2179_, v_b_2180_, v_tail_2184_);
if (v_isShared_2187_ == 0)
{
lean_ctor_set(v___x_2186_, 2, v___x_2189_);
v___x_2191_ = v___x_2186_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2192_; 
v_reuseFailAlloc_2192_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2192_, 0, v_key_2182_);
lean_ctor_set(v_reuseFailAlloc_2192_, 1, v_value_2183_);
lean_ctor_set(v_reuseFailAlloc_2192_, 2, v___x_2189_);
v___x_2191_ = v_reuseFailAlloc_2192_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
return v___x_2191_;
}
}
else
{
lean_object* v___x_2194_; 
lean_dec(v_value_2183_);
lean_dec(v_key_2182_);
if (v_isShared_2187_ == 0)
{
lean_ctor_set(v___x_2186_, 1, v_b_2180_);
lean_ctor_set(v___x_2186_, 0, v_a_2179_);
v___x_2194_ = v___x_2186_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_a_2179_);
lean_ctor_set(v_reuseFailAlloc_2195_, 1, v_b_2180_);
lean_ctor_set(v_reuseFailAlloc_2195_, 2, v_tail_2184_);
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
lean_dec(v_b_2180_);
lean_dec_ref(v_a_2179_);
return v_x_2181_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_2197_, lean_object* v_x_2198_){
_start:
{
if (!lean_is_scalar(v_x_2198_))
{
lean_object* v_key_2199_; lean_object* v_value_2200_; lean_object* v_tail_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2224_; 
v_key_2199_ = lean_ctor_get(v_x_2198_, 0);
v_value_2200_ = lean_ctor_get(v_x_2198_, 1);
v_tail_2201_ = lean_ctor_get(v_x_2198_, 2);
v_isSharedCheck_2224_ = !lean_is_exclusive(v_x_2198_);
if (v_isSharedCheck_2224_ == 0)
{
v___x_2203_ = v_x_2198_;
v_isShared_2204_ = v_isSharedCheck_2224_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_tail_2201_);
lean_inc(v_value_2200_);
lean_inc(v_key_2199_);
lean_dec(v_x_2198_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2224_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; uint64_t v___x_2206_; uint64_t v___x_2207_; uint64_t v___x_2208_; uint64_t v_fold_2209_; uint64_t v___x_2210_; uint64_t v___x_2211_; uint64_t v___x_2212_; size_t v___x_2213_; size_t v___x_2214_; size_t v___x_2215_; size_t v___x_2216_; size_t v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2220_; 
v___x_2205_ = lean_array_get_size(v_x_2197_);
v___x_2206_ = l_Lean_Expr_hash(v_key_2199_);
v___x_2207_ = 32ULL;
v___x_2208_ = lean_uint64_shift_right(v___x_2206_, v___x_2207_);
v_fold_2209_ = lean_uint64_xor(v___x_2206_, v___x_2208_);
v___x_2210_ = 16ULL;
v___x_2211_ = lean_uint64_shift_right(v_fold_2209_, v___x_2210_);
v___x_2212_ = lean_uint64_xor(v_fold_2209_, v___x_2211_);
v___x_2213_ = lean_uint64_to_usize(v___x_2212_);
v___x_2214_ = lean_usize_of_nat(v___x_2205_);
v___x_2215_ = ((size_t)1ULL);
v___x_2216_ = lean_usize_sub(v___x_2214_, v___x_2215_);
v___x_2217_ = lean_usize_land(v___x_2213_, v___x_2216_);
v___x_2218_ = lean_array_uget_borrowed(v_x_2197_, v___x_2217_);
lean_inc(v___x_2218_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 2, v___x_2218_);
v___x_2220_ = v___x_2203_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v_key_2199_);
lean_ctor_set(v_reuseFailAlloc_2223_, 1, v_value_2200_);
lean_ctor_set(v_reuseFailAlloc_2223_, 2, v___x_2218_);
v___x_2220_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
lean_object* v___x_2221_; 
v___x_2221_ = lean_array_uset(v_x_2197_, v___x_2217_, v___x_2220_);
v_x_2197_ = v___x_2221_;
v_x_2198_ = v_tail_2201_;
goto _start;
}
}
}
else
{
return v_x_2197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(lean_object* v_i_2225_, lean_object* v_source_2226_, lean_object* v_target_2227_){
_start:
{
lean_object* v___x_2228_; uint8_t v___x_2229_; 
v___x_2228_ = lean_array_get_size(v_source_2226_);
v___x_2229_ = lean_nat_dec_lt(v_i_2225_, v___x_2228_);
if (v___x_2229_ == 0)
{
lean_dec_ref(v_source_2226_);
lean_dec(v_i_2225_);
return v_target_2227_;
}
else
{
lean_object* v_xs_2230_; lean_object* v_es_2231_; lean_object* v___x_2232_; lean_object* v_source_2233_; lean_object* v_target_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v_xs_2230_ = lean_ensure_exclusive_array(v_source_2226_);
v_es_2231_ = lean_array_fget_borrowed(v_xs_2230_, v_i_2225_);
v___x_2232_ = lean_box(0);
v_source_2233_ = lean_array_fset_exclusive_no_dec(v_xs_2230_, v_i_2225_, v___x_2232_);
v_target_2234_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_target_2227_, v_es_2231_);
v___x_2235_ = lean_unsigned_to_nat(1u);
v___x_2236_ = lean_nat_add(v_i_2225_, v___x_2235_);
lean_dec(v_i_2225_);
v_i_2225_ = v___x_2236_;
v_source_2226_ = v_source_2233_;
v_target_2227_ = v_target_2234_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(lean_object* v_data_2238_){
_start:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v_nbuckets_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2239_ = lean_array_get_size(v_data_2238_);
v___x_2240_ = lean_unsigned_to_nat(2u);
v_nbuckets_2241_ = lean_nat_mul(v___x_2239_, v___x_2240_);
v___x_2242_ = lean_unsigned_to_nat(0u);
v___x_2243_ = lean_box(0);
v___x_2244_ = lean_mk_array(v_nbuckets_2241_, v___x_2243_);
v___x_2245_ = lean_array_propagate_mark(v_data_2238_, v___x_2244_);
v___x_2246_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v___x_2242_, v_data_2238_, v___x_2245_);
return v___x_2246_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(lean_object* v_a_2247_, lean_object* v_x_2248_){
_start:
{
if (!lean_is_scalar(v_x_2248_))
{
lean_object* v_key_2250_; lean_object* v_tail_2251_; uint8_t v___x_2252_; 
v_key_2250_ = lean_ctor_get(v_x_2248_, 0);
v_tail_2251_ = lean_ctor_get(v_x_2248_, 2);
v___x_2252_ = lean_expr_equal(v_key_2250_, v_a_2247_);
if (v___x_2252_ == 0)
{
v_x_2248_ = v_tail_2251_;
goto _start;
}
else
{
return v___x_2252_;
}
}
else
{
uint8_t v___x_2249_; 
v___x_2249_ = 0;
return v___x_2249_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg___boxed(lean_object* v_a_2254_, lean_object* v_x_2255_){
_start:
{
uint8_t v_res_2256_; lean_object* v_r_2257_; 
v_res_2256_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2254_, v_x_2255_);
lean_dec(v_x_2255_);
lean_dec_ref(v_a_2254_);
v_r_2257_ = lean_box(v_res_2256_);
return v_r_2257_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(lean_object* v_m_2258_, lean_object* v_a_2259_, lean_object* v_b_2260_){
_start:
{
lean_object* v_size_2261_; lean_object* v_buckets_2262_; lean_object* v___x_2264_; uint8_t v_isShared_2265_; uint8_t v_isSharedCheck_2305_; 
v_size_2261_ = lean_ctor_get(v_m_2258_, 0);
v_buckets_2262_ = lean_ctor_get(v_m_2258_, 1);
v_isSharedCheck_2305_ = !lean_is_exclusive(v_m_2258_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2264_ = v_m_2258_;
v_isShared_2265_ = v_isSharedCheck_2305_;
goto v_resetjp_2263_;
}
else
{
lean_inc(v_buckets_2262_);
lean_inc(v_size_2261_);
lean_dec(v_m_2258_);
v___x_2264_ = lean_box(0);
v_isShared_2265_ = v_isSharedCheck_2305_;
goto v_resetjp_2263_;
}
v_resetjp_2263_:
{
lean_object* v___x_2266_; uint64_t v___x_2267_; uint64_t v___x_2268_; uint64_t v___x_2269_; uint64_t v_fold_2270_; uint64_t v___x_2271_; uint64_t v___x_2272_; uint64_t v___x_2273_; size_t v___x_2274_; size_t v___x_2275_; size_t v___x_2276_; size_t v___x_2277_; size_t v___x_2278_; lean_object* v_bkt_2279_; uint8_t v___x_2280_; 
v___x_2266_ = lean_array_get_size(v_buckets_2262_);
v___x_2267_ = l_Lean_Expr_hash(v_a_2259_);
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
v_bkt_2279_ = lean_array_uget_borrowed(v_buckets_2262_, v___x_2278_);
v___x_2280_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2259_, v_bkt_2279_);
if (v___x_2280_ == 0)
{
lean_object* v___x_2281_; lean_object* v_size_x27_2282_; lean_object* v___x_2283_; lean_object* v_buckets_x27_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2281_ = lean_unsigned_to_nat(1u);
v_size_x27_2282_ = lean_nat_add(v_size_2261_, v___x_2281_);
lean_dec(v_size_2261_);
lean_inc(v_bkt_2279_);
v___x_2283_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2283_, 0, v_a_2259_);
lean_ctor_set(v___x_2283_, 1, v_b_2260_);
lean_ctor_set(v___x_2283_, 2, v_bkt_2279_);
v_buckets_x27_2284_ = lean_array_uset(v_buckets_2262_, v___x_2278_, v___x_2283_);
v___x_2285_ = lean_unsigned_to_nat(4u);
v___x_2286_ = lean_nat_mul(v_size_x27_2282_, v___x_2285_);
v___x_2287_ = lean_unsigned_to_nat(3u);
v___x_2288_ = lean_nat_div(v___x_2286_, v___x_2287_);
lean_dec(v___x_2286_);
v___x_2289_ = lean_array_get_size(v_buckets_x27_2284_);
v___x_2290_ = lean_nat_dec_le(v___x_2288_, v___x_2289_);
lean_dec(v___x_2288_);
if (v___x_2290_ == 0)
{
lean_object* v_val_2291_; lean_object* v___x_2293_; 
v_val_2291_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_buckets_x27_2284_);
if (v_isShared_2265_ == 0)
{
lean_ctor_set(v___x_2264_, 1, v_val_2291_);
lean_ctor_set(v___x_2264_, 0, v_size_x27_2282_);
v___x_2293_ = v___x_2264_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2294_; 
v_reuseFailAlloc_2294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2294_, 0, v_size_x27_2282_);
lean_ctor_set(v_reuseFailAlloc_2294_, 1, v_val_2291_);
v___x_2293_ = v_reuseFailAlloc_2294_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
return v___x_2293_;
}
}
else
{
lean_object* v___x_2296_; 
if (v_isShared_2265_ == 0)
{
lean_ctor_set(v___x_2264_, 1, v_buckets_x27_2284_);
lean_ctor_set(v___x_2264_, 0, v_size_x27_2282_);
v___x_2296_ = v___x_2264_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_size_x27_2282_);
lean_ctor_set(v_reuseFailAlloc_2297_, 1, v_buckets_x27_2284_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
else
{
lean_object* v___x_2298_; lean_object* v_buckets_x27_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2303_; 
lean_inc(v_bkt_2279_);
v___x_2298_ = lean_box(0);
v_buckets_x27_2299_ = lean_array_uset(v_buckets_2262_, v___x_2278_, v___x_2298_);
v___x_2300_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2259_, v_b_2260_, v_bkt_2279_);
v___x_2301_ = lean_array_uset(v_buckets_x27_2299_, v___x_2278_, v___x_2300_);
if (v_isShared_2265_ == 0)
{
lean_ctor_set(v___x_2264_, 1, v___x_2301_);
v___x_2303_ = v___x_2264_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_size_2261_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v___x_2301_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
return v___x_2303_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(lean_object* v_a_2306_, lean_object* v_x_2307_){
_start:
{
if (!lean_is_scalar(v_x_2307_))
{
lean_object* v_key_2309_; lean_object* v_value_2310_; lean_object* v_tail_2311_; uint8_t v___x_2312_; 
v_key_2309_ = lean_ctor_get(v_x_2307_, 0);
v_value_2310_ = lean_ctor_get(v_x_2307_, 1);
v_tail_2311_ = lean_ctor_get(v_x_2307_, 2);
v___x_2312_ = lean_expr_equal(v_key_2309_, v_a_2306_);
if (v___x_2312_ == 0)
{
v_x_2307_ = v_tail_2311_;
goto _start;
}
else
{
lean_object* v___x_2314_; 
lean_inc(v_value_2310_);
v___x_2314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2314_, 0, v_value_2310_);
return v___x_2314_;
}
}
else
{
lean_object* v___x_2308_; 
v___x_2308_ = lean_box(0);
return v___x_2308_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg___boxed(lean_object* v_a_2315_, lean_object* v_x_2316_){
_start:
{
lean_object* v_res_2317_; 
v_res_2317_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2315_, v_x_2316_);
lean_dec(v_x_2316_);
lean_dec_ref(v_a_2315_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(lean_object* v_m_2318_, lean_object* v_a_2319_){
_start:
{
lean_object* v_buckets_2320_; lean_object* v___x_2321_; uint64_t v___x_2322_; uint64_t v___x_2323_; uint64_t v___x_2324_; uint64_t v_fold_2325_; uint64_t v___x_2326_; uint64_t v___x_2327_; uint64_t v___x_2328_; size_t v___x_2329_; size_t v___x_2330_; size_t v___x_2331_; size_t v___x_2332_; size_t v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; 
v_buckets_2320_ = lean_ctor_get(v_m_2318_, 1);
v___x_2321_ = lean_array_get_size(v_buckets_2320_);
v___x_2322_ = l_Lean_Expr_hash(v_a_2319_);
v___x_2323_ = 32ULL;
v___x_2324_ = lean_uint64_shift_right(v___x_2322_, v___x_2323_);
v_fold_2325_ = lean_uint64_xor(v___x_2322_, v___x_2324_);
v___x_2326_ = 16ULL;
v___x_2327_ = lean_uint64_shift_right(v_fold_2325_, v___x_2326_);
v___x_2328_ = lean_uint64_xor(v_fold_2325_, v___x_2327_);
v___x_2329_ = lean_uint64_to_usize(v___x_2328_);
v___x_2330_ = lean_usize_of_nat(v___x_2321_);
v___x_2331_ = ((size_t)1ULL);
v___x_2332_ = lean_usize_sub(v___x_2330_, v___x_2331_);
v___x_2333_ = lean_usize_land(v___x_2329_, v___x_2332_);
v___x_2334_ = lean_array_uget_borrowed(v_buckets_2320_, v___x_2333_);
v___x_2335_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2319_, v___x_2334_);
return v___x_2335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg___boxed(lean_object* v_m_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v_res_2338_; 
v_res_2338_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2336_, v_a_2337_);
lean_dec_ref(v_a_2337_);
lean_dec_ref(v_m_2336_);
return v_res_2338_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1(void){
_start:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2340_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_2341_ = lean_unsigned_to_nat(26u);
v___x_2342_ = lean_unsigned_to_nat(181u);
v___x_2343_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__0));
v___x_2344_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2345_ = l_mkPanicMessageWithDecl(v___x_2344_, v___x_2343_, v___x_2342_, v___x_2341_, v___x_2340_);
return v___x_2345_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData(lean_object* v_e_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_){
_start:
{
lean_object* v_e_x27_2351_; lean_object* v_visitedNames_2352_; lean_object* v_visitedLevels_2353_; lean_object* v_visitedExprs_2354_; lean_object* v_visitedConstants_2355_; lean_object* v_noMDataExprs_2356_; uint8_t v_exportMData_2357_; uint8_t v_exportUnsafe_2358_; uint8_t v_ignoreMissing_2359_; lean_object* v_recursorMap_2360_; lean_object* v_e_x27_2366_; lean_object* v___y_2367_; lean_object* v_visitedNames_2377_; lean_object* v_visitedLevels_2378_; lean_object* v_visitedExprs_2379_; lean_object* v_visitedConstants_2380_; lean_object* v_noMDataExprs_2381_; uint8_t v_exportMData_2382_; uint8_t v_exportUnsafe_2383_; uint8_t v_ignoreMissing_2384_; lean_object* v_recursorMap_2385_; lean_object* v___x_2386_; 
v_visitedNames_2377_ = lean_ctor_get(v_a_2348_, 0);
v_visitedLevels_2378_ = lean_ctor_get(v_a_2348_, 1);
v_visitedExprs_2379_ = lean_ctor_get(v_a_2348_, 2);
v_visitedConstants_2380_ = lean_ctor_get(v_a_2348_, 3);
v_noMDataExprs_2381_ = lean_ctor_get(v_a_2348_, 4);
v_exportMData_2382_ = lean_ctor_get_uint8(v_a_2348_, sizeof(void*)*6);
v_exportUnsafe_2383_ = lean_ctor_get_uint8(v_a_2348_, sizeof(void*)*6 + 1);
v_ignoreMissing_2384_ = lean_ctor_get_uint8(v_a_2348_, sizeof(void*)*6 + 2);
v_recursorMap_2385_ = lean_ctor_get(v_a_2348_, 5);
v___x_2386_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_noMDataExprs_2381_, v_e_2346_);
if (lean_obj_tag(v___x_2386_) == 1)
{
lean_object* v_val_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2395_; 
lean_dec_ref(v_e_2346_);
v_val_2387_ = lean_ctor_get(v___x_2386_, 0);
v_isSharedCheck_2395_ = !lean_is_exclusive(v___x_2386_);
if (v_isSharedCheck_2395_ == 0)
{
v___x_2389_ = v___x_2386_;
v_isShared_2390_ = v_isSharedCheck_2395_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_val_2387_);
lean_dec(v___x_2386_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2395_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___x_2391_; lean_object* v___x_2393_; 
v___x_2391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2391_, 0, v_val_2387_);
lean_ctor_set(v___x_2391_, 1, v_a_2348_);
if (v_isShared_2390_ == 0)
{
lean_ctor_set_tag(v___x_2389_, 0);
lean_ctor_set(v___x_2389_, 0, v___x_2391_);
v___x_2393_ = v___x_2389_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v___x_2391_);
v___x_2393_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
return v___x_2393_;
}
}
}
else
{
lean_dec(v___x_2386_);
switch(lean_ptr_tag(v_e_2346_))
{
case 1:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___x_2396_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
v___x_2397_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2396_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2397_) == 0)
{
lean_object* v_a_2398_; lean_object* v_fst_2399_; lean_object* v_snd_2400_; 
v_a_2398_ = lean_ctor_get(v___x_2397_, 0);
lean_inc(v_a_2398_);
lean_dec_ref_known(v___x_2397_, 1);
v_fst_2399_ = lean_ctor_get(v_a_2398_, 0);
lean_inc(v_fst_2399_);
v_snd_2400_ = lean_ctor_get(v_a_2398_, 1);
lean_inc(v_snd_2400_);
lean_dec(v_a_2398_);
v_e_x27_2366_ = v_fst_2399_;
v___y_2367_ = v_snd_2400_;
goto v___jp_2365_;
}
else
{
lean_dec_ref_known(v_e_2346_, 1);
return v___x_2397_;
}
}
case 2:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; 
v___x_2401_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
v___x_2402_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2401_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2402_) == 0)
{
lean_object* v_a_2403_; lean_object* v_fst_2404_; lean_object* v_snd_2405_; 
v_a_2403_ = lean_ctor_get(v___x_2402_, 0);
lean_inc(v_a_2403_);
lean_dec_ref_known(v___x_2402_, 1);
v_fst_2404_ = lean_ctor_get(v_a_2403_, 0);
lean_inc(v_fst_2404_);
v_snd_2405_ = lean_ctor_get(v_a_2403_, 1);
lean_inc(v_snd_2405_);
lean_dec(v_a_2403_);
v_e_x27_2366_ = v_fst_2404_;
v___y_2367_ = v_snd_2405_;
goto v___jp_2365_;
}
else
{
lean_dec_ref_known(v_e_2346_, 1);
return v___x_2402_;
}
}
case 5:
{
lean_object* v_fn_2406_; lean_object* v_arg_2407_; lean_object* v___x_2408_; 
v_fn_2406_ = lean_ctor_get(v_e_2346_, 0);
v_arg_2407_ = lean_ctor_get(v_e_2346_, 1);
lean_inc_ref(v_fn_2406_);
v___x_2408_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_fn_2406_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2408_) == 0)
{
lean_object* v_a_2409_; lean_object* v_fst_2410_; lean_object* v_snd_2411_; lean_object* v___x_2412_; 
v_a_2409_ = lean_ctor_get(v___x_2408_, 0);
lean_inc(v_a_2409_);
lean_dec_ref_known(v___x_2408_, 1);
v_fst_2410_ = lean_ctor_get(v_a_2409_, 0);
lean_inc(v_fst_2410_);
v_snd_2411_ = lean_ctor_get(v_a_2409_, 1);
lean_inc(v_snd_2411_);
lean_dec(v_a_2409_);
lean_inc_ref(v_arg_2407_);
v___x_2412_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_arg_2407_, v_a_2347_, v_snd_2411_);
if (lean_ptr_tag(v___x_2412_) == 0)
{
lean_object* v_a_2413_; lean_object* v_fst_2414_; lean_object* v_snd_2415_; size_t v___x_2416_; size_t v___x_2417_; uint8_t v___x_2418_; 
v_a_2413_ = lean_ctor_get(v___x_2412_, 0);
lean_inc(v_a_2413_);
lean_dec_ref_known(v___x_2412_, 1);
v_fst_2414_ = lean_ctor_get(v_a_2413_, 0);
lean_inc(v_fst_2414_);
v_snd_2415_ = lean_ctor_get(v_a_2413_, 1);
lean_inc(v_snd_2415_);
lean_dec(v_a_2413_);
v___x_2416_ = lean_ptr_addr(v_fn_2406_);
v___x_2417_ = lean_ptr_addr(v_fst_2410_);
v___x_2418_ = lean_usize_dec_eq(v___x_2416_, v___x_2417_);
if (v___x_2418_ == 0)
{
lean_object* v___x_2419_; 
v___x_2419_ = l_Lean_Expr_app___override(v_fst_2410_, v_fst_2414_);
v_e_x27_2366_ = v___x_2419_;
v___y_2367_ = v_snd_2415_;
goto v___jp_2365_;
}
else
{
size_t v___x_2420_; size_t v___x_2421_; uint8_t v___x_2422_; 
v___x_2420_ = lean_ptr_addr(v_arg_2407_);
v___x_2421_ = lean_ptr_addr(v_fst_2414_);
v___x_2422_ = lean_usize_dec_eq(v___x_2420_, v___x_2421_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; 
v___x_2423_ = l_Lean_Expr_app___override(v_fst_2410_, v_fst_2414_);
v_e_x27_2366_ = v___x_2423_;
v___y_2367_ = v_snd_2415_;
goto v___jp_2365_;
}
else
{
lean_dec(v_fst_2414_);
lean_dec(v_fst_2410_);
lean_inc_ref(v_e_2346_);
v_e_x27_2366_ = v_e_2346_;
v___y_2367_ = v_snd_2415_;
goto v___jp_2365_;
}
}
}
else
{
lean_dec(v_fst_2410_);
lean_dec_ref_known(v_e_2346_, 2);
return v___x_2412_;
}
}
else
{
lean_dec_ref_known(v_e_2346_, 2);
return v___x_2408_;
}
}
case 6:
{
lean_object* v_binderName_2424_; lean_object* v_binderType_2425_; lean_object* v_body_2426_; uint8_t v_binderInfo_2427_; lean_object* v___x_2428_; 
v_binderName_2424_ = lean_ctor_get(v_e_2346_, 0);
v_binderType_2425_ = lean_ctor_get(v_e_2346_, 1);
v_body_2426_ = lean_ctor_get(v_e_2346_, 2);
v_binderInfo_2427_ = lean_ctor_get_uint8(v_e_2346_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2425_);
v___x_2428_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2425_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2428_) == 0)
{
lean_object* v_a_2429_; lean_object* v_fst_2430_; lean_object* v_snd_2431_; lean_object* v___x_2432_; 
v_a_2429_ = lean_ctor_get(v___x_2428_, 0);
lean_inc(v_a_2429_);
lean_dec_ref_known(v___x_2428_, 1);
v_fst_2430_ = lean_ctor_get(v_a_2429_, 0);
lean_inc(v_fst_2430_);
v_snd_2431_ = lean_ctor_get(v_a_2429_, 1);
lean_inc(v_snd_2431_);
lean_dec(v_a_2429_);
lean_inc_ref(v_body_2426_);
v___x_2432_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2426_, v_a_2347_, v_snd_2431_);
if (lean_ptr_tag(v___x_2432_) == 0)
{
lean_object* v_a_2433_; lean_object* v_fst_2434_; lean_object* v_snd_2435_; size_t v___x_2436_; size_t v___x_2437_; uint8_t v___x_2438_; 
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_a_2433_);
lean_dec_ref_known(v___x_2432_, 1);
v_fst_2434_ = lean_ctor_get(v_a_2433_, 0);
lean_inc(v_fst_2434_);
v_snd_2435_ = lean_ctor_get(v_a_2433_, 1);
lean_inc(v_snd_2435_);
lean_dec(v_a_2433_);
v___x_2436_ = lean_ptr_addr(v_binderType_2425_);
v___x_2437_ = lean_ptr_addr(v_fst_2430_);
v___x_2438_ = lean_usize_dec_eq(v___x_2436_, v___x_2437_);
if (v___x_2438_ == 0)
{
lean_object* v___x_2439_; 
lean_inc(v_binderName_2424_);
v___x_2439_ = l_Lean_Expr_lam___override(v_binderName_2424_, v_fst_2430_, v_fst_2434_, v_binderInfo_2427_);
v_e_x27_2366_ = v___x_2439_;
v___y_2367_ = v_snd_2435_;
goto v___jp_2365_;
}
else
{
size_t v___x_2440_; size_t v___x_2441_; uint8_t v___x_2442_; 
v___x_2440_ = lean_ptr_addr(v_body_2426_);
v___x_2441_ = lean_ptr_addr(v_fst_2434_);
v___x_2442_ = lean_usize_dec_eq(v___x_2440_, v___x_2441_);
if (v___x_2442_ == 0)
{
lean_object* v___x_2443_; 
lean_inc(v_binderName_2424_);
v___x_2443_ = l_Lean_Expr_lam___override(v_binderName_2424_, v_fst_2430_, v_fst_2434_, v_binderInfo_2427_);
v_e_x27_2366_ = v___x_2443_;
v___y_2367_ = v_snd_2435_;
goto v___jp_2365_;
}
else
{
uint8_t v___x_2444_; 
v___x_2444_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2427_, v_binderInfo_2427_);
if (v___x_2444_ == 0)
{
lean_object* v___x_2445_; 
lean_inc(v_binderName_2424_);
v___x_2445_ = l_Lean_Expr_lam___override(v_binderName_2424_, v_fst_2430_, v_fst_2434_, v_binderInfo_2427_);
v_e_x27_2366_ = v___x_2445_;
v___y_2367_ = v_snd_2435_;
goto v___jp_2365_;
}
else
{
lean_dec(v_fst_2434_);
lean_dec(v_fst_2430_);
lean_inc_ref(v_e_2346_);
v_e_x27_2366_ = v_e_2346_;
v___y_2367_ = v_snd_2435_;
goto v___jp_2365_;
}
}
}
}
else
{
lean_dec(v_fst_2430_);
lean_dec_ref_known(v_e_2346_, 3);
return v___x_2432_;
}
}
else
{
lean_dec_ref_known(v_e_2346_, 3);
return v___x_2428_;
}
}
case 7:
{
lean_object* v_binderName_2446_; lean_object* v_binderType_2447_; lean_object* v_body_2448_; uint8_t v_binderInfo_2449_; lean_object* v___x_2450_; 
v_binderName_2446_ = lean_ctor_get(v_e_2346_, 0);
v_binderType_2447_ = lean_ctor_get(v_e_2346_, 1);
v_body_2448_ = lean_ctor_get(v_e_2346_, 2);
v_binderInfo_2449_ = lean_ctor_get_uint8(v_e_2346_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2447_);
v___x_2450_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2447_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2450_) == 0)
{
lean_object* v_a_2451_; lean_object* v_fst_2452_; lean_object* v_snd_2453_; lean_object* v___x_2454_; 
v_a_2451_ = lean_ctor_get(v___x_2450_, 0);
lean_inc(v_a_2451_);
lean_dec_ref_known(v___x_2450_, 1);
v_fst_2452_ = lean_ctor_get(v_a_2451_, 0);
lean_inc(v_fst_2452_);
v_snd_2453_ = lean_ctor_get(v_a_2451_, 1);
lean_inc(v_snd_2453_);
lean_dec(v_a_2451_);
lean_inc_ref(v_body_2448_);
v___x_2454_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2448_, v_a_2347_, v_snd_2453_);
if (lean_ptr_tag(v___x_2454_) == 0)
{
lean_object* v_a_2455_; lean_object* v_fst_2456_; lean_object* v_snd_2457_; size_t v___x_2458_; size_t v___x_2459_; uint8_t v___x_2460_; 
v_a_2455_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_a_2455_);
lean_dec_ref_known(v___x_2454_, 1);
v_fst_2456_ = lean_ctor_get(v_a_2455_, 0);
lean_inc(v_fst_2456_);
v_snd_2457_ = lean_ctor_get(v_a_2455_, 1);
lean_inc(v_snd_2457_);
lean_dec(v_a_2455_);
v___x_2458_ = lean_ptr_addr(v_binderType_2447_);
v___x_2459_ = lean_ptr_addr(v_fst_2452_);
v___x_2460_ = lean_usize_dec_eq(v___x_2458_, v___x_2459_);
if (v___x_2460_ == 0)
{
lean_object* v___x_2461_; 
lean_inc(v_binderName_2446_);
v___x_2461_ = l_Lean_Expr_forallE___override(v_binderName_2446_, v_fst_2452_, v_fst_2456_, v_binderInfo_2449_);
v_e_x27_2366_ = v___x_2461_;
v___y_2367_ = v_snd_2457_;
goto v___jp_2365_;
}
else
{
size_t v___x_2462_; size_t v___x_2463_; uint8_t v___x_2464_; 
v___x_2462_ = lean_ptr_addr(v_body_2448_);
v___x_2463_ = lean_ptr_addr(v_fst_2456_);
v___x_2464_ = lean_usize_dec_eq(v___x_2462_, v___x_2463_);
if (v___x_2464_ == 0)
{
lean_object* v___x_2465_; 
lean_inc(v_binderName_2446_);
v___x_2465_ = l_Lean_Expr_forallE___override(v_binderName_2446_, v_fst_2452_, v_fst_2456_, v_binderInfo_2449_);
v_e_x27_2366_ = v___x_2465_;
v___y_2367_ = v_snd_2457_;
goto v___jp_2365_;
}
else
{
uint8_t v___x_2466_; 
v___x_2466_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2449_, v_binderInfo_2449_);
if (v___x_2466_ == 0)
{
lean_object* v___x_2467_; 
lean_inc(v_binderName_2446_);
v___x_2467_ = l_Lean_Expr_forallE___override(v_binderName_2446_, v_fst_2452_, v_fst_2456_, v_binderInfo_2449_);
v_e_x27_2366_ = v___x_2467_;
v___y_2367_ = v_snd_2457_;
goto v___jp_2365_;
}
else
{
lean_dec(v_fst_2456_);
lean_dec(v_fst_2452_);
lean_inc_ref(v_e_2346_);
v_e_x27_2366_ = v_e_2346_;
v___y_2367_ = v_snd_2457_;
goto v___jp_2365_;
}
}
}
}
else
{
lean_dec(v_fst_2452_);
lean_dec_ref_known(v_e_2346_, 3);
return v___x_2454_;
}
}
else
{
lean_dec_ref_known(v_e_2346_, 3);
return v___x_2450_;
}
}
case 8:
{
lean_object* v_declName_2468_; lean_object* v_type_2469_; lean_object* v_value_2470_; lean_object* v_body_2471_; uint8_t v_nondep_2472_; lean_object* v___x_2473_; 
v_declName_2468_ = lean_ctor_get(v_e_2346_, 0);
v_type_2469_ = lean_ctor_get(v_e_2346_, 1);
v_value_2470_ = lean_ctor_get(v_e_2346_, 2);
v_body_2471_ = lean_ctor_get(v_e_2346_, 3);
v_nondep_2472_ = lean_ctor_get_uint8(v_e_2346_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2469_);
v___x_2473_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_type_2469_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2473_) == 0)
{
lean_object* v_a_2474_; lean_object* v_fst_2475_; lean_object* v_snd_2476_; lean_object* v___x_2477_; 
v_a_2474_ = lean_ctor_get(v___x_2473_, 0);
lean_inc(v_a_2474_);
lean_dec_ref_known(v___x_2473_, 1);
v_fst_2475_ = lean_ctor_get(v_a_2474_, 0);
lean_inc(v_fst_2475_);
v_snd_2476_ = lean_ctor_get(v_a_2474_, 1);
lean_inc(v_snd_2476_);
lean_dec(v_a_2474_);
lean_inc_ref(v_value_2470_);
v___x_2477_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_value_2470_, v_a_2347_, v_snd_2476_);
if (lean_ptr_tag(v___x_2477_) == 0)
{
lean_object* v_a_2478_; lean_object* v_fst_2479_; lean_object* v_snd_2480_; lean_object* v___x_2481_; 
v_a_2478_ = lean_ctor_get(v___x_2477_, 0);
lean_inc(v_a_2478_);
lean_dec_ref_known(v___x_2477_, 1);
v_fst_2479_ = lean_ctor_get(v_a_2478_, 0);
lean_inc(v_fst_2479_);
v_snd_2480_ = lean_ctor_get(v_a_2478_, 1);
lean_inc(v_snd_2480_);
lean_dec(v_a_2478_);
lean_inc_ref(v_body_2471_);
v___x_2481_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2471_, v_a_2347_, v_snd_2480_);
if (lean_ptr_tag(v___x_2481_) == 0)
{
lean_object* v_a_2482_; lean_object* v_fst_2483_; lean_object* v_snd_2484_; size_t v___x_2485_; size_t v___x_2486_; uint8_t v___x_2487_; 
v_a_2482_ = lean_ctor_get(v___x_2481_, 0);
lean_inc(v_a_2482_);
lean_dec_ref_known(v___x_2481_, 1);
v_fst_2483_ = lean_ctor_get(v_a_2482_, 0);
lean_inc(v_fst_2483_);
v_snd_2484_ = lean_ctor_get(v_a_2482_, 1);
lean_inc(v_snd_2484_);
lean_dec(v_a_2482_);
v___x_2485_ = lean_ptr_addr(v_type_2469_);
v___x_2486_ = lean_ptr_addr(v_fst_2475_);
v___x_2487_ = lean_usize_dec_eq(v___x_2485_, v___x_2486_);
if (v___x_2487_ == 0)
{
lean_object* v___x_2488_; 
lean_inc(v_declName_2468_);
v___x_2488_ = l_Lean_Expr_letE___override(v_declName_2468_, v_fst_2475_, v_fst_2479_, v_fst_2483_, v_nondep_2472_);
v_e_x27_2366_ = v___x_2488_;
v___y_2367_ = v_snd_2484_;
goto v___jp_2365_;
}
else
{
size_t v___x_2489_; size_t v___x_2490_; uint8_t v___x_2491_; 
v___x_2489_ = lean_ptr_addr(v_value_2470_);
v___x_2490_ = lean_ptr_addr(v_fst_2479_);
v___x_2491_ = lean_usize_dec_eq(v___x_2489_, v___x_2490_);
if (v___x_2491_ == 0)
{
lean_object* v___x_2492_; 
lean_inc(v_declName_2468_);
v___x_2492_ = l_Lean_Expr_letE___override(v_declName_2468_, v_fst_2475_, v_fst_2479_, v_fst_2483_, v_nondep_2472_);
v_e_x27_2366_ = v___x_2492_;
v___y_2367_ = v_snd_2484_;
goto v___jp_2365_;
}
else
{
size_t v___x_2493_; size_t v___x_2494_; uint8_t v___x_2495_; 
v___x_2493_ = lean_ptr_addr(v_body_2471_);
v___x_2494_ = lean_ptr_addr(v_fst_2483_);
v___x_2495_ = lean_usize_dec_eq(v___x_2493_, v___x_2494_);
if (v___x_2495_ == 0)
{
lean_object* v___x_2496_; 
lean_inc(v_declName_2468_);
v___x_2496_ = l_Lean_Expr_letE___override(v_declName_2468_, v_fst_2475_, v_fst_2479_, v_fst_2483_, v_nondep_2472_);
v_e_x27_2366_ = v___x_2496_;
v___y_2367_ = v_snd_2484_;
goto v___jp_2365_;
}
else
{
lean_dec(v_fst_2483_);
lean_dec(v_fst_2479_);
lean_dec(v_fst_2475_);
lean_inc_ref(v_e_2346_);
v_e_x27_2366_ = v_e_2346_;
v___y_2367_ = v_snd_2484_;
goto v___jp_2365_;
}
}
}
}
else
{
lean_dec(v_fst_2479_);
lean_dec(v_fst_2475_);
lean_dec_ref_known(v_e_2346_, 4);
return v___x_2481_;
}
}
else
{
lean_dec(v_fst_2475_);
lean_dec_ref_known(v_e_2346_, 4);
return v___x_2477_;
}
}
else
{
lean_dec_ref_known(v_e_2346_, 4);
return v___x_2473_;
}
}
case 10:
{
lean_object* v_expr_2497_; lean_object* v___x_2498_; 
v_expr_2497_ = lean_ctor_get(v_e_2346_, 1);
lean_inc_ref(v_expr_2497_);
v___x_2498_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_expr_2497_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2498_) == 0)
{
lean_object* v_a_2499_; lean_object* v_fst_2500_; lean_object* v_snd_2501_; 
v_a_2499_ = lean_ctor_get(v___x_2498_, 0);
lean_inc(v_a_2499_);
lean_dec_ref_known(v___x_2498_, 1);
v_fst_2500_ = lean_ctor_get(v_a_2499_, 0);
lean_inc(v_fst_2500_);
v_snd_2501_ = lean_ctor_get(v_a_2499_, 1);
lean_inc(v_snd_2501_);
lean_dec(v_a_2499_);
v_e_x27_2366_ = v_fst_2500_;
v___y_2367_ = v_snd_2501_;
goto v___jp_2365_;
}
else
{
lean_dec_ref_known(v_e_2346_, 2);
return v___x_2498_;
}
}
case 11:
{
lean_object* v_typeName_2502_; lean_object* v_idx_2503_; lean_object* v_struct_2504_; lean_object* v___x_2505_; 
v_typeName_2502_ = lean_ctor_get(v_e_2346_, 0);
v_idx_2503_ = lean_ctor_get(v_e_2346_, 1);
v_struct_2504_ = lean_ctor_get(v_e_2346_, 2);
lean_inc_ref(v_struct_2504_);
v___x_2505_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_struct_2504_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2505_) == 0)
{
lean_object* v_a_2506_; lean_object* v_fst_2507_; lean_object* v_snd_2508_; size_t v___x_2509_; size_t v___x_2510_; uint8_t v___x_2511_; 
v_a_2506_ = lean_ctor_get(v___x_2505_, 0);
lean_inc(v_a_2506_);
lean_dec_ref_known(v___x_2505_, 1);
v_fst_2507_ = lean_ctor_get(v_a_2506_, 0);
lean_inc(v_fst_2507_);
v_snd_2508_ = lean_ctor_get(v_a_2506_, 1);
lean_inc(v_snd_2508_);
lean_dec(v_a_2506_);
v___x_2509_ = lean_ptr_addr(v_struct_2504_);
v___x_2510_ = lean_ptr_addr(v_fst_2507_);
v___x_2511_ = lean_usize_dec_eq(v___x_2509_, v___x_2510_);
if (v___x_2511_ == 0)
{
lean_object* v___x_2512_; 
lean_inc(v_idx_2503_);
lean_inc(v_typeName_2502_);
v___x_2512_ = l_Lean_Expr_proj___override(v_typeName_2502_, v_idx_2503_, v_fst_2507_);
v_e_x27_2366_ = v___x_2512_;
v___y_2367_ = v_snd_2508_;
goto v___jp_2365_;
}
else
{
lean_dec(v_fst_2507_);
lean_inc_ref(v_e_2346_);
v_e_x27_2366_ = v_e_2346_;
v___y_2367_ = v_snd_2508_;
goto v___jp_2365_;
}
}
else
{
lean_dec_ref_known(v_e_2346_, 3);
return v___x_2505_;
}
}
default: 
{
lean_inc(v_recursorMap_2385_);
lean_inc_ref(v_noMDataExprs_2381_);
lean_inc_ref(v_visitedConstants_2380_);
lean_inc_ref(v_visitedExprs_2379_);
lean_inc_ref(v_visitedLevels_2378_);
lean_inc_ref(v_visitedNames_2377_);
lean_dec_ref(v_a_2348_);
lean_inc_ref(v_e_2346_);
v_e_x27_2351_ = v_e_2346_;
v_visitedNames_2352_ = v_visitedNames_2377_;
v_visitedLevels_2353_ = v_visitedLevels_2378_;
v_visitedExprs_2354_ = v_visitedExprs_2379_;
v_visitedConstants_2355_ = v_visitedConstants_2380_;
v_noMDataExprs_2356_ = v_noMDataExprs_2381_;
v_exportMData_2357_ = v_exportMData_2382_;
v_exportUnsafe_2358_ = v_exportUnsafe_2383_;
v_ignoreMissing_2359_ = v_ignoreMissing_2384_;
v_recursorMap_2360_ = v_recursorMap_2385_;
goto v___jp_2350_;
}
}
}
v___jp_2350_:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
lean_inc_ref(v_e_x27_2351_);
v___x_2361_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_noMDataExprs_2356_, v_e_2346_, v_e_x27_2351_);
v___x_2362_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2362_, 0, v_visitedNames_2352_);
lean_ctor_set(v___x_2362_, 1, v_visitedLevels_2353_);
lean_ctor_set(v___x_2362_, 2, v_visitedExprs_2354_);
lean_ctor_set(v___x_2362_, 3, v_visitedConstants_2355_);
lean_ctor_set(v___x_2362_, 4, v___x_2361_);
lean_ctor_set(v___x_2362_, 5, v_recursorMap_2360_);
lean_ctor_set_uint8(v___x_2362_, sizeof(void*)*6, v_exportMData_2357_);
lean_ctor_set_uint8(v___x_2362_, sizeof(void*)*6 + 1, v_exportUnsafe_2358_);
lean_ctor_set_uint8(v___x_2362_, sizeof(void*)*6 + 2, v_ignoreMissing_2359_);
v___x_2363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2363_, 0, v_e_x27_2351_);
lean_ctor_set(v___x_2363_, 1, v___x_2362_);
v___x_2364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2363_);
return v___x_2364_;
}
v___jp_2365_:
{
lean_object* v_visitedNames_2368_; lean_object* v_visitedLevels_2369_; lean_object* v_visitedExprs_2370_; lean_object* v_visitedConstants_2371_; lean_object* v_noMDataExprs_2372_; uint8_t v_exportMData_2373_; uint8_t v_exportUnsafe_2374_; uint8_t v_ignoreMissing_2375_; lean_object* v_recursorMap_2376_; 
v_visitedNames_2368_ = lean_ctor_get(v___y_2367_, 0);
lean_inc_ref(v_visitedNames_2368_);
v_visitedLevels_2369_ = lean_ctor_get(v___y_2367_, 1);
lean_inc_ref(v_visitedLevels_2369_);
v_visitedExprs_2370_ = lean_ctor_get(v___y_2367_, 2);
lean_inc_ref(v_visitedExprs_2370_);
v_visitedConstants_2371_ = lean_ctor_get(v___y_2367_, 3);
lean_inc_ref(v_visitedConstants_2371_);
v_noMDataExprs_2372_ = lean_ctor_get(v___y_2367_, 4);
lean_inc_ref(v_noMDataExprs_2372_);
v_exportMData_2373_ = lean_ctor_get_uint8(v___y_2367_, sizeof(void*)*6);
v_exportUnsafe_2374_ = lean_ctor_get_uint8(v___y_2367_, sizeof(void*)*6 + 1);
v_ignoreMissing_2375_ = lean_ctor_get_uint8(v___y_2367_, sizeof(void*)*6 + 2);
v_recursorMap_2376_ = lean_ctor_get(v___y_2367_, 5);
lean_inc(v_recursorMap_2376_);
lean_dec_ref(v___y_2367_);
v_e_x27_2351_ = v_e_x27_2366_;
v_visitedNames_2352_ = v_visitedNames_2368_;
v_visitedLevels_2353_ = v_visitedLevels_2369_;
v_visitedExprs_2354_ = v_visitedExprs_2370_;
v_visitedConstants_2355_ = v_visitedConstants_2371_;
v_noMDataExprs_2356_ = v_noMDataExprs_2372_;
v_exportMData_2357_ = v_exportMData_2373_;
v_exportUnsafe_2358_ = v_exportUnsafe_2374_;
v_ignoreMissing_2359_ = v_ignoreMissing_2375_;
v_recursorMap_2360_ = v_recursorMap_2376_;
goto v___jp_2350_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData___boxed(lean_object* v_e_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_2513_, v_a_2514_, v_a_2515_);
lean_dec_ref(v_a_2514_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0(lean_object* v_00_u03b2_2518_, lean_object* v_m_2519_, lean_object* v_a_2520_, lean_object* v_b_2521_){
_start:
{
lean_object* v___x_2522_; 
v___x_2522_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_m_2519_, v_a_2520_, v_b_2521_);
return v___x_2522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(lean_object* v_00_u03b2_2523_, lean_object* v_m_2524_, lean_object* v_a_2525_){
_start:
{
lean_object* v___x_2526_; 
v___x_2526_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2524_, v_a_2525_);
return v___x_2526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___boxed(lean_object* v_00_u03b2_2527_, lean_object* v_m_2528_, lean_object* v_a_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(v_00_u03b2_2527_, v_m_2528_, v_a_2529_);
lean_dec_ref(v_a_2529_);
lean_dec_ref(v_m_2528_);
return v_res_2530_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(lean_object* v_00_u03b2_2531_, lean_object* v_a_2532_, lean_object* v_x_2533_){
_start:
{
uint8_t v___x_2534_; 
v___x_2534_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2532_, v_x_2533_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2535_, lean_object* v_a_2536_, lean_object* v_x_2537_){
_start:
{
uint8_t v_res_2538_; lean_object* v_r_2539_; 
v_res_2538_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(v_00_u03b2_2535_, v_a_2536_, v_x_2537_);
lean_dec(v_x_2537_);
lean_dec_ref(v_a_2536_);
v_r_2539_ = lean_box(v_res_2538_);
return v_r_2539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1(lean_object* v_00_u03b2_2540_, lean_object* v_data_2541_){
_start:
{
lean_object* v___x_2542_; 
v___x_2542_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_data_2541_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2(lean_object* v_00_u03b2_2543_, lean_object* v_a_2544_, lean_object* v_b_2545_, lean_object* v_x_2546_){
_start:
{
lean_object* v___x_2547_; 
v___x_2547_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2544_, v_b_2545_, v_x_2546_);
return v___x_2547_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(lean_object* v_00_u03b2_2548_, lean_object* v_a_2549_, lean_object* v_x_2550_){
_start:
{
lean_object* v___x_2551_; 
v___x_2551_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2549_, v_x_2550_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2552_, lean_object* v_a_2553_, lean_object* v_x_2554_){
_start:
{
lean_object* v_res_2555_; 
v_res_2555_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(v_00_u03b2_2552_, v_a_2553_, v_x_2554_);
lean_dec(v_x_2554_);
lean_dec_ref(v_a_2553_);
return v_res_2555_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2556_, lean_object* v_i_2557_, lean_object* v_source_2558_, lean_object* v_target_2559_){
_start:
{
lean_object* v___x_2560_; 
v___x_2560_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v_i_2557_, v_source_2558_, v_target_2559_);
return v___x_2560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2561_, lean_object* v_x_2562_, lean_object* v_x_2563_){
_start:
{
lean_object* v___x_2564_; 
v___x_2564_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_x_2562_, v_x_2563_);
return v___x_2564_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(lean_object* v_d_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_){
_start:
{
lean_object* v_out_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; uint8_t v___x_2576_; 
v_out_2569_ = lean_ctor_get(v_a_2566_, 1);
v___x_2570_ = lean_st_ref_take(v_out_2569_);
v___x_2571_ = l_LeanExport_Scan_writeDeclLine(v_d_2565_, v___x_2570_);
v___x_2572_ = lean_st_ref_put(v_out_2569_, v___x_2571_);
v___x_2573_ = lean_st_ref_get(v_out_2569_);
v___x_2574_ = lean_unsigned_to_nat(1048576u);
v___x_2575_ = lean_byte_array_size(v___x_2573_);
lean_dec(v___x_2573_);
v___x_2576_ = lean_nat_dec_le(v___x_2574_, v___x_2575_);
if (v___x_2576_ == 0)
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; 
v___x_2577_ = lean_box(0);
v___x_2578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2578_, 0, v___x_2577_);
lean_ctor_set(v___x_2578_, 1, v_a_2567_);
v___x_2579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2579_, 0, v___x_2578_);
return v___x_2579_;
}
else
{
lean_object* v___x_2580_; 
v___x_2580_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_2569_);
if (lean_ptr_tag(v___x_2580_) == 0)
{
lean_object* v_a_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2589_; 
v_a_2581_ = lean_ctor_get(v___x_2580_, 0);
v_isSharedCheck_2589_ = !lean_is_exclusive(v___x_2580_);
if (v_isSharedCheck_2589_ == 0)
{
v___x_2583_ = v___x_2580_;
v_isShared_2584_ = v_isSharedCheck_2589_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_a_2581_);
lean_dec(v___x_2580_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2589_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2585_; lean_object* v___x_2587_; 
v___x_2585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2585_, 0, v_a_2581_);
lean_ctor_set(v___x_2585_, 1, v_a_2567_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 0, v___x_2585_);
v___x_2587_ = v___x_2583_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v___x_2585_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
}
else
{
lean_object* v_a_2590_; lean_object* v___x_2592_; uint8_t v_isShared_2593_; uint8_t v_isSharedCheck_2597_; 
lean_dec_ref(v_a_2567_);
v_a_2590_ = lean_ctor_get(v___x_2580_, 0);
v_isSharedCheck_2597_ = !lean_is_exclusive(v___x_2580_);
if (v_isSharedCheck_2597_ == 0)
{
v___x_2592_ = v___x_2580_;
v_isShared_2593_ = v_isSharedCheck_2597_;
goto v_resetjp_2591_;
}
else
{
lean_inc(v_a_2590_);
lean_dec(v___x_2580_);
v___x_2592_ = lean_box(0);
v_isShared_2593_ = v_isSharedCheck_2597_;
goto v_resetjp_2591_;
}
v_resetjp_2591_:
{
lean_object* v___x_2595_; 
if (v_isShared_2593_ == 0)
{
v___x_2595_ = v___x_2592_;
goto v_reusejp_2594_;
}
else
{
lean_object* v_reuseFailAlloc_2596_; 
v_reuseFailAlloc_2596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2596_, 0, v_a_2590_);
v___x_2595_ = v_reuseFailAlloc_2596_;
goto v_reusejp_2594_;
}
v_reusejp_2594_:
{
return v___x_2595_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj___boxed(lean_object* v_d_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_){
_start:
{
lean_object* v_res_2602_; 
v_res_2602_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v_d_2598_, v_a_2599_, v_a_2600_);
lean_dec_ref(v_a_2599_);
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24(lean_object* v_msg_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_){
_start:
{
lean_object* v___x_2607_; lean_object* v___f_2608_; lean_object* v___f_2609_; lean_object* v___f_2610_; lean_object* v___f_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___f_2620_; lean_object* v___x_90441__overap_2621_; lean_object* v___x_2622_; 
v___x_2607_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2608_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2608_, 0, v___x_2607_);
v___f_2609_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2609_, 0, v___x_2607_);
v___f_2610_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2610_, 0, v___x_2607_);
v___f_2611_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2611_, 0, v___x_2607_);
v___x_2612_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2612_, 0, lean_box(0));
lean_closure_set(v___x_2612_, 1, lean_box(0));
lean_closure_set(v___x_2612_, 2, v___x_2607_);
v___x_2613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2613_, 0, v___x_2612_);
lean_ctor_set(v___x_2613_, 1, v___f_2608_);
v___x_2614_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2614_, 0, lean_box(0));
lean_closure_set(v___x_2614_, 1, lean_box(0));
lean_closure_set(v___x_2614_, 2, v___x_2607_);
v___x_2615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2613_);
lean_ctor_set(v___x_2615_, 1, v___x_2614_);
lean_ctor_set(v___x_2615_, 2, v___f_2609_);
lean_ctor_set(v___x_2615_, 3, v___f_2610_);
lean_ctor_set(v___x_2615_, 4, v___f_2611_);
v___x_2616_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2616_, 0, lean_box(0));
lean_closure_set(v___x_2616_, 1, lean_box(0));
lean_closure_set(v___x_2616_, 2, v___x_2607_);
v___x_2617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2615_);
lean_ctor_set(v___x_2617_, 1, v___x_2616_);
v___x_2618_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedExprRec));
v___x_2619_ = l_instInhabitedOfMonad___redArg(v___x_2617_, v___x_2618_);
v___f_2620_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2620_, 0, v___x_2619_);
v___x_90441__overap_2621_ = lean_panic_fn_borrowed(v___f_2620_, v_msg_2603_);
lean_dec_ref(v___f_2620_);
lean_inc_ref(v___y_2604_);
v___x_2622_ = lean_apply_3(v___x_90441__overap_2621_, v___y_2604_, v___y_2605_, lean_box(0));
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24___boxed(lean_object* v_msg_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_){
_start:
{
lean_object* v_res_2627_; 
v_res_2627_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v_msg_2623_, v___y_2624_, v___y_2625_);
lean_dec_ref(v___y_2624_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4(lean_object* v_msg_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
lean_object* v___x_2632_; lean_object* v___f_2633_; lean_object* v___f_2634_; lean_object* v___f_2635_; lean_object* v___f_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___f_2645_; lean_object* v___x_87417__overap_2646_; lean_object* v___x_2647_; 
v___x_2632_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2633_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2633_, 0, v___x_2632_);
v___f_2634_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2634_, 0, v___x_2632_);
v___f_2635_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2635_, 0, v___x_2632_);
v___f_2636_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2636_, 0, v___x_2632_);
v___x_2637_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2637_, 0, lean_box(0));
lean_closure_set(v___x_2637_, 1, lean_box(0));
lean_closure_set(v___x_2637_, 2, v___x_2632_);
v___x_2638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2637_);
lean_ctor_set(v___x_2638_, 1, v___f_2633_);
v___x_2639_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2639_, 0, lean_box(0));
lean_closure_set(v___x_2639_, 1, lean_box(0));
lean_closure_set(v___x_2639_, 2, v___x_2632_);
v___x_2640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2638_);
lean_ctor_set(v___x_2640_, 1, v___x_2639_);
lean_ctor_set(v___x_2640_, 2, v___f_2634_);
lean_ctor_set(v___x_2640_, 3, v___f_2635_);
lean_ctor_set(v___x_2640_, 4, v___f_2636_);
v___x_2641_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2641_, 0, lean_box(0));
lean_closure_set(v___x_2641_, 1, lean_box(0));
lean_closure_set(v___x_2641_, 2, v___x_2632_);
v___x_2642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2640_);
lean_ctor_set(v___x_2642_, 1, v___x_2641_);
v___x_2643_ = lean_box(0);
v___x_2644_ = l_instInhabitedOfMonad___redArg(v___x_2642_, v___x_2643_);
v___f_2645_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2645_, 0, v___x_2644_);
v___x_87417__overap_2646_ = lean_panic_fn_borrowed(v___f_2645_, v_msg_2628_);
lean_dec_ref(v___f_2645_);
lean_inc_ref(v___y_2629_);
v___x_2647_ = lean_apply_3(v___x_87417__overap_2646_, v___y_2629_, v___y_2630_, lean_box(0));
return v___x_2647_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4___boxed(lean_object* v_msg_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_){
_start:
{
lean_object* v_res_2652_; 
v_res_2652_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v_msg_2648_, v___y_2649_, v___y_2650_);
lean_dec_ref(v___y_2649_);
return v_res_2652_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__5(lean_object* v_msg_2653_){
_start:
{
lean_object* v___x_2654_; lean_object* v___x_2655_; 
v___x_2654_ = l_Lean_instInhabitedConstantInfo_default;
v___x_2655_ = lean_panic_fn_borrowed(v___x_2654_, v_msg_2653_);
return v___x_2655_;
}
}
static lean_object* _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2656_; 
v___x_2656_ = l_Array_instInhabited___redArg();
return v___x_2656_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3(lean_object* v_msg_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_){
_start:
{
lean_object* v___x_2661_; lean_object* v___f_2662_; lean_object* v___f_2663_; lean_object* v___f_2664_; lean_object* v___f_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___f_2675_; lean_object* v___x_87405__overap_2676_; lean_object* v___x_2677_; 
v___x_2661_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2662_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2662_, 0, v___x_2661_);
v___f_2663_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2663_, 0, v___x_2661_);
v___f_2664_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2664_, 0, v___x_2661_);
v___f_2665_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2665_, 0, v___x_2661_);
v___x_2666_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2666_, 0, lean_box(0));
lean_closure_set(v___x_2666_, 1, lean_box(0));
lean_closure_set(v___x_2666_, 2, v___x_2661_);
v___x_2667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2666_);
lean_ctor_set(v___x_2667_, 1, v___f_2662_);
v___x_2668_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2668_, 0, lean_box(0));
lean_closure_set(v___x_2668_, 1, lean_box(0));
lean_closure_set(v___x_2668_, 2, v___x_2661_);
v___x_2669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2669_, 0, v___x_2667_);
lean_ctor_set(v___x_2669_, 1, v___x_2668_);
lean_ctor_set(v___x_2669_, 2, v___f_2663_);
lean_ctor_set(v___x_2669_, 3, v___f_2664_);
lean_ctor_set(v___x_2669_, 4, v___f_2665_);
v___x_2670_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2670_, 0, lean_box(0));
lean_closure_set(v___x_2670_, 1, lean_box(0));
lean_closure_set(v___x_2670_, 2, v___x_2661_);
v___x_2671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2671_, 0, v___x_2669_);
lean_ctor_set(v___x_2671_, 1, v___x_2670_);
v___x_2672_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2673_, 0, v___x_2672_);
v___x_2674_ = l_instInhabitedOfMonad___redArg(v___x_2671_, v___x_2673_);
v___f_2675_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2675_, 0, v___x_2674_);
v___x_87405__overap_2676_ = lean_panic_fn_borrowed(v___f_2675_, v_msg_2657_);
lean_dec_ref(v___f_2675_);
lean_inc_ref(v___y_2658_);
v___x_2677_ = lean_apply_3(v___x_87405__overap_2676_, v___y_2658_, v___y_2659_, lean_box(0));
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3___boxed(lean_object* v_msg_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_){
_start:
{
lean_object* v_res_2682_; 
v_res_2682_ = l_panic___at___00LeanExport_dumpConstant_spec__3(v_msg_2678_, v___y_2679_, v___y_2680_);
lean_dec_ref(v___y_2679_);
return v_res_2682_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2(void){
_start:
{
lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; 
v___x_2685_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1));
v___x_2686_ = lean_unsigned_to_nat(8u);
v___x_2687_ = lean_unsigned_to_nat(330u);
v___x_2688_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2689_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2690_ = l_mkPanicMessageWithDecl(v___x_2689_, v___x_2688_, v___x_2687_, v___x_2686_, v___x_2685_);
return v___x_2690_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4(void){
_start:
{
lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; 
v___x_2692_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__3));
v___x_2693_ = lean_unsigned_to_nat(13u);
v___x_2694_ = lean_unsigned_to_nat(332u);
v___x_2695_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2696_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2697_ = l_mkPanicMessageWithDecl(v___x_2696_, v___x_2695_, v___x_2694_, v___x_2693_, v___x_2692_);
return v___x_2697_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8(void){
_start:
{
lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; 
v___x_2701_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__7));
v___x_2702_ = lean_unsigned_to_nat(14u);
v___x_2703_ = lean_unsigned_to_nat(22u);
v___x_2704_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__6));
v___x_2705_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__5));
v___x_2706_ = l_mkPanicMessageWithDecl(v___x_2705_, v___x_2704_, v___x_2703_, v___x_2702_, v___x_2701_);
return v___x_2706_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(uint8_t v___x_2707_, lean_object* v_init_2708_, lean_object* v_x_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_){
_start:
{
lean_object* v_d_2714_; lean_object* v___y_2715_; 
if (!lean_is_scalar(v_x_2709_))
{
lean_object* v_k_2719_; lean_object* v_l_2720_; lean_object* v_r_2721_; lean_object* v___x_2722_; 
v_k_2719_ = lean_ctor_get(v_x_2709_, 1);
v_l_2720_ = lean_ctor_get(v_x_2709_, 3);
v_r_2721_ = lean_ctor_get(v_x_2709_, 4);
v___x_2722_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_2707_, v_init_2708_, v_l_2720_, v___y_2710_, v___y_2711_);
if (lean_ptr_tag(v___x_2722_) == 0)
{
lean_object* v_a_2723_; lean_object* v_fst_2724_; 
v_a_2723_ = lean_ctor_get(v___x_2722_, 0);
lean_inc(v_a_2723_);
lean_dec_ref_known(v___x_2722_, 1);
v_fst_2724_ = lean_ctor_get(v_a_2723_, 0);
lean_inc(v_fst_2724_);
if (lean_obj_tag(v_fst_2724_) == 0)
{
lean_object* v_snd_2725_; lean_object* v_a_2726_; 
v_snd_2725_ = lean_ctor_get(v_a_2723_, 1);
lean_inc(v_snd_2725_);
lean_dec(v_a_2723_);
v_a_2726_ = lean_ctor_get(v_fst_2724_, 0);
lean_inc(v_a_2726_);
lean_dec_ref_known(v_fst_2724_, 1);
v_d_2714_ = v_a_2726_;
v___y_2715_ = v_snd_2725_;
goto v___jp_2713_;
}
else
{
lean_object* v_snd_2727_; lean_object* v_a_2728_; lean_object* v___y_2730_; lean_object* v___y_2734_; lean_object* v_env_2760_; lean_object* v___x_2761_; 
v_snd_2727_ = lean_ctor_get(v_a_2723_, 1);
lean_inc(v_snd_2727_);
lean_dec(v_a_2723_);
v_a_2728_ = lean_ctor_get(v_fst_2724_, 0);
lean_inc(v_a_2728_);
lean_dec_ref_known(v_fst_2724_, 1);
v_env_2760_ = lean_ctor_get(v___y_2710_, 0);
v___x_2761_ = l_Lean_Environment_find_x3f(v_env_2760_, v_k_2719_, v___x_2707_);
if (!lean_is_scalar(v___x_2761_))
{
lean_object* v_val_2764_; 
v_val_2764_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_val_2764_);
lean_dec_ref_known(v___x_2761_, 1);
v___y_2734_ = v_val_2764_;
goto v___jp_2733_;
}
else
{
lean_object* v___x_2762_; lean_object* v___x_2763_; 
v___x_2762_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2763_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2762_);
v___y_2734_ = v___x_2763_;
goto v___jp_2733_;
}
v___jp_2729_:
{
lean_object* v___x_2731_; 
v___x_2731_ = lean_array_push(v_a_2728_, v___y_2730_);
v_init_2708_ = v___x_2731_;
v_x_2709_ = v_r_2721_;
v___y_2711_ = v_snd_2727_;
goto _start;
}
v___jp_2733_:
{
if (lean_ptr_tag(v___y_2734_) == 7)
{
lean_object* v_val_2735_; uint8_t v_isUnsafe_2736_; 
v_val_2735_ = lean_ctor_get(v___y_2734_, 0);
lean_inc_ref(v_val_2735_);
lean_dec_ref_known(v___y_2734_, 1);
v_isUnsafe_2736_ = lean_ctor_get_uint8(v_val_2735_, sizeof(void*)*7 + 1);
if (v_isUnsafe_2736_ == 0)
{
v___y_2730_ = v_val_2735_;
goto v___jp_2729_;
}
else
{
if (v___x_2707_ == 0)
{
uint8_t v_exportUnsafe_2737_; 
v_exportUnsafe_2737_ = lean_ctor_get_uint8(v_snd_2727_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2737_ == 0)
{
lean_object* v___x_2738_; lean_object* v___x_2739_; 
lean_dec_ref(v_val_2735_);
lean_dec(v_a_2728_);
v___x_2738_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2);
v___x_2739_ = l_panic___at___00LeanExport_dumpConstant_spec__3(v___x_2738_, v___y_2710_, v_snd_2727_);
if (lean_ptr_tag(v___x_2739_) == 0)
{
lean_object* v_a_2740_; lean_object* v_fst_2741_; 
v_a_2740_ = lean_ctor_get(v___x_2739_, 0);
lean_inc(v_a_2740_);
lean_dec_ref_known(v___x_2739_, 1);
v_fst_2741_ = lean_ctor_get(v_a_2740_, 0);
lean_inc(v_fst_2741_);
if (lean_obj_tag(v_fst_2741_) == 0)
{
lean_object* v_snd_2742_; lean_object* v_a_2743_; 
v_snd_2742_ = lean_ctor_get(v_a_2740_, 1);
lean_inc(v_snd_2742_);
lean_dec(v_a_2740_);
v_a_2743_ = lean_ctor_get(v_fst_2741_, 0);
lean_inc(v_a_2743_);
lean_dec_ref_known(v_fst_2741_, 1);
v_d_2714_ = v_a_2743_;
v___y_2715_ = v_snd_2742_;
goto v___jp_2713_;
}
else
{
lean_object* v_snd_2744_; lean_object* v_a_2745_; 
v_snd_2744_ = lean_ctor_get(v_a_2740_, 1);
lean_inc(v_snd_2744_);
lean_dec(v_a_2740_);
v_a_2745_ = lean_ctor_get(v_fst_2741_, 0);
lean_inc(v_a_2745_);
lean_dec_ref_known(v_fst_2741_, 1);
v_init_2708_ = v_a_2745_;
v_x_2709_ = v_r_2721_;
v___y_2711_ = v_snd_2744_;
goto _start;
}
}
else
{
return v___x_2739_;
}
}
else
{
v___y_2730_ = v_val_2735_;
goto v___jp_2729_;
}
}
else
{
v___y_2730_ = v_val_2735_;
goto v___jp_2729_;
}
}
}
else
{
lean_object* v___x_2747_; lean_object* v___x_2748_; 
lean_dec_ref(v___y_2734_);
v___x_2747_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4);
v___x_2748_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2747_, v___y_2710_, v_snd_2727_);
if (lean_ptr_tag(v___x_2748_) == 0)
{
lean_object* v_a_2749_; lean_object* v_snd_2750_; 
v_a_2749_ = lean_ctor_get(v___x_2748_, 0);
lean_inc(v_a_2749_);
lean_dec_ref_known(v___x_2748_, 1);
v_snd_2750_ = lean_ctor_get(v_a_2749_, 1);
lean_inc(v_snd_2750_);
lean_dec(v_a_2749_);
v_init_2708_ = v_a_2728_;
v_x_2709_ = v_r_2721_;
v___y_2711_ = v_snd_2750_;
goto _start;
}
else
{
lean_object* v_a_2752_; lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2759_; 
lean_dec(v_a_2728_);
v_a_2752_ = lean_ctor_get(v___x_2748_, 0);
v_isSharedCheck_2759_ = !lean_is_exclusive(v___x_2748_);
if (v_isSharedCheck_2759_ == 0)
{
v___x_2754_ = v___x_2748_;
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
else
{
lean_inc(v_a_2752_);
lean_dec(v___x_2748_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v___x_2757_; 
if (v_isShared_2755_ == 0)
{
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
return v___x_2757_;
}
}
}
}
}
}
}
else
{
return v___x_2722_;
}
}
else
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2765_, 0, v_init_2708_);
v___x_2766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2765_);
lean_ctor_set(v___x_2766_, 1, v___y_2711_);
v___x_2767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2766_);
return v___x_2767_;
}
v___jp_2713_:
{
lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; 
v___x_2716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2716_, 0, v_d_2714_);
v___x_2717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2717_, 0, v___x_2716_);
lean_ctor_set(v___x_2717_, 1, v___y_2715_);
v___x_2718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2718_, 0, v___x_2717_);
return v___x_2718_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___boxed(lean_object* v___x_2768_, lean_object* v_init_2769_, lean_object* v_x_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
uint8_t v___x_92034__boxed_2774_; lean_object* v_res_2775_; 
v___x_92034__boxed_2774_ = lean_unbox(v___x_2768_);
v_res_2775_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_92034__boxed_2774_, v_init_2769_, v_x_2770_, v___y_2771_, v___y_2772_);
lean_dec_ref(v___y_2771_);
lean_dec(v_x_2770_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7(lean_object* v_msg_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_){
_start:
{
lean_object* v___x_2780_; lean_object* v___f_2781_; lean_object* v___f_2782_; lean_object* v___f_2783_; lean_object* v___f_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___f_2794_; lean_object* v___x_87690__overap_2795_; lean_object* v___x_2796_; 
v___x_2780_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2781_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2781_, 0, v___x_2780_);
v___f_2782_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2782_, 0, v___x_2780_);
v___f_2783_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2783_, 0, v___x_2780_);
v___f_2784_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2784_, 0, v___x_2780_);
v___x_2785_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2785_, 0, lean_box(0));
lean_closure_set(v___x_2785_, 1, lean_box(0));
lean_closure_set(v___x_2785_, 2, v___x_2780_);
v___x_2786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2786_, 0, v___x_2785_);
lean_ctor_set(v___x_2786_, 1, v___f_2781_);
v___x_2787_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2787_, 0, lean_box(0));
lean_closure_set(v___x_2787_, 1, lean_box(0));
lean_closure_set(v___x_2787_, 2, v___x_2780_);
v___x_2788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2788_, 0, v___x_2786_);
lean_ctor_set(v___x_2788_, 1, v___x_2787_);
lean_ctor_set(v___x_2788_, 2, v___f_2782_);
lean_ctor_set(v___x_2788_, 3, v___f_2783_);
lean_ctor_set(v___x_2788_, 4, v___f_2784_);
v___x_2789_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2789_, 0, lean_box(0));
lean_closure_set(v___x_2789_, 1, lean_box(0));
lean_closure_set(v___x_2789_, 2, v___x_2780_);
v___x_2790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2788_);
lean_ctor_set(v___x_2790_, 1, v___x_2789_);
v___x_2791_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2792_, 0, v___x_2791_);
v___x_2793_ = l_instInhabitedOfMonad___redArg(v___x_2790_, v___x_2792_);
v___f_2794_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2794_, 0, v___x_2793_);
v___x_87690__overap_2795_ = lean_panic_fn_borrowed(v___f_2794_, v_msg_2776_);
lean_dec_ref(v___f_2794_);
lean_inc_ref(v___y_2777_);
v___x_2796_ = lean_apply_3(v___x_87690__overap_2795_, v___y_2777_, v___y_2778_, lean_box(0));
return v___x_2796_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7___boxed(lean_object* v_msg_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
lean_object* v_res_2801_; 
v_res_2801_ = l_panic___at___00LeanExport_dumpConstant_spec__7(v_msg_2797_, v___y_2798_, v___y_2799_);
lean_dec_ref(v___y_2798_);
return v_res_2801_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; 
v___x_2803_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0));
v___x_2804_ = lean_unsigned_to_nat(10u);
v___x_2805_ = lean_unsigned_to_nat(310u);
v___x_2806_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2807_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2808_ = l_mkPanicMessageWithDecl(v___x_2807_, v___x_2806_, v___x_2805_, v___x_2804_, v___x_2803_);
return v___x_2808_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2810_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2));
v___x_2811_ = lean_unsigned_to_nat(15u);
v___x_2812_ = lean_unsigned_to_nat(312u);
v___x_2813_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2814_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2815_ = l_mkPanicMessageWithDecl(v___x_2814_, v___x_2813_, v___x_2812_, v___x_2811_, v___x_2810_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(uint8_t v___y_2816_, uint8_t v___x_2817_, lean_object* v_as_x27_2818_, lean_object* v_b_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_){
_start:
{
if (!lean_is_scalar(v_as_x27_2818_))
{
lean_object* v_head_2825_; lean_object* v_tail_2826_; lean_object* v___y_2828_; lean_object* v___y_2832_; lean_object* v___y_2867_; lean_object* v_env_2883_; lean_object* v___x_2884_; 
v_head_2825_ = lean_ctor_get(v_as_x27_2818_, 0);
v_tail_2826_ = lean_ctor_get(v_as_x27_2818_, 1);
v_env_2883_ = lean_ctor_get(v___y_2820_, 0);
v___x_2884_ = l_Lean_Environment_find_x3f(v_env_2883_, v_head_2825_, v___x_2817_);
if (!lean_is_scalar(v___x_2884_))
{
lean_object* v_val_2887_; 
v_val_2887_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_val_2887_);
lean_dec_ref_known(v___x_2884_, 1);
v___y_2867_ = v_val_2887_;
goto v___jp_2866_;
}
else
{
lean_object* v___x_2885_; lean_object* v___x_2886_; 
v___x_2885_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2886_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2885_);
v___y_2867_ = v___x_2886_;
goto v___jp_2866_;
}
v___jp_2827_:
{
lean_object* v___x_2829_; 
v___x_2829_ = lean_array_push(v_b_2819_, v___y_2828_);
v_as_x27_2818_ = v_tail_2826_;
v_b_2819_ = v___x_2829_;
goto _start;
}
v___jp_2831_:
{
uint8_t v_exportUnsafe_2833_; 
v_exportUnsafe_2833_ = lean_ctor_get_uint8(v___y_2821_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2833_ == 0)
{
lean_object* v___x_2834_; lean_object* v___x_2835_; 
lean_dec_ref(v___y_2832_);
lean_dec_ref(v_b_2819_);
v___x_2834_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1);
v___x_2835_ = l_panic___at___00LeanExport_dumpConstant_spec__7(v___x_2834_, v___y_2820_, v___y_2821_);
if (lean_ptr_tag(v___x_2835_) == 0)
{
lean_object* v_a_2836_; lean_object* v___x_2838_; uint8_t v_isShared_2839_; uint8_t v_isSharedCheck_2857_; 
v_a_2836_ = lean_ctor_get(v___x_2835_, 0);
v_isSharedCheck_2857_ = !lean_is_exclusive(v___x_2835_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2838_ = v___x_2835_;
v_isShared_2839_ = v_isSharedCheck_2857_;
goto v_resetjp_2837_;
}
else
{
lean_inc(v_a_2836_);
lean_dec(v___x_2835_);
v___x_2838_ = lean_box(0);
v_isShared_2839_ = v_isSharedCheck_2857_;
goto v_resetjp_2837_;
}
v_resetjp_2837_:
{
lean_object* v_fst_2840_; 
v_fst_2840_ = lean_ctor_get(v_a_2836_, 0);
lean_inc(v_fst_2840_);
if (lean_obj_tag(v_fst_2840_) == 0)
{
lean_object* v_snd_2841_; lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_2852_; 
v_snd_2841_ = lean_ctor_get(v_a_2836_, 1);
v_isSharedCheck_2852_ = !lean_is_exclusive(v_a_2836_);
if (v_isSharedCheck_2852_ == 0)
{
lean_object* v_unused_2853_; 
v_unused_2853_ = lean_ctor_get(v_a_2836_, 0);
lean_dec(v_unused_2853_);
v___x_2843_ = v_a_2836_;
v_isShared_2844_ = v_isSharedCheck_2852_;
goto v_resetjp_2842_;
}
else
{
lean_inc(v_snd_2841_);
lean_dec(v_a_2836_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_2852_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
lean_object* v_a_2845_; lean_object* v___x_2847_; 
v_a_2845_ = lean_ctor_get(v_fst_2840_, 0);
lean_inc(v_a_2845_);
lean_dec_ref_known(v_fst_2840_, 1);
if (v_isShared_2844_ == 0)
{
lean_ctor_set(v___x_2843_, 0, v_a_2845_);
v___x_2847_ = v___x_2843_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v_a_2845_);
lean_ctor_set(v_reuseFailAlloc_2851_, 1, v_snd_2841_);
v___x_2847_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
lean_object* v___x_2849_; 
if (v_isShared_2839_ == 0)
{
lean_ctor_set(v___x_2838_, 0, v___x_2847_);
v___x_2849_ = v___x_2838_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2847_);
v___x_2849_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2848_;
}
v_reusejp_2848_:
{
return v___x_2849_;
}
}
}
}
else
{
lean_object* v_snd_2854_; lean_object* v_a_2855_; 
lean_del_object(v___x_2838_);
v_snd_2854_ = lean_ctor_get(v_a_2836_, 1);
lean_inc(v_snd_2854_);
lean_dec(v_a_2836_);
v_a_2855_ = lean_ctor_get(v_fst_2840_, 0);
lean_inc(v_a_2855_);
lean_dec_ref_known(v_fst_2840_, 1);
v_as_x27_2818_ = v_tail_2826_;
v_b_2819_ = v_a_2855_;
v___y_2821_ = v_snd_2854_;
goto _start;
}
}
}
else
{
lean_object* v_a_2858_; lean_object* v___x_2860_; uint8_t v_isShared_2861_; uint8_t v_isSharedCheck_2865_; 
v_a_2858_ = lean_ctor_get(v___x_2835_, 0);
v_isSharedCheck_2865_ = !lean_is_exclusive(v___x_2835_);
if (v_isSharedCheck_2865_ == 0)
{
v___x_2860_ = v___x_2835_;
v_isShared_2861_ = v_isSharedCheck_2865_;
goto v_resetjp_2859_;
}
else
{
lean_inc(v_a_2858_);
lean_dec(v___x_2835_);
v___x_2860_ = lean_box(0);
v_isShared_2861_ = v_isSharedCheck_2865_;
goto v_resetjp_2859_;
}
v_resetjp_2859_:
{
lean_object* v___x_2863_; 
if (v_isShared_2861_ == 0)
{
v___x_2863_ = v___x_2860_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v_a_2858_);
v___x_2863_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
return v___x_2863_;
}
}
}
}
else
{
v___y_2828_ = v___y_2832_;
goto v___jp_2827_;
}
}
v___jp_2866_:
{
if (lean_ptr_tag(v___y_2867_) == 6)
{
lean_object* v_val_2868_; uint8_t v_isUnsafe_2869_; 
v_val_2868_ = lean_ctor_get(v___y_2867_, 0);
lean_inc_ref(v_val_2868_);
lean_dec_ref_known(v___y_2867_, 1);
v_isUnsafe_2869_ = lean_ctor_get_uint8(v_val_2868_, sizeof(void*)*5);
if (v_isUnsafe_2869_ == 0)
{
if (v___y_2816_ == 0)
{
v___y_2832_ = v_val_2868_;
goto v___jp_2831_;
}
else
{
v___y_2828_ = v_val_2868_;
goto v___jp_2827_;
}
}
else
{
v___y_2832_ = v_val_2868_;
goto v___jp_2831_;
}
}
else
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
lean_dec_ref(v___y_2867_);
v___x_2870_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3);
v___x_2871_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2870_, v___y_2820_, v___y_2821_);
if (lean_ptr_tag(v___x_2871_) == 0)
{
lean_object* v_a_2872_; lean_object* v_snd_2873_; 
v_a_2872_ = lean_ctor_get(v___x_2871_, 0);
lean_inc(v_a_2872_);
lean_dec_ref_known(v___x_2871_, 1);
v_snd_2873_ = lean_ctor_get(v_a_2872_, 1);
lean_inc(v_snd_2873_);
lean_dec(v_a_2872_);
v_as_x27_2818_ = v_tail_2826_;
v___y_2821_ = v_snd_2873_;
goto _start;
}
else
{
lean_object* v_a_2875_; lean_object* v___x_2877_; uint8_t v_isShared_2878_; uint8_t v_isSharedCheck_2882_; 
lean_dec_ref(v_b_2819_);
v_a_2875_ = lean_ctor_get(v___x_2871_, 0);
v_isSharedCheck_2882_ = !lean_is_exclusive(v___x_2871_);
if (v_isSharedCheck_2882_ == 0)
{
v___x_2877_ = v___x_2871_;
v_isShared_2878_ = v_isSharedCheck_2882_;
goto v_resetjp_2876_;
}
else
{
lean_inc(v_a_2875_);
lean_dec(v___x_2871_);
v___x_2877_ = lean_box(0);
v_isShared_2878_ = v_isSharedCheck_2882_;
goto v_resetjp_2876_;
}
v_resetjp_2876_:
{
lean_object* v___x_2880_; 
if (v_isShared_2878_ == 0)
{
v___x_2880_ = v___x_2877_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_a_2875_);
v___x_2880_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
return v___x_2880_;
}
}
}
}
}
}
else
{
lean_object* v___x_2823_; lean_object* v___x_2824_; 
v___x_2823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2823_, 0, v_b_2819_);
lean_ctor_set(v___x_2823_, 1, v___y_2821_);
v___x_2824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2823_);
return v___x_2824_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___boxed(lean_object* v___y_2888_, lean_object* v___x_2889_, lean_object* v_as_x27_2890_, lean_object* v_b_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
uint8_t v___y_92264__boxed_2895_; uint8_t v___x_92265__boxed_2896_; lean_object* v_res_2897_; 
v___y_92264__boxed_2895_ = lean_unbox(v___y_2888_);
v___x_92265__boxed_2896_ = lean_unbox(v___x_2889_);
v_res_2897_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_92264__boxed_2895_, v___x_92265__boxed_2896_, v_as_x27_2890_, v_b_2891_, v___y_2892_, v___y_2893_);
lean_dec_ref(v___y_2892_);
lean_dec(v_as_x27_2890_);
return v_res_2897_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10(lean_object* v_msg_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
lean_object* v___x_2902_; lean_object* v___f_2903_; lean_object* v___f_2904_; lean_object* v___f_2905_; lean_object* v___f_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___f_2919_; lean_object* v___x_87976__overap_2920_; lean_object* v___x_2921_; 
v___x_2902_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2903_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2903_, 0, v___x_2902_);
v___f_2904_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2904_, 0, v___x_2902_);
v___f_2905_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2905_, 0, v___x_2902_);
v___f_2906_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2906_, 0, v___x_2902_);
v___x_2907_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2907_, 0, lean_box(0));
lean_closure_set(v___x_2907_, 1, lean_box(0));
lean_closure_set(v___x_2907_, 2, v___x_2902_);
v___x_2908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2908_, 0, v___x_2907_);
lean_ctor_set(v___x_2908_, 1, v___f_2903_);
v___x_2909_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2909_, 0, lean_box(0));
lean_closure_set(v___x_2909_, 1, lean_box(0));
lean_closure_set(v___x_2909_, 2, v___x_2902_);
v___x_2910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2908_);
lean_ctor_set(v___x_2910_, 1, v___x_2909_);
lean_ctor_set(v___x_2910_, 2, v___f_2904_);
lean_ctor_set(v___x_2910_, 3, v___f_2905_);
lean_ctor_set(v___x_2910_, 4, v___f_2906_);
v___x_2911_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2911_, 0, lean_box(0));
lean_closure_set(v___x_2911_, 1, lean_box(0));
lean_closure_set(v___x_2911_, 2, v___x_2902_);
v___x_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2910_);
lean_ctor_set(v___x_2912_, 1, v___x_2911_);
v___x_2913_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2914_ = lean_box(1);
v___x_2915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2915_, 0, v___x_2913_);
lean_ctor_set(v___x_2915_, 1, v___x_2914_);
v___x_2916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2913_);
lean_ctor_set(v___x_2916_, 1, v___x_2915_);
v___x_2917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2916_);
v___x_2918_ = l_instInhabitedOfMonad___redArg(v___x_2912_, v___x_2917_);
v___f_2919_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2919_, 0, v___x_2918_);
v___x_87976__overap_2920_ = lean_panic_fn_borrowed(v___f_2919_, v_msg_2898_);
lean_dec_ref(v___f_2919_);
lean_inc_ref(v___y_2899_);
v___x_2921_ = lean_apply_3(v___x_87976__overap_2920_, v___y_2899_, v___y_2900_, lean_box(0));
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10___boxed(lean_object* v_msg_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_){
_start:
{
lean_object* v_res_2926_; 
v_res_2926_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v_msg_2922_, v___y_2923_, v___y_2924_);
lean_dec_ref(v___y_2923_);
return v_res_2926_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(lean_object* v_t_2927_, lean_object* v_k_2928_){
_start:
{
if (!lean_is_scalar(v_t_2927_))
{
lean_object* v_k_2929_; lean_object* v_v_2930_; lean_object* v_l_2931_; lean_object* v_r_2932_; uint8_t v___x_2933_; 
v_k_2929_ = lean_ctor_get(v_t_2927_, 1);
v_v_2930_ = lean_ctor_get(v_t_2927_, 2);
v_l_2931_ = lean_ctor_get(v_t_2927_, 3);
v_r_2932_ = lean_ctor_get(v_t_2927_, 4);
v___x_2933_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2928_, v_k_2929_);
switch(v___x_2933_)
{
case 0:
{
v_t_2927_ = v_l_2931_;
goto _start;
}
case 1:
{
lean_object* v___x_2935_; 
lean_inc(v_v_2930_);
v___x_2935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2935_, 0, v_v_2930_);
return v___x_2935_;
}
case 2:
{
v_t_2927_ = v_r_2932_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2937_; 
v___x_2937_ = lean_box(0);
return v___x_2937_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg___boxed(lean_object* v_t_2938_, lean_object* v_k_2939_){
_start:
{
lean_object* v_res_2940_; 
v_res_2940_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_2938_, v_k_2939_);
lean_dec(v_k_2939_);
lean_dec(v_t_2938_);
return v_res_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(lean_object* v_as_2955_, size_t v_sz_2956_, size_t v_i_2957_, lean_object* v_b_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_){
_start:
{
uint8_t v___x_2962_; 
v___x_2962_ = lean_usize_dec_lt(v_i_2957_, v_sz_2956_);
if (v___x_2962_ == 0)
{
lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2963_, 0, v_b_2958_);
lean_ctor_set(v___x_2963_, 1, v___y_2960_);
v___x_2964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2964_, 0, v___x_2963_);
return v___x_2964_;
}
else
{
lean_object* v___x_2965_; lean_object* v_a_2966_; lean_object* v___x_2967_; 
v___x_2965_ = lean_box(0);
v_a_2966_ = lean_array_uget_borrowed(v_as_2955_, v_i_2957_);
lean_inc(v_a_2966_);
v___x_2967_ = l_LeanExport_dumpConstant(v_a_2966_, v___y_2959_, v___y_2960_);
if (lean_ptr_tag(v___x_2967_) == 0)
{
lean_object* v_a_2968_; lean_object* v_snd_2969_; size_t v___x_2970_; size_t v___x_2971_; 
v_a_2968_ = lean_ctor_get(v___x_2967_, 0);
lean_inc(v_a_2968_);
lean_dec_ref_known(v___x_2967_, 1);
v_snd_2969_ = lean_ctor_get(v_a_2968_, 1);
lean_inc(v_snd_2969_);
lean_dec(v_a_2968_);
v___x_2970_ = ((size_t)1ULL);
v___x_2971_ = lean_usize_add(v_i_2957_, v___x_2970_);
v_i_2957_ = v___x_2971_;
v_b_2958_ = v___x_2965_;
v___y_2960_ = v_snd_2969_;
goto _start;
}
else
{
return v___x_2967_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(lean_object* v_e_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_){
_start:
{
lean_object* v___x_2977_; lean_object* v___x_2978_; size_t v_sz_2979_; size_t v___x_2980_; lean_object* v___x_2981_; 
v___x_2977_ = l_Lean_Expr_getUsedConstants(v_e_2973_);
v___x_2978_ = lean_box(0);
v_sz_2979_ = lean_array_size(v___x_2977_);
v___x_2980_ = ((size_t)0ULL);
v___x_2981_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v___x_2977_, v_sz_2979_, v___x_2980_, v___x_2978_, v_a_2974_, v_a_2975_);
lean_dec_ref(v___x_2977_);
if (lean_ptr_tag(v___x_2981_) == 0)
{
lean_object* v_a_2982_; lean_object* v___x_2984_; uint8_t v_isShared_2985_; uint8_t v_isSharedCheck_2998_; 
v_a_2982_ = lean_ctor_get(v___x_2981_, 0);
v_isSharedCheck_2998_ = !lean_is_exclusive(v___x_2981_);
if (v_isSharedCheck_2998_ == 0)
{
v___x_2984_ = v___x_2981_;
v_isShared_2985_ = v_isSharedCheck_2998_;
goto v_resetjp_2983_;
}
else
{
lean_inc(v_a_2982_);
lean_dec(v___x_2981_);
v___x_2984_ = lean_box(0);
v_isShared_2985_ = v_isSharedCheck_2998_;
goto v_resetjp_2983_;
}
v_resetjp_2983_:
{
lean_object* v_snd_2986_; lean_object* v___x_2988_; uint8_t v_isShared_2989_; uint8_t v_isSharedCheck_2996_; 
v_snd_2986_ = lean_ctor_get(v_a_2982_, 1);
v_isSharedCheck_2996_ = !lean_is_exclusive(v_a_2982_);
if (v_isSharedCheck_2996_ == 0)
{
lean_object* v_unused_2997_; 
v_unused_2997_ = lean_ctor_get(v_a_2982_, 0);
lean_dec(v_unused_2997_);
v___x_2988_ = v_a_2982_;
v_isShared_2989_ = v_isSharedCheck_2996_;
goto v_resetjp_2987_;
}
else
{
lean_inc(v_snd_2986_);
lean_dec(v_a_2982_);
v___x_2988_ = lean_box(0);
v_isShared_2989_ = v_isSharedCheck_2996_;
goto v_resetjp_2987_;
}
v_resetjp_2987_:
{
lean_object* v___x_2991_; 
if (v_isShared_2989_ == 0)
{
lean_ctor_set(v___x_2988_, 0, v___x_2978_);
v___x_2991_ = v___x_2988_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v___x_2978_);
lean_ctor_set(v_reuseFailAlloc_2995_, 1, v_snd_2986_);
v___x_2991_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
lean_object* v___x_2993_; 
if (v_isShared_2985_ == 0)
{
lean_ctor_set(v___x_2984_, 0, v___x_2991_);
v___x_2993_ = v___x_2984_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___x_2991_);
v___x_2993_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
return v___x_2993_;
}
}
}
}
}
else
{
return v___x_2981_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(lean_object* v_as_2999_, size_t v_sz_3000_, size_t v_i_3001_, lean_object* v_b_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_){
_start:
{
uint8_t v___x_3006_; 
v___x_3006_ = lean_usize_dec_lt(v_i_3001_, v_sz_3000_);
if (v___x_3006_ == 0)
{
lean_object* v___x_3007_; lean_object* v___x_3008_; 
v___x_3007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3007_, 0, v_b_3002_);
lean_ctor_set(v___x_3007_, 1, v___y_3004_);
v___x_3008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3008_, 0, v___x_3007_);
return v___x_3008_;
}
else
{
lean_object* v_visitedNames_3009_; lean_object* v_visitedLevels_3010_; lean_object* v_visitedExprs_3011_; lean_object* v_visitedConstants_3012_; lean_object* v_noMDataExprs_3013_; uint8_t v_exportMData_3014_; uint8_t v_exportUnsafe_3015_; uint8_t v_ignoreMissing_3016_; lean_object* v_recursorMap_3017_; lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3036_; 
v_visitedNames_3009_ = lean_ctor_get(v___y_3004_, 0);
v_visitedLevels_3010_ = lean_ctor_get(v___y_3004_, 1);
v_visitedExprs_3011_ = lean_ctor_get(v___y_3004_, 2);
v_visitedConstants_3012_ = lean_ctor_get(v___y_3004_, 3);
v_noMDataExprs_3013_ = lean_ctor_get(v___y_3004_, 4);
v_exportMData_3014_ = lean_ctor_get_uint8(v___y_3004_, sizeof(void*)*6);
v_exportUnsafe_3015_ = lean_ctor_get_uint8(v___y_3004_, sizeof(void*)*6 + 1);
v_ignoreMissing_3016_ = lean_ctor_get_uint8(v___y_3004_, sizeof(void*)*6 + 2);
v_recursorMap_3017_ = lean_ctor_get(v___y_3004_, 5);
v_isSharedCheck_3036_ = !lean_is_exclusive(v___y_3004_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_3019_ = v___y_3004_;
v_isShared_3020_ = v_isSharedCheck_3036_;
goto v_resetjp_3018_;
}
else
{
lean_inc(v_recursorMap_3017_);
lean_inc(v_noMDataExprs_3013_);
lean_inc(v_visitedConstants_3012_);
lean_inc(v_visitedExprs_3011_);
lean_inc(v_visitedLevels_3010_);
lean_inc(v_visitedNames_3009_);
lean_dec(v___y_3004_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3036_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
lean_object* v_a_3021_; lean_object* v_toConstantVal_3022_; lean_object* v_name_3023_; lean_object* v_type_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3028_; 
v_a_3021_ = lean_array_uget_borrowed(v_as_2999_, v_i_3001_);
v_toConstantVal_3022_ = lean_ctor_get(v_a_3021_, 0);
v_name_3023_ = lean_ctor_get(v_toConstantVal_3022_, 0);
v_type_3024_ = lean_ctor_get(v_toConstantVal_3022_, 2);
v___x_3025_ = lean_box(0);
lean_inc(v_name_3023_);
v___x_3026_ = l_Lean_NameHashSet_insert(v_visitedConstants_3012_, v_name_3023_);
if (v_isShared_3020_ == 0)
{
lean_ctor_set(v___x_3019_, 3, v___x_3026_);
v___x_3028_ = v___x_3019_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_visitedNames_3009_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v_visitedLevels_3010_);
lean_ctor_set(v_reuseFailAlloc_3035_, 2, v_visitedExprs_3011_);
lean_ctor_set(v_reuseFailAlloc_3035_, 3, v___x_3026_);
lean_ctor_set(v_reuseFailAlloc_3035_, 4, v_noMDataExprs_3013_);
lean_ctor_set(v_reuseFailAlloc_3035_, 5, v_recursorMap_3017_);
lean_ctor_set_uint8(v_reuseFailAlloc_3035_, sizeof(void*)*6, v_exportMData_3014_);
lean_ctor_set_uint8(v_reuseFailAlloc_3035_, sizeof(void*)*6 + 1, v_exportUnsafe_3015_);
lean_ctor_set_uint8(v_reuseFailAlloc_3035_, sizeof(void*)*6 + 2, v_ignoreMissing_3016_);
v___x_3028_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
lean_object* v___x_3029_; 
lean_inc_ref(v_type_3024_);
v___x_3029_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3024_, v___y_3003_, v___x_3028_);
if (lean_ptr_tag(v___x_3029_) == 0)
{
lean_object* v_a_3030_; lean_object* v_snd_3031_; size_t v___x_3032_; size_t v___x_3033_; 
v_a_3030_ = lean_ctor_get(v___x_3029_, 0);
lean_inc(v_a_3030_);
lean_dec_ref_known(v___x_3029_, 1);
v_snd_3031_ = lean_ctor_get(v_a_3030_, 1);
lean_inc(v_snd_3031_);
lean_dec(v_a_3030_);
v___x_3032_ = ((size_t)1ULL);
v___x_3033_ = lean_usize_add(v_i_3001_, v___x_3032_);
v_i_3001_ = v___x_3033_;
v_b_3002_ = v___x_3025_;
v___y_3004_ = v_snd_3031_;
goto _start;
}
else
{
return v___x_3029_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(lean_object* v_as_x27_3037_, lean_object* v_b_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
if (!lean_is_scalar(v_as_x27_3037_))
{
lean_object* v_head_3044_; lean_object* v_tail_3045_; lean_object* v_rhs_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; 
v_head_3044_ = lean_ctor_get(v_as_x27_3037_, 0);
v_tail_3045_ = lean_ctor_get(v_as_x27_3037_, 1);
v_rhs_3046_ = lean_ctor_get(v_head_3044_, 2);
v___x_3047_ = lean_box(0);
lean_inc_ref(v_rhs_3046_);
v___x_3048_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_rhs_3046_, v___y_3039_, v___y_3040_);
if (lean_ptr_tag(v___x_3048_) == 0)
{
lean_object* v_a_3049_; lean_object* v_snd_3050_; 
v_a_3049_ = lean_ctor_get(v___x_3048_, 0);
lean_inc(v_a_3049_);
lean_dec_ref_known(v___x_3048_, 1);
v_snd_3050_ = lean_ctor_get(v_a_3049_, 1);
lean_inc(v_snd_3050_);
lean_dec(v_a_3049_);
v_as_x27_3037_ = v_tail_3045_;
v_b_3038_ = v___x_3047_;
v___y_3040_ = v_snd_3050_;
goto _start;
}
else
{
return v___x_3048_;
}
}
else
{
lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3042_, 0, v_b_3038_);
lean_ctor_set(v___x_3042_, 1, v___y_3040_);
v___x_3043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3043_, 0, v___x_3042_);
return v___x_3043_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(lean_object* v_as_3052_, size_t v_sz_3053_, size_t v_i_3054_, lean_object* v_b_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_){
_start:
{
uint8_t v___x_3059_; 
v___x_3059_ = lean_usize_dec_lt(v_i_3054_, v_sz_3053_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3060_, 0, v_b_3055_);
lean_ctor_set(v___x_3060_, 1, v___y_3057_);
v___x_3061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3061_, 0, v___x_3060_);
return v___x_3061_;
}
else
{
lean_object* v_a_3062_; lean_object* v_rules_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; 
v_a_3062_ = lean_array_uget_borrowed(v_as_3052_, v_i_3054_);
v_rules_3063_ = lean_ctor_get(v_a_3062_, 6);
v___x_3064_ = lean_box(0);
v___x_3065_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_rules_3063_, v___x_3064_, v___y_3056_, v___y_3057_);
if (lean_ptr_tag(v___x_3065_) == 0)
{
lean_object* v_a_3066_; lean_object* v_snd_3067_; size_t v___x_3068_; size_t v___x_3069_; 
v_a_3066_ = lean_ctor_get(v___x_3065_, 0);
lean_inc(v_a_3066_);
lean_dec_ref_known(v___x_3065_, 1);
v_snd_3067_ = lean_ctor_get(v_a_3066_, 1);
lean_inc(v_snd_3067_);
lean_dec(v_a_3066_);
v___x_3068_ = ((size_t)1ULL);
v___x_3069_ = lean_usize_add(v_i_3054_, v___x_3068_);
v_i_3054_ = v___x_3069_;
v_b_3055_ = v___x_3064_;
v___y_3057_ = v_snd_3067_;
goto _start;
}
else
{
return v___x_3065_;
}
}
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__0(void){
_start:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
v___x_3071_ = lean_box(0);
v___x_3072_ = lean_unsigned_to_nat(16u);
v___x_3073_ = lean_mk_array(v___x_3072_, v___x_3071_);
return v___x_3073_;
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__1(void){
_start:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; 
v___x_3074_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__0, &l_LeanExport_dumpExpr___closed__0_once, _init_l_LeanExport_dumpExpr___closed__0);
v___x_3075_ = lean_unsigned_to_nat(0u);
v___x_3076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3076_, 0, v___x_3075_);
lean_ctor_set(v___x_3076_, 1, v___x_3074_);
return v___x_3076_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(lean_object* v_a_3080_, lean_object* v_a_3081_){
_start:
{
lean_object* v_visitedConstants_3087_; lean_object* v_nat_3088_; uint8_t v___x_3089_; 
v_visitedConstants_3087_ = lean_ctor_get(v_a_3081_, 3);
v_nat_3088_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1));
v___x_3089_ = l_Lean_NameHashSet_contains(v_visitedConstants_3087_, v_nat_3088_);
if (v___x_3089_ == 0)
{
lean_object* v_env_3090_; lean_object* v___x_3091_; 
v_env_3090_ = lean_ctor_get(v_a_3080_, 0);
v___x_3091_ = l_Lean_Environment_find_x3f(v_env_3090_, v_nat_3088_, v___x_3089_);
if (!lean_is_scalar(v___x_3091_))
{
lean_object* v___x_3092_; 
lean_dec_ref_known(v___x_3091_, 1);
v___x_3092_ = l_LeanExport_dumpConstant(v_nat_3088_, v_a_3080_, v_a_3081_);
return v___x_3092_;
}
else
{
goto v___jp_3083_;
}
}
else
{
goto v___jp_3083_;
}
v___jp_3083_:
{
lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; 
v___x_3084_ = lean_box(0);
v___x_3085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3085_, 0, v___x_3084_);
lean_ctor_set(v___x_3085_, 1, v_a_3081_);
v___x_3086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3086_, 0, v___x_3085_);
return v___x_3086_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(lean_object* v_a_3113_, lean_object* v_a_3114_){
_start:
{
lean_object* v___x_3116_; lean_object* v___x_3117_; 
v___x_3116_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__8));
v___x_3117_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_3116_, v_a_3113_, v_a_3114_);
if (lean_ptr_tag(v___x_3117_) == 0)
{
lean_object* v_a_3118_; lean_object* v_snd_3119_; lean_object* v___x_3120_; 
v_a_3118_ = lean_ctor_get(v___x_3117_, 0);
lean_inc(v_a_3118_);
lean_dec_ref_known(v___x_3117_, 1);
v_snd_3119_ = lean_ctor_get(v_a_3118_, 1);
lean_inc(v_snd_3119_);
lean_dec(v_a_3118_);
v___x_3120_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_3113_, v_snd_3119_);
return v___x_3120_;
}
else
{
return v___x_3117_;
}
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__1(void){
_start:
{
lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3122_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_3123_ = lean_unsigned_to_nat(19u);
v___x_3124_ = lean_unsigned_to_nat(211u);
v___x_3125_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_3126_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3127_ = l_mkPanicMessageWithDecl(v___x_3126_, v___x_3125_, v___x_3124_, v___x_3123_, v___x_3122_);
return v___x_3127_;
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__3(void){
_start:
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v___x_3129_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__2));
v___x_3130_ = lean_unsigned_to_nat(29u);
v___x_3131_ = lean_unsigned_to_nat(210u);
v___x_3132_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_3133_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3134_ = l_mkPanicMessageWithDecl(v___x_3133_, v___x_3132_, v___x_3131_, v___x_3130_, v___x_3129_);
return v___x_3134_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux(lean_object* v_e_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_){
_start:
{
lean_object* v___y_3140_; lean_object* v_visitedNames_3141_; lean_object* v_visitedLevels_3142_; lean_object* v_visitedExprs_3143_; lean_object* v_visitedConstants_3144_; lean_object* v_noMDataExprs_3145_; uint8_t v_exportMData_3146_; uint8_t v_exportUnsafe_3147_; uint8_t v_ignoreMissing_3148_; lean_object* v_recursorMap_3149_; lean_object* v_fst_3155_; lean_object* v_visitedNames_3156_; lean_object* v_visitedLevels_3157_; lean_object* v_visitedExprs_3158_; lean_object* v_visitedConstants_3159_; lean_object* v_noMDataExprs_3160_; uint8_t v_exportMData_3161_; uint8_t v_exportUnsafe_3162_; uint8_t v_ignoreMissing_3163_; lean_object* v_recursorMap_3164_; lean_object* v_fst_3184_; lean_object* v_snd_3185_; lean_object* v___y_3196_; 
if (lean_ptr_tag(v_e_3135_) == 10)
{
lean_object* v_data_3208_; lean_object* v_expr_3209_; lean_object* v_visitedExprs_3210_; lean_object* v___x_3211_; 
v_data_3208_ = lean_ctor_get(v_e_3135_, 0);
v_expr_3209_ = lean_ctor_get(v_e_3135_, 1);
v_visitedExprs_3210_ = lean_ctor_get(v_a_3137_, 2);
v___x_3211_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3210_, v_e_3135_);
if (lean_obj_tag(v___x_3211_) == 1)
{
lean_object* v_val_3212_; lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3220_; 
lean_dec_ref_known(v_e_3135_, 2);
v_val_3212_ = lean_ctor_get(v___x_3211_, 0);
v_isSharedCheck_3220_ = !lean_is_exclusive(v___x_3211_);
if (v_isSharedCheck_3220_ == 0)
{
v___x_3214_ = v___x_3211_;
v_isShared_3215_ = v_isSharedCheck_3220_;
goto v_resetjp_3213_;
}
else
{
lean_inc(v_val_3212_);
lean_dec(v___x_3211_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3220_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3216_; lean_object* v___x_3218_; 
v___x_3216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3216_, 0, v_val_3212_);
lean_ctor_set(v___x_3216_, 1, v_a_3137_);
if (v_isShared_3215_ == 0)
{
lean_ctor_set_tag(v___x_3214_, 0);
lean_ctor_set(v___x_3214_, 0, v___x_3216_);
v___x_3218_ = v___x_3214_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___x_3216_);
v___x_3218_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
return v___x_3218_;
}
}
}
else
{
lean_object* v___x_3221_; 
lean_dec(v___x_3211_);
lean_inc_ref(v_expr_3209_);
v___x_3221_ = l_LeanExport_dumpExprAux(v_expr_3209_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3221_) == 0)
{
lean_object* v_a_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3287_; 
v_a_3222_ = lean_ctor_get(v___x_3221_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v___x_3221_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3224_ = v___x_3221_;
v_isShared_3225_ = v_isSharedCheck_3287_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_a_3222_);
lean_dec(v___x_3221_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3287_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v_snd_3226_; lean_object* v_visitedExprs_3227_; lean_object* v_fst_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3285_; 
v_snd_3226_ = lean_ctor_get(v_a_3222_, 1);
lean_inc(v_snd_3226_);
v_visitedExprs_3227_ = lean_ctor_get(v_snd_3226_, 2);
lean_inc_ref(v_visitedExprs_3227_);
v_fst_3228_ = lean_ctor_get(v_a_3222_, 0);
v_isSharedCheck_3285_ = !lean_is_exclusive(v_a_3222_);
if (v_isSharedCheck_3285_ == 0)
{
lean_object* v_unused_3286_; 
v_unused_3286_ = lean_ctor_get(v_a_3222_, 1);
lean_dec(v_unused_3286_);
v___x_3230_ = v_a_3222_;
v_isShared_3231_ = v_isSharedCheck_3285_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_fst_3228_);
lean_dec(v_a_3222_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3285_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v_visitedNames_3232_; lean_object* v_visitedLevels_3233_; lean_object* v_visitedConstants_3234_; lean_object* v_noMDataExprs_3235_; uint8_t v_exportMData_3236_; uint8_t v_exportUnsafe_3237_; uint8_t v_ignoreMissing_3238_; lean_object* v_recursorMap_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3283_; 
v_visitedNames_3232_ = lean_ctor_get(v_snd_3226_, 0);
v_visitedLevels_3233_ = lean_ctor_get(v_snd_3226_, 1);
v_visitedConstants_3234_ = lean_ctor_get(v_snd_3226_, 3);
v_noMDataExprs_3235_ = lean_ctor_get(v_snd_3226_, 4);
v_exportMData_3236_ = lean_ctor_get_uint8(v_snd_3226_, sizeof(void*)*6);
v_exportUnsafe_3237_ = lean_ctor_get_uint8(v_snd_3226_, sizeof(void*)*6 + 1);
v_ignoreMissing_3238_ = lean_ctor_get_uint8(v_snd_3226_, sizeof(void*)*6 + 2);
v_recursorMap_3239_ = lean_ctor_get(v_snd_3226_, 5);
v_isSharedCheck_3283_ = !lean_is_exclusive(v_snd_3226_);
if (v_isSharedCheck_3283_ == 0)
{
lean_object* v_unused_3284_; 
v_unused_3284_ = lean_ctor_get(v_snd_3226_, 2);
lean_dec(v_unused_3284_);
v___x_3241_ = v_snd_3226_;
v_isShared_3242_ = v_isSharedCheck_3283_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_recursorMap_3239_);
lean_inc(v_noMDataExprs_3235_);
lean_inc(v_visitedConstants_3234_);
lean_inc(v_visitedLevels_3233_);
lean_inc(v_visitedNames_3232_);
lean_dec(v_snd_3226_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3283_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v_size_3243_; lean_object* v_visitedNames_3245_; lean_object* v_visitedLevels_3246_; lean_object* v_visitedExprs_3247_; lean_object* v_visitedConstants_3248_; lean_object* v_noMDataExprs_3249_; uint8_t v_exportMData_3250_; uint8_t v_exportUnsafe_3251_; uint8_t v_ignoreMissing_3252_; lean_object* v_recursorMap_3253_; lean_object* v_out_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; uint8_t v___x_3273_; 
v_size_3243_ = lean_ctor_get(v_visitedExprs_3227_, 0);
lean_inc(v_size_3243_);
v_out_3264_ = lean_ctor_get(v_a_3136_, 1);
lean_inc(v_data_3208_);
v___x_3265_ = l___private_LeanExport_Basic_0__Lean_KVMap_toJson(v_data_3208_);
v___x_3266_ = l_Lean_Json_compress(v___x_3265_);
v___x_3267_ = lean_st_ref_take(v_out_3264_);
v___x_3268_ = l_LeanExport_Scan_writeMdataLine(v_size_3243_, v___x_3266_, v_fst_3228_, v___x_3267_);
lean_dec(v_fst_3228_);
lean_dec_ref(v___x_3266_);
v___x_3269_ = lean_st_ref_put(v_out_3264_, v___x_3268_);
v___x_3270_ = lean_st_ref_get(v_out_3264_);
v___x_3271_ = lean_unsigned_to_nat(1048576u);
v___x_3272_ = lean_byte_array_size(v___x_3270_);
lean_dec(v___x_3270_);
v___x_3273_ = lean_nat_dec_le(v___x_3271_, v___x_3272_);
if (v___x_3273_ == 0)
{
v_visitedNames_3245_ = v_visitedNames_3232_;
v_visitedLevels_3246_ = v_visitedLevels_3233_;
v_visitedExprs_3247_ = v_visitedExprs_3227_;
v_visitedConstants_3248_ = v_visitedConstants_3234_;
v_noMDataExprs_3249_ = v_noMDataExprs_3235_;
v_exportMData_3250_ = v_exportMData_3236_;
v_exportUnsafe_3251_ = v_exportUnsafe_3237_;
v_ignoreMissing_3252_ = v_ignoreMissing_3238_;
v_recursorMap_3253_ = v_recursorMap_3239_;
goto v___jp_3244_;
}
else
{
lean_object* v___x_3274_; 
v___x_3274_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_3264_);
if (lean_ptr_tag(v___x_3274_) == 0)
{
lean_dec_ref_known(v___x_3274_, 1);
v_visitedNames_3245_ = v_visitedNames_3232_;
v_visitedLevels_3246_ = v_visitedLevels_3233_;
v_visitedExprs_3247_ = v_visitedExprs_3227_;
v_visitedConstants_3248_ = v_visitedConstants_3234_;
v_noMDataExprs_3249_ = v_noMDataExprs_3235_;
v_exportMData_3250_ = v_exportMData_3236_;
v_exportUnsafe_3251_ = v_exportUnsafe_3237_;
v_ignoreMissing_3252_ = v_ignoreMissing_3238_;
v_recursorMap_3253_ = v_recursorMap_3239_;
goto v___jp_3244_;
}
else
{
lean_object* v_a_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3282_; 
lean_dec(v_size_3243_);
lean_del_object(v___x_3241_);
lean_dec(v_recursorMap_3239_);
lean_dec_ref(v_noMDataExprs_3235_);
lean_dec_ref(v_visitedConstants_3234_);
lean_dec_ref(v_visitedLevels_3233_);
lean_dec_ref(v_visitedNames_3232_);
lean_del_object(v___x_3230_);
lean_dec_ref(v_visitedExprs_3227_);
lean_del_object(v___x_3224_);
lean_dec_ref_known(v_e_3135_, 2);
v_a_3275_ = lean_ctor_get(v___x_3274_, 0);
v_isSharedCheck_3282_ = !lean_is_exclusive(v___x_3274_);
if (v_isSharedCheck_3282_ == 0)
{
v___x_3277_ = v___x_3274_;
v_isShared_3278_ = v_isSharedCheck_3282_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_a_3275_);
lean_dec(v___x_3274_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3282_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
lean_object* v___x_3280_; 
if (v_isShared_3278_ == 0)
{
v___x_3280_ = v___x_3277_;
goto v_reusejp_3279_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v_a_3275_);
v___x_3280_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3279_;
}
v_reusejp_3279_:
{
return v___x_3280_;
}
}
}
}
v___jp_3244_:
{
lean_object* v___x_3254_; lean_object* v___x_3256_; 
lean_inc(v_size_3243_);
v___x_3254_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_3247_, v_e_3135_, v_size_3243_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set(v___x_3241_, 5, v_recursorMap_3253_);
lean_ctor_set(v___x_3241_, 4, v_noMDataExprs_3249_);
lean_ctor_set(v___x_3241_, 3, v_visitedConstants_3248_);
lean_ctor_set(v___x_3241_, 2, v___x_3254_);
lean_ctor_set(v___x_3241_, 1, v_visitedLevels_3246_);
lean_ctor_set(v___x_3241_, 0, v_visitedNames_3245_);
v___x_3256_ = v___x_3241_;
goto v_reusejp_3255_;
}
else
{
lean_object* v_reuseFailAlloc_3263_; 
v_reuseFailAlloc_3263_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3263_, 0, v_visitedNames_3245_);
lean_ctor_set(v_reuseFailAlloc_3263_, 1, v_visitedLevels_3246_);
lean_ctor_set(v_reuseFailAlloc_3263_, 2, v___x_3254_);
lean_ctor_set(v_reuseFailAlloc_3263_, 3, v_visitedConstants_3248_);
lean_ctor_set(v_reuseFailAlloc_3263_, 4, v_noMDataExprs_3249_);
lean_ctor_set(v_reuseFailAlloc_3263_, 5, v_recursorMap_3253_);
v___x_3256_ = v_reuseFailAlloc_3263_;
goto v_reusejp_3255_;
}
v_reusejp_3255_:
{
lean_object* v___x_3258_; 
lean_ctor_set_uint8(v___x_3256_, sizeof(void*)*6, v_exportMData_3250_);
lean_ctor_set_uint8(v___x_3256_, sizeof(void*)*6 + 1, v_exportUnsafe_3251_);
lean_ctor_set_uint8(v___x_3256_, sizeof(void*)*6 + 2, v_ignoreMissing_3252_);
if (v_isShared_3231_ == 0)
{
lean_ctor_set(v___x_3230_, 1, v___x_3256_);
lean_ctor_set(v___x_3230_, 0, v_size_3243_);
v___x_3258_ = v___x_3230_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_size_3243_);
lean_ctor_set(v_reuseFailAlloc_3262_, 1, v___x_3256_);
v___x_3258_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
lean_object* v___x_3260_; 
if (v_isShared_3225_ == 0)
{
lean_ctor_set(v___x_3224_, 0, v___x_3258_);
v___x_3260_ = v___x_3224_;
goto v_reusejp_3259_;
}
else
{
lean_object* v_reuseFailAlloc_3261_; 
v_reuseFailAlloc_3261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3261_, 0, v___x_3258_);
v___x_3260_ = v_reuseFailAlloc_3261_;
goto v_reusejp_3259_;
}
v_reusejp_3259_:
{
return v___x_3260_;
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
lean_dec_ref_known(v_e_3135_, 2);
return v___x_3221_;
}
}
}
else
{
lean_object* v_visitedNames_3288_; lean_object* v_visitedLevels_3289_; lean_object* v_visitedExprs_3290_; lean_object* v_visitedConstants_3291_; lean_object* v_noMDataExprs_3292_; uint8_t v_exportMData_3293_; uint8_t v_exportUnsafe_3294_; uint8_t v_ignoreMissing_3295_; lean_object* v_recursorMap_3296_; lean_object* v___x_3297_; 
v_visitedNames_3288_ = lean_ctor_get(v_a_3137_, 0);
v_visitedLevels_3289_ = lean_ctor_get(v_a_3137_, 1);
v_visitedExprs_3290_ = lean_ctor_get(v_a_3137_, 2);
v_visitedConstants_3291_ = lean_ctor_get(v_a_3137_, 3);
v_noMDataExprs_3292_ = lean_ctor_get(v_a_3137_, 4);
v_exportMData_3293_ = lean_ctor_get_uint8(v_a_3137_, sizeof(void*)*6);
v_exportUnsafe_3294_ = lean_ctor_get_uint8(v_a_3137_, sizeof(void*)*6 + 1);
v_ignoreMissing_3295_ = lean_ctor_get_uint8(v_a_3137_, sizeof(void*)*6 + 2);
v_recursorMap_3296_ = lean_ctor_get(v_a_3137_, 5);
v___x_3297_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3290_, v_e_3135_);
if (lean_obj_tag(v___x_3297_) == 1)
{
lean_object* v_val_3298_; lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3306_; 
lean_dec_ref(v_e_3135_);
v_val_3298_ = lean_ctor_get(v___x_3297_, 0);
v_isSharedCheck_3306_ = !lean_is_exclusive(v___x_3297_);
if (v_isSharedCheck_3306_ == 0)
{
v___x_3300_ = v___x_3297_;
v_isShared_3301_ = v_isSharedCheck_3306_;
goto v_resetjp_3299_;
}
else
{
lean_inc(v_val_3298_);
lean_dec(v___x_3297_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3306_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
lean_object* v___x_3302_; lean_object* v___x_3304_; 
v___x_3302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3302_, 0, v_val_3298_);
lean_ctor_set(v___x_3302_, 1, v_a_3137_);
if (v_isShared_3301_ == 0)
{
lean_ctor_set_tag(v___x_3300_, 0);
lean_ctor_set(v___x_3300_, 0, v___x_3302_);
v___x_3304_ = v___x_3300_;
goto v_reusejp_3303_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v___x_3302_);
v___x_3304_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3303_;
}
v_reusejp_3303_:
{
return v___x_3304_;
}
}
}
else
{
lean_dec(v___x_3297_);
switch(lean_ptr_tag(v_e_3135_))
{
case 0:
{
lean_object* v_deBruijnIndex_3307_; lean_object* v___x_3308_; 
lean_inc(v_recursorMap_3296_);
lean_inc_ref(v_noMDataExprs_3292_);
lean_inc_ref(v_visitedConstants_3291_);
lean_inc_ref(v_visitedExprs_3290_);
lean_inc_ref(v_visitedLevels_3289_);
lean_inc_ref(v_visitedNames_3288_);
lean_dec_ref(v_a_3137_);
v_deBruijnIndex_3307_ = lean_ctor_get(v_e_3135_, 0);
lean_inc(v_deBruijnIndex_3307_);
v___x_3308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3308_, 0, v_deBruijnIndex_3307_);
v_fst_3155_ = v___x_3308_;
v_visitedNames_3156_ = v_visitedNames_3288_;
v_visitedLevels_3157_ = v_visitedLevels_3289_;
v_visitedExprs_3158_ = v_visitedExprs_3290_;
v_visitedConstants_3159_ = v_visitedConstants_3291_;
v_noMDataExprs_3160_ = v_noMDataExprs_3292_;
v_exportMData_3161_ = v_exportMData_3293_;
v_exportUnsafe_3162_ = v_exportUnsafe_3294_;
v_ignoreMissing_3163_ = v_ignoreMissing_3295_;
v_recursorMap_3164_ = v_recursorMap_3296_;
goto v___jp_3154_;
}
case 3:
{
lean_object* v_u_3309_; lean_object* v___x_3310_; 
v_u_3309_ = lean_ctor_get(v_e_3135_, 0);
lean_inc(v_u_3309_);
v___x_3310_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_u_3309_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3310_) == 0)
{
lean_object* v_a_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3320_; 
v_a_3311_ = lean_ctor_get(v___x_3310_, 0);
v_isSharedCheck_3320_ = !lean_is_exclusive(v___x_3310_);
if (v_isSharedCheck_3320_ == 0)
{
v___x_3313_ = v___x_3310_;
v_isShared_3314_ = v_isSharedCheck_3320_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_a_3311_);
lean_dec(v___x_3310_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3320_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v_fst_3315_; lean_object* v_snd_3316_; lean_object* v___x_3318_; 
v_fst_3315_ = lean_ctor_get(v_a_3311_, 0);
lean_inc(v_fst_3315_);
v_snd_3316_ = lean_ctor_get(v_a_3311_, 1);
lean_inc(v_snd_3316_);
lean_dec(v_a_3311_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set_tag(v___x_3313_, 1);
lean_ctor_set(v___x_3313_, 0, v_fst_3315_);
v___x_3318_ = v___x_3313_;
goto v_reusejp_3317_;
}
else
{
lean_object* v_reuseFailAlloc_3319_; 
v_reuseFailAlloc_3319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3319_, 0, v_fst_3315_);
v___x_3318_ = v_reuseFailAlloc_3319_;
goto v_reusejp_3317_;
}
v_reusejp_3317_:
{
v_fst_3184_ = v___x_3318_;
v_snd_3185_ = v_snd_3316_;
goto v___jp_3183_;
}
}
}
else
{
lean_dec_ref_known(v_e_3135_, 1);
return v___x_3310_;
}
}
case 4:
{
lean_object* v_declName_3321_; lean_object* v_us_3322_; lean_object* v___x_3323_; 
v_declName_3321_ = lean_ctor_get(v_e_3135_, 0);
v_us_3322_ = lean_ctor_get(v_e_3135_, 1);
lean_inc(v_declName_3321_);
v___x_3323_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3321_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3323_) == 0)
{
lean_object* v_a_3324_; lean_object* v_fst_3325_; lean_object* v_snd_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; 
v_a_3324_ = lean_ctor_get(v___x_3323_, 0);
lean_inc(v_a_3324_);
lean_dec_ref_known(v___x_3323_, 1);
v_fst_3325_ = lean_ctor_get(v_a_3324_, 0);
lean_inc(v_fst_3325_);
v_snd_3326_ = lean_ctor_get(v_a_3324_, 1);
lean_inc(v_snd_3326_);
lean_dec(v_a_3324_);
v___x_3327_ = lean_box(0);
lean_inc(v_us_3322_);
v___x_3328_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_us_3322_, v___x_3327_, v_a_3136_, v_snd_3326_);
if (lean_ptr_tag(v___x_3328_) == 0)
{
lean_object* v_a_3329_; lean_object* v_fst_3330_; lean_object* v_snd_3331_; lean_object* v___x_3333_; uint8_t v_isShared_3334_; uint8_t v_isSharedCheck_3338_; 
v_a_3329_ = lean_ctor_get(v___x_3328_, 0);
lean_inc(v_a_3329_);
lean_dec_ref_known(v___x_3328_, 1);
v_fst_3330_ = lean_ctor_get(v_a_3329_, 0);
v_snd_3331_ = lean_ctor_get(v_a_3329_, 1);
v_isSharedCheck_3338_ = !lean_is_exclusive(v_a_3329_);
if (v_isSharedCheck_3338_ == 0)
{
v___x_3333_ = v_a_3329_;
v_isShared_3334_ = v_isSharedCheck_3338_;
goto v_resetjp_3332_;
}
else
{
lean_inc(v_snd_3331_);
lean_inc(v_fst_3330_);
lean_dec(v_a_3329_);
v___x_3333_ = lean_box(0);
v_isShared_3334_ = v_isSharedCheck_3338_;
goto v_resetjp_3332_;
}
v_resetjp_3332_:
{
lean_object* v___x_3336_; 
if (v_isShared_3334_ == 0)
{
lean_ctor_set_tag(v___x_3333_, 2);
lean_ctor_set(v___x_3333_, 1, v_fst_3330_);
lean_ctor_set(v___x_3333_, 0, v_fst_3325_);
v___x_3336_ = v___x_3333_;
goto v_reusejp_3335_;
}
else
{
lean_object* v_reuseFailAlloc_3337_; 
v_reuseFailAlloc_3337_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3337_, 0, v_fst_3325_);
lean_ctor_set(v_reuseFailAlloc_3337_, 1, v_fst_3330_);
v___x_3336_ = v_reuseFailAlloc_3337_;
goto v_reusejp_3335_;
}
v_reusejp_3335_:
{
v_fst_3184_ = v___x_3336_;
v_snd_3185_ = v_snd_3331_;
goto v___jp_3183_;
}
}
}
else
{
lean_object* v_a_3339_; lean_object* v___x_3341_; uint8_t v_isShared_3342_; uint8_t v_isSharedCheck_3346_; 
lean_dec(v_fst_3325_);
lean_dec_ref_known(v_e_3135_, 2);
v_a_3339_ = lean_ctor_get(v___x_3328_, 0);
v_isSharedCheck_3346_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3346_ == 0)
{
v___x_3341_ = v___x_3328_;
v_isShared_3342_ = v_isSharedCheck_3346_;
goto v_resetjp_3340_;
}
else
{
lean_inc(v_a_3339_);
lean_dec(v___x_3328_);
v___x_3341_ = lean_box(0);
v_isShared_3342_ = v_isSharedCheck_3346_;
goto v_resetjp_3340_;
}
v_resetjp_3340_:
{
lean_object* v___x_3344_; 
if (v_isShared_3342_ == 0)
{
v___x_3344_ = v___x_3341_;
goto v_reusejp_3343_;
}
else
{
lean_object* v_reuseFailAlloc_3345_; 
v_reuseFailAlloc_3345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3345_, 0, v_a_3339_);
v___x_3344_ = v_reuseFailAlloc_3345_;
goto v_reusejp_3343_;
}
v_reusejp_3343_:
{
return v___x_3344_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3135_, 2);
return v___x_3323_;
}
}
case 5:
{
lean_object* v_fn_3347_; lean_object* v_arg_3348_; lean_object* v___x_3349_; 
v_fn_3347_ = lean_ctor_get(v_e_3135_, 0);
v_arg_3348_ = lean_ctor_get(v_e_3135_, 1);
lean_inc_ref(v_fn_3347_);
v___x_3349_ = l_LeanExport_dumpExprAux(v_fn_3347_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3349_) == 0)
{
lean_object* v_a_3350_; lean_object* v_fst_3351_; lean_object* v_snd_3352_; lean_object* v___x_3353_; 
v_a_3350_ = lean_ctor_get(v___x_3349_, 0);
lean_inc(v_a_3350_);
lean_dec_ref_known(v___x_3349_, 1);
v_fst_3351_ = lean_ctor_get(v_a_3350_, 0);
lean_inc(v_fst_3351_);
v_snd_3352_ = lean_ctor_get(v_a_3350_, 1);
lean_inc(v_snd_3352_);
lean_dec(v_a_3350_);
lean_inc_ref(v_arg_3348_);
v___x_3353_ = l_LeanExport_dumpExprAux(v_arg_3348_, v_a_3136_, v_snd_3352_);
if (lean_ptr_tag(v___x_3353_) == 0)
{
lean_object* v_a_3354_; lean_object* v_fst_3355_; lean_object* v_snd_3356_; lean_object* v___x_3358_; uint8_t v_isShared_3359_; uint8_t v_isSharedCheck_3363_; 
v_a_3354_ = lean_ctor_get(v___x_3353_, 0);
lean_inc(v_a_3354_);
lean_dec_ref_known(v___x_3353_, 1);
v_fst_3355_ = lean_ctor_get(v_a_3354_, 0);
v_snd_3356_ = lean_ctor_get(v_a_3354_, 1);
v_isSharedCheck_3363_ = !lean_is_exclusive(v_a_3354_);
if (v_isSharedCheck_3363_ == 0)
{
v___x_3358_ = v_a_3354_;
v_isShared_3359_ = v_isSharedCheck_3363_;
goto v_resetjp_3357_;
}
else
{
lean_inc(v_snd_3356_);
lean_inc(v_fst_3355_);
lean_dec(v_a_3354_);
v___x_3358_ = lean_box(0);
v_isShared_3359_ = v_isSharedCheck_3363_;
goto v_resetjp_3357_;
}
v_resetjp_3357_:
{
lean_object* v___x_3361_; 
if (v_isShared_3359_ == 0)
{
lean_ctor_set_tag(v___x_3358_, 3);
lean_ctor_set(v___x_3358_, 1, v_fst_3355_);
lean_ctor_set(v___x_3358_, 0, v_fst_3351_);
v___x_3361_ = v___x_3358_;
goto v_reusejp_3360_;
}
else
{
lean_object* v_reuseFailAlloc_3362_; 
v_reuseFailAlloc_3362_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3362_, 0, v_fst_3351_);
lean_ctor_set(v_reuseFailAlloc_3362_, 1, v_fst_3355_);
v___x_3361_ = v_reuseFailAlloc_3362_;
goto v_reusejp_3360_;
}
v_reusejp_3360_:
{
v_fst_3184_ = v___x_3361_;
v_snd_3185_ = v_snd_3356_;
goto v___jp_3183_;
}
}
}
else
{
lean_dec(v_fst_3351_);
lean_dec_ref_known(v_e_3135_, 2);
return v___x_3353_;
}
}
else
{
lean_dec_ref_known(v_e_3135_, 2);
return v___x_3349_;
}
}
case 6:
{
lean_object* v_binderName_3364_; lean_object* v_binderType_3365_; lean_object* v_body_3366_; uint8_t v_binderInfo_3367_; lean_object* v___x_3368_; 
v_binderName_3364_ = lean_ctor_get(v_e_3135_, 0);
v_binderType_3365_ = lean_ctor_get(v_e_3135_, 1);
v_body_3366_ = lean_ctor_get(v_e_3135_, 2);
v_binderInfo_3367_ = lean_ctor_get_uint8(v_e_3135_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3364_);
v___x_3368_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3364_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3368_) == 0)
{
lean_object* v_a_3369_; lean_object* v_fst_3370_; lean_object* v_snd_3371_; lean_object* v___x_3372_; 
v_a_3369_ = lean_ctor_get(v___x_3368_, 0);
lean_inc(v_a_3369_);
lean_dec_ref_known(v___x_3368_, 1);
v_fst_3370_ = lean_ctor_get(v_a_3369_, 0);
lean_inc(v_fst_3370_);
v_snd_3371_ = lean_ctor_get(v_a_3369_, 1);
lean_inc(v_snd_3371_);
lean_dec(v_a_3369_);
lean_inc_ref(v_binderType_3365_);
v___x_3372_ = l_LeanExport_dumpExprAux(v_binderType_3365_, v_a_3136_, v_snd_3371_);
if (lean_ptr_tag(v___x_3372_) == 0)
{
lean_object* v_a_3373_; lean_object* v_fst_3374_; lean_object* v_snd_3375_; lean_object* v___x_3376_; 
v_a_3373_ = lean_ctor_get(v___x_3372_, 0);
lean_inc(v_a_3373_);
lean_dec_ref_known(v___x_3372_, 1);
v_fst_3374_ = lean_ctor_get(v_a_3373_, 0);
lean_inc(v_fst_3374_);
v_snd_3375_ = lean_ctor_get(v_a_3373_, 1);
lean_inc(v_snd_3375_);
lean_dec(v_a_3373_);
lean_inc_ref(v_body_3366_);
v___x_3376_ = l_LeanExport_dumpExprAux(v_body_3366_, v_a_3136_, v_snd_3375_);
if (lean_ptr_tag(v___x_3376_) == 0)
{
lean_object* v_a_3377_; lean_object* v_fst_3378_; lean_object* v_snd_3379_; uint8_t v___x_3380_; lean_object* v___x_3381_; 
v_a_3377_ = lean_ctor_get(v___x_3376_, 0);
lean_inc(v_a_3377_);
lean_dec_ref_known(v___x_3376_, 1);
v_fst_3378_ = lean_ctor_get(v_a_3377_, 0);
lean_inc(v_fst_3378_);
v_snd_3379_ = lean_ctor_get(v_a_3377_, 1);
lean_inc(v_snd_3379_);
lean_dec(v_a_3377_);
v___x_3380_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3367_);
v___x_3381_ = lean_alloc_ctor(4, 3, 1);
lean_ctor_set(v___x_3381_, 0, v_fst_3370_);
lean_ctor_set(v___x_3381_, 1, v_fst_3374_);
lean_ctor_set(v___x_3381_, 2, v_fst_3378_);
lean_ctor_set_uint8(v___x_3381_, sizeof(void*)*3, v___x_3380_);
v_fst_3184_ = v___x_3381_;
v_snd_3185_ = v_snd_3379_;
goto v___jp_3183_;
}
else
{
lean_dec(v_fst_3374_);
lean_dec(v_fst_3370_);
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3376_;
}
}
else
{
lean_dec(v_fst_3370_);
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3372_;
}
}
else
{
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3368_;
}
}
case 7:
{
lean_object* v_binderName_3382_; lean_object* v_binderType_3383_; lean_object* v_body_3384_; uint8_t v_binderInfo_3385_; lean_object* v___x_3386_; 
v_binderName_3382_ = lean_ctor_get(v_e_3135_, 0);
v_binderType_3383_ = lean_ctor_get(v_e_3135_, 1);
v_body_3384_ = lean_ctor_get(v_e_3135_, 2);
v_binderInfo_3385_ = lean_ctor_get_uint8(v_e_3135_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3382_);
v___x_3386_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3382_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3386_) == 0)
{
lean_object* v_a_3387_; lean_object* v_fst_3388_; lean_object* v_snd_3389_; lean_object* v___x_3390_; 
v_a_3387_ = lean_ctor_get(v___x_3386_, 0);
lean_inc(v_a_3387_);
lean_dec_ref_known(v___x_3386_, 1);
v_fst_3388_ = lean_ctor_get(v_a_3387_, 0);
lean_inc(v_fst_3388_);
v_snd_3389_ = lean_ctor_get(v_a_3387_, 1);
lean_inc(v_snd_3389_);
lean_dec(v_a_3387_);
lean_inc_ref(v_binderType_3383_);
v___x_3390_ = l_LeanExport_dumpExprAux(v_binderType_3383_, v_a_3136_, v_snd_3389_);
if (lean_ptr_tag(v___x_3390_) == 0)
{
lean_object* v_a_3391_; lean_object* v_fst_3392_; lean_object* v_snd_3393_; lean_object* v___x_3394_; 
v_a_3391_ = lean_ctor_get(v___x_3390_, 0);
lean_inc(v_a_3391_);
lean_dec_ref_known(v___x_3390_, 1);
v_fst_3392_ = lean_ctor_get(v_a_3391_, 0);
lean_inc(v_fst_3392_);
v_snd_3393_ = lean_ctor_get(v_a_3391_, 1);
lean_inc(v_snd_3393_);
lean_dec(v_a_3391_);
lean_inc_ref(v_body_3384_);
v___x_3394_ = l_LeanExport_dumpExprAux(v_body_3384_, v_a_3136_, v_snd_3393_);
if (lean_ptr_tag(v___x_3394_) == 0)
{
lean_object* v_a_3395_; lean_object* v_fst_3396_; lean_object* v_snd_3397_; uint8_t v___x_3398_; lean_object* v___x_3399_; 
v_a_3395_ = lean_ctor_get(v___x_3394_, 0);
lean_inc(v_a_3395_);
lean_dec_ref_known(v___x_3394_, 1);
v_fst_3396_ = lean_ctor_get(v_a_3395_, 0);
lean_inc(v_fst_3396_);
v_snd_3397_ = lean_ctor_get(v_a_3395_, 1);
lean_inc(v_snd_3397_);
lean_dec(v_a_3395_);
v___x_3398_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3385_);
v___x_3399_ = lean_alloc_ctor(5, 3, 1);
lean_ctor_set(v___x_3399_, 0, v_fst_3388_);
lean_ctor_set(v___x_3399_, 1, v_fst_3392_);
lean_ctor_set(v___x_3399_, 2, v_fst_3396_);
lean_ctor_set_uint8(v___x_3399_, sizeof(void*)*3, v___x_3398_);
v_fst_3184_ = v___x_3399_;
v_snd_3185_ = v_snd_3397_;
goto v___jp_3183_;
}
else
{
lean_dec(v_fst_3392_);
lean_dec(v_fst_3388_);
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3394_;
}
}
else
{
lean_dec(v_fst_3388_);
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3390_;
}
}
else
{
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3386_;
}
}
case 8:
{
lean_object* v_declName_3400_; lean_object* v_type_3401_; lean_object* v_value_3402_; lean_object* v_body_3403_; uint8_t v_nondep_3404_; lean_object* v___x_3405_; 
v_declName_3400_ = lean_ctor_get(v_e_3135_, 0);
v_type_3401_ = lean_ctor_get(v_e_3135_, 1);
v_value_3402_ = lean_ctor_get(v_e_3135_, 2);
v_body_3403_ = lean_ctor_get(v_e_3135_, 3);
v_nondep_3404_ = lean_ctor_get_uint8(v_e_3135_, sizeof(void*)*4 + 8);
lean_inc(v_declName_3400_);
v___x_3405_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3400_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3405_) == 0)
{
lean_object* v_a_3406_; lean_object* v_fst_3407_; lean_object* v_snd_3408_; lean_object* v___x_3409_; 
v_a_3406_ = lean_ctor_get(v___x_3405_, 0);
lean_inc(v_a_3406_);
lean_dec_ref_known(v___x_3405_, 1);
v_fst_3407_ = lean_ctor_get(v_a_3406_, 0);
lean_inc(v_fst_3407_);
v_snd_3408_ = lean_ctor_get(v_a_3406_, 1);
lean_inc(v_snd_3408_);
lean_dec(v_a_3406_);
lean_inc_ref(v_type_3401_);
v___x_3409_ = l_LeanExport_dumpExprAux(v_type_3401_, v_a_3136_, v_snd_3408_);
if (lean_ptr_tag(v___x_3409_) == 0)
{
lean_object* v_a_3410_; lean_object* v_fst_3411_; lean_object* v_snd_3412_; lean_object* v___x_3413_; 
v_a_3410_ = lean_ctor_get(v___x_3409_, 0);
lean_inc(v_a_3410_);
lean_dec_ref_known(v___x_3409_, 1);
v_fst_3411_ = lean_ctor_get(v_a_3410_, 0);
lean_inc(v_fst_3411_);
v_snd_3412_ = lean_ctor_get(v_a_3410_, 1);
lean_inc(v_snd_3412_);
lean_dec(v_a_3410_);
lean_inc_ref(v_value_3402_);
v___x_3413_ = l_LeanExport_dumpExprAux(v_value_3402_, v_a_3136_, v_snd_3412_);
if (lean_ptr_tag(v___x_3413_) == 0)
{
lean_object* v_a_3414_; lean_object* v_fst_3415_; lean_object* v_snd_3416_; lean_object* v___x_3417_; 
v_a_3414_ = lean_ctor_get(v___x_3413_, 0);
lean_inc(v_a_3414_);
lean_dec_ref_known(v___x_3413_, 1);
v_fst_3415_ = lean_ctor_get(v_a_3414_, 0);
lean_inc(v_fst_3415_);
v_snd_3416_ = lean_ctor_get(v_a_3414_, 1);
lean_inc(v_snd_3416_);
lean_dec(v_a_3414_);
lean_inc_ref(v_body_3403_);
v___x_3417_ = l_LeanExport_dumpExprAux(v_body_3403_, v_a_3136_, v_snd_3416_);
if (lean_ptr_tag(v___x_3417_) == 0)
{
lean_object* v_a_3418_; lean_object* v_fst_3419_; lean_object* v_snd_3420_; lean_object* v___x_3421_; 
v_a_3418_ = lean_ctor_get(v___x_3417_, 0);
lean_inc(v_a_3418_);
lean_dec_ref_known(v___x_3417_, 1);
v_fst_3419_ = lean_ctor_get(v_a_3418_, 0);
lean_inc(v_fst_3419_);
v_snd_3420_ = lean_ctor_get(v_a_3418_, 1);
lean_inc(v_snd_3420_);
lean_dec(v_a_3418_);
v___x_3421_ = lean_alloc_ctor(6, 4, 1);
lean_ctor_set(v___x_3421_, 0, v_fst_3407_);
lean_ctor_set(v___x_3421_, 1, v_fst_3411_);
lean_ctor_set(v___x_3421_, 2, v_fst_3415_);
lean_ctor_set(v___x_3421_, 3, v_fst_3419_);
lean_ctor_set_uint8(v___x_3421_, sizeof(void*)*4, v_nondep_3404_);
v_fst_3184_ = v___x_3421_;
v_snd_3185_ = v_snd_3420_;
goto v___jp_3183_;
}
else
{
lean_dec(v_fst_3415_);
lean_dec(v_fst_3411_);
lean_dec(v_fst_3407_);
lean_dec_ref_known(v_e_3135_, 4);
return v___x_3417_;
}
}
else
{
lean_dec(v_fst_3411_);
lean_dec(v_fst_3407_);
lean_dec_ref_known(v_e_3135_, 4);
return v___x_3413_;
}
}
else
{
lean_dec(v_fst_3407_);
lean_dec_ref_known(v_e_3135_, 4);
return v___x_3409_;
}
}
else
{
lean_dec_ref_known(v_e_3135_, 4);
return v___x_3405_;
}
}
case 9:
{
lean_object* v_a_3422_; 
v_a_3422_ = lean_ctor_get(v_e_3135_, 0);
lean_inc_ref(v_a_3422_);
switch(lean_ptr_tag(v_a_3422_))
{
case 0:
{
lean_object* v_val_3423_; lean_object* v___x_3425_; uint8_t v_isShared_3426_; uint8_t v_isSharedCheck_3441_; 
v_val_3423_ = lean_ctor_get(v_a_3422_, 0);
v_isSharedCheck_3441_ = !lean_is_exclusive(v_a_3422_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3425_ = v_a_3422_;
v_isShared_3426_ = v_isSharedCheck_3441_;
goto v_resetjp_3424_;
}
else
{
lean_inc(v_val_3423_);
lean_dec(v_a_3422_);
v___x_3425_ = lean_box(0);
v_isShared_3426_ = v_isSharedCheck_3441_;
goto v_resetjp_3424_;
}
v_resetjp_3424_:
{
lean_object* v___x_3427_; 
v___x_3427_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3427_) == 0)
{
lean_object* v_a_3428_; lean_object* v_snd_3429_; lean_object* v___x_3431_; 
v_a_3428_ = lean_ctor_get(v___x_3427_, 0);
lean_inc(v_a_3428_);
lean_dec_ref_known(v___x_3427_, 1);
v_snd_3429_ = lean_ctor_get(v_a_3428_, 1);
lean_inc(v_snd_3429_);
lean_dec(v_a_3428_);
if (v_isShared_3426_ == 0)
{
lean_ctor_set_tag(v___x_3425_, 8);
v___x_3431_ = v___x_3425_;
goto v_reusejp_3430_;
}
else
{
lean_object* v_reuseFailAlloc_3432_; 
v_reuseFailAlloc_3432_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3432_, 0, v_val_3423_);
v___x_3431_ = v_reuseFailAlloc_3432_;
goto v_reusejp_3430_;
}
v_reusejp_3430_:
{
v_fst_3184_ = v___x_3431_;
v_snd_3185_ = v_snd_3429_;
goto v___jp_3183_;
}
}
else
{
lean_object* v_a_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3440_; 
lean_del_object(v___x_3425_);
lean_dec(v_val_3423_);
lean_dec_ref_known(v_e_3135_, 1);
v_a_3433_ = lean_ctor_get(v___x_3427_, 0);
v_isSharedCheck_3440_ = !lean_is_exclusive(v___x_3427_);
if (v_isSharedCheck_3440_ == 0)
{
v___x_3435_ = v___x_3427_;
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_a_3433_);
lean_dec(v___x_3427_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v___x_3438_; 
if (v_isShared_3436_ == 0)
{
v___x_3438_ = v___x_3435_;
goto v_reusejp_3437_;
}
else
{
lean_object* v_reuseFailAlloc_3439_; 
v_reuseFailAlloc_3439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3439_, 0, v_a_3433_);
v___x_3438_ = v_reuseFailAlloc_3439_;
goto v_reusejp_3437_;
}
v_reusejp_3437_:
{
return v___x_3438_;
}
}
}
}
}
case 1:
{
lean_object* v_val_3442_; lean_object* v___x_3444_; uint8_t v_isShared_3445_; uint8_t v_isSharedCheck_3460_; 
v_val_3442_ = lean_ctor_get(v_a_3422_, 0);
v_isSharedCheck_3460_ = !lean_is_exclusive(v_a_3422_);
if (v_isSharedCheck_3460_ == 0)
{
v___x_3444_ = v_a_3422_;
v_isShared_3445_ = v_isSharedCheck_3460_;
goto v_resetjp_3443_;
}
else
{
lean_inc(v_val_3442_);
lean_dec(v_a_3422_);
v___x_3444_ = lean_box(0);
v_isShared_3445_ = v_isSharedCheck_3460_;
goto v_resetjp_3443_;
}
v_resetjp_3443_:
{
lean_object* v___x_3446_; 
v___x_3446_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3446_) == 0)
{
lean_object* v_a_3447_; lean_object* v_snd_3448_; lean_object* v___x_3450_; 
v_a_3447_ = lean_ctor_get(v___x_3446_, 0);
lean_inc(v_a_3447_);
lean_dec_ref_known(v___x_3446_, 1);
v_snd_3448_ = lean_ctor_get(v_a_3447_, 1);
lean_inc(v_snd_3448_);
lean_dec(v_a_3447_);
if (v_isShared_3445_ == 0)
{
lean_ctor_set_tag(v___x_3444_, 9);
v___x_3450_ = v___x_3444_;
goto v_reusejp_3449_;
}
else
{
lean_object* v_reuseFailAlloc_3451_; 
v_reuseFailAlloc_3451_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3451_, 0, v_val_3442_);
v___x_3450_ = v_reuseFailAlloc_3451_;
goto v_reusejp_3449_;
}
v_reusejp_3449_:
{
v_fst_3184_ = v___x_3450_;
v_snd_3185_ = v_snd_3448_;
goto v___jp_3183_;
}
}
else
{
lean_object* v_a_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3459_; 
lean_del_object(v___x_3444_);
lean_dec_ref(v_val_3442_);
lean_dec_ref_known(v_e_3135_, 1);
v_a_3452_ = lean_ctor_get(v___x_3446_, 0);
v_isSharedCheck_3459_ = !lean_is_exclusive(v___x_3446_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3454_ = v___x_3446_;
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_a_3452_);
lean_dec(v___x_3446_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v___x_3457_; 
if (v_isShared_3455_ == 0)
{
v___x_3457_ = v___x_3454_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_a_3452_);
v___x_3457_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
return v___x_3457_;
}
}
}
}
}
case 2:
{
lean_object* v_val_3461_; lean_object* v___x_3463_; uint8_t v_isShared_3464_; uint8_t v_isSharedCheck_3479_; 
v_val_3461_ = lean_ctor_get(v_a_3422_, 0);
v_isSharedCheck_3479_ = !lean_is_exclusive(v_a_3422_);
if (v_isSharedCheck_3479_ == 0)
{
v___x_3463_ = v_a_3422_;
v_isShared_3464_ = v_isSharedCheck_3479_;
goto v_resetjp_3462_;
}
else
{
lean_inc(v_val_3461_);
lean_dec(v_a_3422_);
v___x_3463_ = lean_box(0);
v_isShared_3464_ = v_isSharedCheck_3479_;
goto v_resetjp_3462_;
}
v_resetjp_3462_:
{
lean_object* v___x_3465_; 
v___x_3465_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3465_) == 0)
{
lean_object* v_a_3466_; lean_object* v_snd_3467_; lean_object* v___x_3469_; 
v_a_3466_ = lean_ctor_get(v___x_3465_, 0);
lean_inc(v_a_3466_);
lean_dec_ref_known(v___x_3465_, 1);
v_snd_3467_ = lean_ctor_get(v_a_3466_, 1);
lean_inc(v_snd_3467_);
lean_dec(v_a_3466_);
if (v_isShared_3464_ == 0)
{
lean_ctor_set_tag(v___x_3463_, 10);
v___x_3469_ = v___x_3463_;
goto v_reusejp_3468_;
}
else
{
lean_object* v_reuseFailAlloc_3470_; 
v_reuseFailAlloc_3470_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3470_, 0, v_val_3461_);
v___x_3469_ = v_reuseFailAlloc_3470_;
goto v_reusejp_3468_;
}
v_reusejp_3468_:
{
v_fst_3184_ = v___x_3469_;
v_snd_3185_ = v_snd_3467_;
goto v___jp_3183_;
}
}
else
{
lean_object* v_a_3471_; lean_object* v___x_3473_; uint8_t v_isShared_3474_; uint8_t v_isSharedCheck_3478_; 
lean_del_object(v___x_3463_);
lean_dec_ref(v_val_3461_);
lean_dec_ref_known(v_e_3135_, 1);
v_a_3471_ = lean_ctor_get(v___x_3465_, 0);
v_isSharedCheck_3478_ = !lean_is_exclusive(v___x_3465_);
if (v_isSharedCheck_3478_ == 0)
{
v___x_3473_ = v___x_3465_;
v_isShared_3474_ = v_isSharedCheck_3478_;
goto v_resetjp_3472_;
}
else
{
lean_inc(v_a_3471_);
lean_dec(v___x_3465_);
v___x_3473_ = lean_box(0);
v_isShared_3474_ = v_isSharedCheck_3478_;
goto v_resetjp_3472_;
}
v_resetjp_3472_:
{
lean_object* v___x_3476_; 
if (v_isShared_3474_ == 0)
{
v___x_3476_ = v___x_3473_;
goto v_reusejp_3475_;
}
else
{
lean_object* v_reuseFailAlloc_3477_; 
v_reuseFailAlloc_3477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3477_, 0, v_a_3471_);
v___x_3476_ = v_reuseFailAlloc_3477_;
goto v_reusejp_3475_;
}
v_reusejp_3475_:
{
return v___x_3476_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 10:
{
lean_object* v___x_3480_; lean_object* v___x_3481_; 
v___x_3480_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__1, &l_LeanExport_dumpExprAux___closed__1_once, _init_l_LeanExport_dumpExprAux___closed__1);
v___x_3481_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3480_, v_a_3136_, v_a_3137_);
v___y_3196_ = v___x_3481_;
goto v___jp_3195_;
}
case 11:
{
lean_object* v_typeName_3482_; lean_object* v_idx_3483_; lean_object* v_struct_3484_; lean_object* v___x_3485_; 
v_typeName_3482_ = lean_ctor_get(v_e_3135_, 0);
v_idx_3483_ = lean_ctor_get(v_e_3135_, 1);
v_struct_3484_ = lean_ctor_get(v_e_3135_, 2);
lean_inc(v_typeName_3482_);
v___x_3485_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_typeName_3482_, v_a_3136_, v_a_3137_);
if (lean_ptr_tag(v___x_3485_) == 0)
{
lean_object* v_a_3486_; lean_object* v_fst_3487_; lean_object* v_snd_3488_; lean_object* v___x_3489_; 
v_a_3486_ = lean_ctor_get(v___x_3485_, 0);
lean_inc(v_a_3486_);
lean_dec_ref_known(v___x_3485_, 1);
v_fst_3487_ = lean_ctor_get(v_a_3486_, 0);
lean_inc(v_fst_3487_);
v_snd_3488_ = lean_ctor_get(v_a_3486_, 1);
lean_inc(v_snd_3488_);
lean_dec(v_a_3486_);
lean_inc_ref(v_struct_3484_);
v___x_3489_ = l_LeanExport_dumpExprAux(v_struct_3484_, v_a_3136_, v_snd_3488_);
if (lean_ptr_tag(v___x_3489_) == 0)
{
lean_object* v_a_3490_; lean_object* v_fst_3491_; lean_object* v_snd_3492_; lean_object* v___x_3493_; 
v_a_3490_ = lean_ctor_get(v___x_3489_, 0);
lean_inc(v_a_3490_);
lean_dec_ref_known(v___x_3489_, 1);
v_fst_3491_ = lean_ctor_get(v_a_3490_, 0);
lean_inc(v_fst_3491_);
v_snd_3492_ = lean_ctor_get(v_a_3490_, 1);
lean_inc(v_snd_3492_);
lean_dec(v_a_3490_);
lean_inc(v_idx_3483_);
v___x_3493_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_3493_, 0, v_fst_3487_);
lean_ctor_set(v___x_3493_, 1, v_idx_3483_);
lean_ctor_set(v___x_3493_, 2, v_fst_3491_);
v_fst_3184_ = v___x_3493_;
v_snd_3185_ = v_snd_3492_;
goto v___jp_3183_;
}
else
{
lean_dec(v_fst_3487_);
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3489_;
}
}
else
{
lean_dec_ref_known(v_e_3135_, 3);
return v___x_3485_;
}
}
default: 
{
lean_object* v___x_3494_; lean_object* v___x_3495_; 
v___x_3494_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__3, &l_LeanExport_dumpExprAux___closed__3_once, _init_l_LeanExport_dumpExprAux___closed__3);
v___x_3495_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3494_, v_a_3136_, v_a_3137_);
v___y_3196_ = v___x_3495_;
goto v___jp_3195_;
}
}
}
}
v___jp_3139_:
{
lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; 
lean_inc(v___y_3140_);
v___x_3150_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_3143_, v_e_3135_, v___y_3140_);
v___x_3151_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_3151_, 0, v_visitedNames_3141_);
lean_ctor_set(v___x_3151_, 1, v_visitedLevels_3142_);
lean_ctor_set(v___x_3151_, 2, v___x_3150_);
lean_ctor_set(v___x_3151_, 3, v_visitedConstants_3144_);
lean_ctor_set(v___x_3151_, 4, v_noMDataExprs_3145_);
lean_ctor_set(v___x_3151_, 5, v_recursorMap_3149_);
lean_ctor_set_uint8(v___x_3151_, sizeof(void*)*6, v_exportMData_3146_);
lean_ctor_set_uint8(v___x_3151_, sizeof(void*)*6 + 1, v_exportUnsafe_3147_);
lean_ctor_set_uint8(v___x_3151_, sizeof(void*)*6 + 2, v_ignoreMissing_3148_);
v___x_3152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3152_, 0, v___y_3140_);
lean_ctor_set(v___x_3152_, 1, v___x_3151_);
v___x_3153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3153_, 0, v___x_3152_);
return v___x_3153_;
}
v___jp_3154_:
{
lean_object* v_size_3165_; lean_object* v_out_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; uint8_t v___x_3173_; 
v_size_3165_ = lean_ctor_get(v_visitedExprs_3158_, 0);
lean_inc(v_size_3165_);
v_out_3166_ = lean_ctor_get(v_a_3136_, 1);
v___x_3167_ = lean_st_ref_take(v_out_3166_);
v___x_3168_ = l_LeanExport_Scan_writeExprLine(v_size_3165_, v_fst_3155_, v___x_3167_);
lean_dec_ref(v_fst_3155_);
v___x_3169_ = lean_st_ref_put(v_out_3166_, v___x_3168_);
v___x_3170_ = lean_st_ref_get(v_out_3166_);
v___x_3171_ = lean_unsigned_to_nat(1048576u);
v___x_3172_ = lean_byte_array_size(v___x_3170_);
lean_dec(v___x_3170_);
v___x_3173_ = lean_nat_dec_le(v___x_3171_, v___x_3172_);
if (v___x_3173_ == 0)
{
v___y_3140_ = v_size_3165_;
v_visitedNames_3141_ = v_visitedNames_3156_;
v_visitedLevels_3142_ = v_visitedLevels_3157_;
v_visitedExprs_3143_ = v_visitedExprs_3158_;
v_visitedConstants_3144_ = v_visitedConstants_3159_;
v_noMDataExprs_3145_ = v_noMDataExprs_3160_;
v_exportMData_3146_ = v_exportMData_3161_;
v_exportUnsafe_3147_ = v_exportUnsafe_3162_;
v_ignoreMissing_3148_ = v_ignoreMissing_3163_;
v_recursorMap_3149_ = v_recursorMap_3164_;
goto v___jp_3139_;
}
else
{
lean_object* v___x_3174_; 
v___x_3174_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_3166_);
if (lean_ptr_tag(v___x_3174_) == 0)
{
lean_dec_ref_known(v___x_3174_, 1);
v___y_3140_ = v_size_3165_;
v_visitedNames_3141_ = v_visitedNames_3156_;
v_visitedLevels_3142_ = v_visitedLevels_3157_;
v_visitedExprs_3143_ = v_visitedExprs_3158_;
v_visitedConstants_3144_ = v_visitedConstants_3159_;
v_noMDataExprs_3145_ = v_noMDataExprs_3160_;
v_exportMData_3146_ = v_exportMData_3161_;
v_exportUnsafe_3147_ = v_exportUnsafe_3162_;
v_ignoreMissing_3148_ = v_ignoreMissing_3163_;
v_recursorMap_3149_ = v_recursorMap_3164_;
goto v___jp_3139_;
}
else
{
lean_object* v_a_3175_; lean_object* v___x_3177_; uint8_t v_isShared_3178_; uint8_t v_isSharedCheck_3182_; 
lean_dec(v_size_3165_);
lean_dec(v_recursorMap_3164_);
lean_dec_ref(v_noMDataExprs_3160_);
lean_dec_ref(v_visitedConstants_3159_);
lean_dec_ref(v_visitedExprs_3158_);
lean_dec_ref(v_visitedLevels_3157_);
lean_dec_ref(v_visitedNames_3156_);
lean_dec_ref(v_e_3135_);
v_a_3175_ = lean_ctor_get(v___x_3174_, 0);
v_isSharedCheck_3182_ = !lean_is_exclusive(v___x_3174_);
if (v_isSharedCheck_3182_ == 0)
{
v___x_3177_ = v___x_3174_;
v_isShared_3178_ = v_isSharedCheck_3182_;
goto v_resetjp_3176_;
}
else
{
lean_inc(v_a_3175_);
lean_dec(v___x_3174_);
v___x_3177_ = lean_box(0);
v_isShared_3178_ = v_isSharedCheck_3182_;
goto v_resetjp_3176_;
}
v_resetjp_3176_:
{
lean_object* v___x_3180_; 
if (v_isShared_3178_ == 0)
{
v___x_3180_ = v___x_3177_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v_a_3175_);
v___x_3180_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
return v___x_3180_;
}
}
}
}
}
v___jp_3183_:
{
lean_object* v_visitedNames_3186_; lean_object* v_visitedLevels_3187_; lean_object* v_visitedExprs_3188_; lean_object* v_visitedConstants_3189_; lean_object* v_noMDataExprs_3190_; uint8_t v_exportMData_3191_; uint8_t v_exportUnsafe_3192_; uint8_t v_ignoreMissing_3193_; lean_object* v_recursorMap_3194_; 
v_visitedNames_3186_ = lean_ctor_get(v_snd_3185_, 0);
lean_inc_ref(v_visitedNames_3186_);
v_visitedLevels_3187_ = lean_ctor_get(v_snd_3185_, 1);
lean_inc_ref(v_visitedLevels_3187_);
v_visitedExprs_3188_ = lean_ctor_get(v_snd_3185_, 2);
lean_inc_ref(v_visitedExprs_3188_);
v_visitedConstants_3189_ = lean_ctor_get(v_snd_3185_, 3);
lean_inc_ref(v_visitedConstants_3189_);
v_noMDataExprs_3190_ = lean_ctor_get(v_snd_3185_, 4);
lean_inc_ref(v_noMDataExprs_3190_);
v_exportMData_3191_ = lean_ctor_get_uint8(v_snd_3185_, sizeof(void*)*6);
v_exportUnsafe_3192_ = lean_ctor_get_uint8(v_snd_3185_, sizeof(void*)*6 + 1);
v_ignoreMissing_3193_ = lean_ctor_get_uint8(v_snd_3185_, sizeof(void*)*6 + 2);
v_recursorMap_3194_ = lean_ctor_get(v_snd_3185_, 5);
lean_inc(v_recursorMap_3194_);
lean_dec_ref(v_snd_3185_);
v_fst_3155_ = v_fst_3184_;
v_visitedNames_3156_ = v_visitedNames_3186_;
v_visitedLevels_3157_ = v_visitedLevels_3187_;
v_visitedExprs_3158_ = v_visitedExprs_3188_;
v_visitedConstants_3159_ = v_visitedConstants_3189_;
v_noMDataExprs_3160_ = v_noMDataExprs_3190_;
v_exportMData_3161_ = v_exportMData_3191_;
v_exportUnsafe_3162_ = v_exportUnsafe_3192_;
v_ignoreMissing_3163_ = v_ignoreMissing_3193_;
v_recursorMap_3164_ = v_recursorMap_3194_;
goto v___jp_3154_;
}
v___jp_3195_:
{
if (lean_ptr_tag(v___y_3196_) == 0)
{
lean_object* v_a_3197_; lean_object* v_fst_3198_; lean_object* v_snd_3199_; 
v_a_3197_ = lean_ctor_get(v___y_3196_, 0);
lean_inc(v_a_3197_);
lean_dec_ref_known(v___y_3196_, 1);
v_fst_3198_ = lean_ctor_get(v_a_3197_, 0);
lean_inc(v_fst_3198_);
v_snd_3199_ = lean_ctor_get(v_a_3197_, 1);
lean_inc(v_snd_3199_);
lean_dec(v_a_3197_);
v_fst_3184_ = v_fst_3198_;
v_snd_3185_ = v_snd_3199_;
goto v___jp_3183_;
}
else
{
lean_object* v_a_3200_; lean_object* v___x_3202_; uint8_t v_isShared_3203_; uint8_t v_isSharedCheck_3207_; 
lean_dec_ref(v_e_3135_);
v_a_3200_ = lean_ctor_get(v___y_3196_, 0);
v_isSharedCheck_3207_ = !lean_is_exclusive(v___y_3196_);
if (v_isSharedCheck_3207_ == 0)
{
v___x_3202_ = v___y_3196_;
v_isShared_3203_ = v_isSharedCheck_3207_;
goto v_resetjp_3201_;
}
else
{
lean_inc(v_a_3200_);
lean_dec(v___y_3196_);
v___x_3202_ = lean_box(0);
v_isShared_3203_ = v_isSharedCheck_3207_;
goto v_resetjp_3201_;
}
v_resetjp_3201_:
{
lean_object* v___x_3205_; 
if (v_isShared_3203_ == 0)
{
v___x_3205_ = v___x_3202_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v_a_3200_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
return v___x_3205_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr(lean_object* v_e_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_){
_start:
{
uint8_t v_exportMData_3500_; 
v_exportMData_3500_ = lean_ctor_get_uint8(v_a_3498_, sizeof(void*)*6);
if (v_exportMData_3500_ == 0)
{
lean_object* v_visitedNames_3501_; lean_object* v_visitedLevels_3502_; lean_object* v_visitedExprs_3503_; lean_object* v_visitedConstants_3504_; uint8_t v_exportUnsafe_3505_; uint8_t v_ignoreMissing_3506_; lean_object* v_recursorMap_3507_; lean_object* v___x_3509_; uint8_t v_isShared_3510_; uint8_t v_isSharedCheck_3528_; 
v_visitedNames_3501_ = lean_ctor_get(v_a_3498_, 0);
v_visitedLevels_3502_ = lean_ctor_get(v_a_3498_, 1);
v_visitedExprs_3503_ = lean_ctor_get(v_a_3498_, 2);
v_visitedConstants_3504_ = lean_ctor_get(v_a_3498_, 3);
v_exportUnsafe_3505_ = lean_ctor_get_uint8(v_a_3498_, sizeof(void*)*6 + 1);
v_ignoreMissing_3506_ = lean_ctor_get_uint8(v_a_3498_, sizeof(void*)*6 + 2);
v_recursorMap_3507_ = lean_ctor_get(v_a_3498_, 5);
v_isSharedCheck_3528_ = !lean_is_exclusive(v_a_3498_);
if (v_isSharedCheck_3528_ == 0)
{
lean_object* v_unused_3529_; 
v_unused_3529_ = lean_ctor_get(v_a_3498_, 4);
lean_dec(v_unused_3529_);
v___x_3509_ = v_a_3498_;
v_isShared_3510_ = v_isSharedCheck_3528_;
goto v_resetjp_3508_;
}
else
{
lean_inc(v_recursorMap_3507_);
lean_inc(v_visitedConstants_3504_);
lean_inc(v_visitedExprs_3503_);
lean_inc(v_visitedLevels_3502_);
lean_inc(v_visitedNames_3501_);
lean_dec(v_a_3498_);
v___x_3509_ = lean_box(0);
v_isShared_3510_ = v_isSharedCheck_3528_;
goto v_resetjp_3508_;
}
v_resetjp_3508_:
{
lean_object* v___x_3511_; lean_object* v___x_3513_; 
v___x_3511_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_3510_ == 0)
{
lean_ctor_set(v___x_3509_, 4, v___x_3511_);
v___x_3513_ = v___x_3509_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3527_; 
v_reuseFailAlloc_3527_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3527_, 0, v_visitedNames_3501_);
lean_ctor_set(v_reuseFailAlloc_3527_, 1, v_visitedLevels_3502_);
lean_ctor_set(v_reuseFailAlloc_3527_, 2, v_visitedExprs_3503_);
lean_ctor_set(v_reuseFailAlloc_3527_, 3, v_visitedConstants_3504_);
lean_ctor_set(v_reuseFailAlloc_3527_, 4, v___x_3511_);
lean_ctor_set(v_reuseFailAlloc_3527_, 5, v_recursorMap_3507_);
lean_ctor_set_uint8(v_reuseFailAlloc_3527_, sizeof(void*)*6, v_exportMData_3500_);
lean_ctor_set_uint8(v_reuseFailAlloc_3527_, sizeof(void*)*6 + 1, v_exportUnsafe_3505_);
lean_ctor_set_uint8(v_reuseFailAlloc_3527_, sizeof(void*)*6 + 2, v_ignoreMissing_3506_);
v___x_3513_ = v_reuseFailAlloc_3527_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
lean_object* v___x_3514_; 
v___x_3514_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_3496_, v_a_3497_, v___x_3513_);
if (lean_ptr_tag(v___x_3514_) == 0)
{
lean_object* v_a_3515_; lean_object* v_fst_3516_; lean_object* v_snd_3517_; lean_object* v___x_3518_; 
v_a_3515_ = lean_ctor_get(v___x_3514_, 0);
lean_inc(v_a_3515_);
lean_dec_ref_known(v___x_3514_, 1);
v_fst_3516_ = lean_ctor_get(v_a_3515_, 0);
lean_inc(v_fst_3516_);
v_snd_3517_ = lean_ctor_get(v_a_3515_, 1);
lean_inc(v_snd_3517_);
lean_dec(v_a_3515_);
v___x_3518_ = l_LeanExport_dumpExprAux(v_fst_3516_, v_a_3497_, v_snd_3517_);
return v___x_3518_;
}
else
{
lean_object* v_a_3519_; lean_object* v___x_3521_; uint8_t v_isShared_3522_; uint8_t v_isSharedCheck_3526_; 
v_a_3519_ = lean_ctor_get(v___x_3514_, 0);
v_isSharedCheck_3526_ = !lean_is_exclusive(v___x_3514_);
if (v_isSharedCheck_3526_ == 0)
{
v___x_3521_ = v___x_3514_;
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
else
{
lean_inc(v_a_3519_);
lean_dec(v___x_3514_);
v___x_3521_ = lean_box(0);
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
v_resetjp_3520_:
{
lean_object* v___x_3524_; 
if (v_isShared_3522_ == 0)
{
v___x_3524_ = v___x_3521_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_a_3519_);
v___x_3524_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
return v___x_3524_;
}
}
}
}
}
}
else
{
lean_object* v___x_3530_; 
v___x_3530_ = l_LeanExport_dumpExprAux(v_e_3496_, v_a_3497_, v_a_3498_);
return v___x_3530_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(lean_object* v_cv_3531_, lean_object* v_a_3532_, lean_object* v_a_3533_){
_start:
{
lean_object* v_name_3535_; lean_object* v_levelParams_3536_; lean_object* v_type_3537_; lean_object* v___x_3539_; uint8_t v_isShared_3540_; uint8_t v_isSharedCheck_3594_; 
v_name_3535_ = lean_ctor_get(v_cv_3531_, 0);
v_levelParams_3536_ = lean_ctor_get(v_cv_3531_, 1);
v_type_3537_ = lean_ctor_get(v_cv_3531_, 2);
v_isSharedCheck_3594_ = !lean_is_exclusive(v_cv_3531_);
if (v_isSharedCheck_3594_ == 0)
{
v___x_3539_ = v_cv_3531_;
v_isShared_3540_ = v_isSharedCheck_3594_;
goto v_resetjp_3538_;
}
else
{
lean_inc(v_type_3537_);
lean_inc(v_levelParams_3536_);
lean_inc(v_name_3535_);
lean_dec(v_cv_3531_);
v___x_3539_ = lean_box(0);
v_isShared_3540_ = v_isSharedCheck_3594_;
goto v_resetjp_3538_;
}
v_resetjp_3538_:
{
lean_object* v___x_3541_; 
v___x_3541_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_name_3535_, v_a_3532_, v_a_3533_);
if (lean_ptr_tag(v___x_3541_) == 0)
{
lean_object* v_a_3542_; lean_object* v_fst_3543_; lean_object* v_snd_3544_; lean_object* v___x_3545_; 
v_a_3542_ = lean_ctor_get(v___x_3541_, 0);
lean_inc(v_a_3542_);
lean_dec_ref_known(v___x_3541_, 1);
v_fst_3543_ = lean_ctor_get(v_a_3542_, 0);
lean_inc(v_fst_3543_);
v_snd_3544_ = lean_ctor_get(v_a_3542_, 1);
lean_inc(v_snd_3544_);
lean_dec(v_a_3542_);
v___x_3545_ = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_levelParams_3536_, v_a_3532_, v_snd_3544_);
if (lean_ptr_tag(v___x_3545_) == 0)
{
lean_object* v_a_3546_; lean_object* v_fst_3547_; lean_object* v_snd_3548_; lean_object* v___x_3549_; 
v_a_3546_ = lean_ctor_get(v___x_3545_, 0);
lean_inc(v_a_3546_);
lean_dec_ref_known(v___x_3545_, 1);
v_fst_3547_ = lean_ctor_get(v_a_3546_, 0);
lean_inc(v_fst_3547_);
v_snd_3548_ = lean_ctor_get(v_a_3546_, 1);
lean_inc(v_snd_3548_);
lean_dec(v_a_3546_);
v___x_3549_ = l_LeanExport_dumpExpr(v_type_3537_, v_a_3532_, v_snd_3548_);
if (lean_ptr_tag(v___x_3549_) == 0)
{
lean_object* v_a_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3569_; 
v_a_3550_ = lean_ctor_get(v___x_3549_, 0);
v_isSharedCheck_3569_ = !lean_is_exclusive(v___x_3549_);
if (v_isSharedCheck_3569_ == 0)
{
v___x_3552_ = v___x_3549_;
v_isShared_3553_ = v_isSharedCheck_3569_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_a_3550_);
lean_dec(v___x_3549_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3569_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
lean_object* v_fst_3554_; lean_object* v_snd_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3568_; 
v_fst_3554_ = lean_ctor_get(v_a_3550_, 0);
v_snd_3555_ = lean_ctor_get(v_a_3550_, 1);
v_isSharedCheck_3568_ = !lean_is_exclusive(v_a_3550_);
if (v_isSharedCheck_3568_ == 0)
{
v___x_3557_ = v_a_3550_;
v_isShared_3558_ = v_isSharedCheck_3568_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_snd_3555_);
lean_inc(v_fst_3554_);
lean_dec(v_a_3550_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3568_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3560_; 
if (v_isShared_3540_ == 0)
{
lean_ctor_set(v___x_3539_, 2, v_fst_3554_);
lean_ctor_set(v___x_3539_, 1, v_fst_3547_);
lean_ctor_set(v___x_3539_, 0, v_fst_3543_);
v___x_3560_ = v___x_3539_;
goto v_reusejp_3559_;
}
else
{
lean_object* v_reuseFailAlloc_3567_; 
v_reuseFailAlloc_3567_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3567_, 0, v_fst_3543_);
lean_ctor_set(v_reuseFailAlloc_3567_, 1, v_fst_3547_);
lean_ctor_set(v_reuseFailAlloc_3567_, 2, v_fst_3554_);
v___x_3560_ = v_reuseFailAlloc_3567_;
goto v_reusejp_3559_;
}
v_reusejp_3559_:
{
lean_object* v___x_3562_; 
if (v_isShared_3558_ == 0)
{
lean_ctor_set(v___x_3557_, 0, v___x_3560_);
v___x_3562_ = v___x_3557_;
goto v_reusejp_3561_;
}
else
{
lean_object* v_reuseFailAlloc_3566_; 
v_reuseFailAlloc_3566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3566_, 0, v___x_3560_);
lean_ctor_set(v_reuseFailAlloc_3566_, 1, v_snd_3555_);
v___x_3562_ = v_reuseFailAlloc_3566_;
goto v_reusejp_3561_;
}
v_reusejp_3561_:
{
lean_object* v___x_3564_; 
if (v_isShared_3553_ == 0)
{
lean_ctor_set(v___x_3552_, 0, v___x_3562_);
v___x_3564_ = v___x_3552_;
goto v_reusejp_3563_;
}
else
{
lean_object* v_reuseFailAlloc_3565_; 
v_reuseFailAlloc_3565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3565_, 0, v___x_3562_);
v___x_3564_ = v_reuseFailAlloc_3565_;
goto v_reusejp_3563_;
}
v_reusejp_3563_:
{
return v___x_3564_;
}
}
}
}
}
}
else
{
lean_object* v_a_3570_; lean_object* v___x_3572_; uint8_t v_isShared_3573_; uint8_t v_isSharedCheck_3577_; 
lean_dec(v_fst_3547_);
lean_dec(v_fst_3543_);
lean_del_object(v___x_3539_);
v_a_3570_ = lean_ctor_get(v___x_3549_, 0);
v_isSharedCheck_3577_ = !lean_is_exclusive(v___x_3549_);
if (v_isSharedCheck_3577_ == 0)
{
v___x_3572_ = v___x_3549_;
v_isShared_3573_ = v_isSharedCheck_3577_;
goto v_resetjp_3571_;
}
else
{
lean_inc(v_a_3570_);
lean_dec(v___x_3549_);
v___x_3572_ = lean_box(0);
v_isShared_3573_ = v_isSharedCheck_3577_;
goto v_resetjp_3571_;
}
v_resetjp_3571_:
{
lean_object* v___x_3575_; 
if (v_isShared_3573_ == 0)
{
v___x_3575_ = v___x_3572_;
goto v_reusejp_3574_;
}
else
{
lean_object* v_reuseFailAlloc_3576_; 
v_reuseFailAlloc_3576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3576_, 0, v_a_3570_);
v___x_3575_ = v_reuseFailAlloc_3576_;
goto v_reusejp_3574_;
}
v_reusejp_3574_:
{
return v___x_3575_;
}
}
}
}
else
{
lean_object* v_a_3578_; lean_object* v___x_3580_; uint8_t v_isShared_3581_; uint8_t v_isSharedCheck_3585_; 
lean_dec(v_fst_3543_);
lean_del_object(v___x_3539_);
lean_dec_ref(v_type_3537_);
v_a_3578_ = lean_ctor_get(v___x_3545_, 0);
v_isSharedCheck_3585_ = !lean_is_exclusive(v___x_3545_);
if (v_isSharedCheck_3585_ == 0)
{
v___x_3580_ = v___x_3545_;
v_isShared_3581_ = v_isSharedCheck_3585_;
goto v_resetjp_3579_;
}
else
{
lean_inc(v_a_3578_);
lean_dec(v___x_3545_);
v___x_3580_ = lean_box(0);
v_isShared_3581_ = v_isSharedCheck_3585_;
goto v_resetjp_3579_;
}
v_resetjp_3579_:
{
lean_object* v___x_3583_; 
if (v_isShared_3581_ == 0)
{
v___x_3583_ = v___x_3580_;
goto v_reusejp_3582_;
}
else
{
lean_object* v_reuseFailAlloc_3584_; 
v_reuseFailAlloc_3584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3584_, 0, v_a_3578_);
v___x_3583_ = v_reuseFailAlloc_3584_;
goto v_reusejp_3582_;
}
v_reusejp_3582_:
{
return v___x_3583_;
}
}
}
}
else
{
lean_object* v_a_3586_; lean_object* v___x_3588_; uint8_t v_isShared_3589_; uint8_t v_isSharedCheck_3593_; 
lean_del_object(v___x_3539_);
lean_dec_ref(v_type_3537_);
lean_dec(v_levelParams_3536_);
v_a_3586_ = lean_ctor_get(v___x_3541_, 0);
v_isSharedCheck_3593_ = !lean_is_exclusive(v___x_3541_);
if (v_isSharedCheck_3593_ == 0)
{
v___x_3588_ = v___x_3541_;
v_isShared_3589_ = v_isSharedCheck_3593_;
goto v_resetjp_3587_;
}
else
{
lean_inc(v_a_3586_);
lean_dec(v___x_3541_);
v___x_3588_ = lean_box(0);
v_isShared_3589_ = v_isSharedCheck_3593_;
goto v_resetjp_3587_;
}
v_resetjp_3587_:
{
lean_object* v___x_3591_; 
if (v_isShared_3589_ == 0)
{
v___x_3591_ = v___x_3588_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3592_; 
v_reuseFailAlloc_3592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3592_, 0, v_a_3586_);
v___x_3591_ = v_reuseFailAlloc_3592_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
return v___x_3591_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(lean_object* v_x_3595_, lean_object* v_x_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_){
_start:
{
if (!lean_is_scalar(v_x_3595_))
{
lean_object* v_head_3603_; lean_object* v_tail_3604_; lean_object* v___x_3606_; uint8_t v_isShared_3607_; uint8_t v_isSharedCheck_3668_; 
v_head_3603_ = lean_ctor_get(v_x_3595_, 0);
v_tail_3604_ = lean_ctor_get(v_x_3595_, 1);
v_isSharedCheck_3668_ = !lean_is_exclusive(v_x_3595_);
if (v_isSharedCheck_3668_ == 0)
{
v___x_3606_ = v_x_3595_;
v_isShared_3607_ = v_isSharedCheck_3668_;
goto v_resetjp_3605_;
}
else
{
lean_inc(v_tail_3604_);
lean_inc(v_head_3603_);
lean_dec(v_x_3595_);
v___x_3606_ = lean_box(0);
v_isShared_3607_ = v_isSharedCheck_3668_;
goto v_resetjp_3605_;
}
v_resetjp_3605_:
{
lean_object* v_toConstantVal_3608_; lean_object* v_numParams_3609_; lean_object* v_numIndices_3610_; lean_object* v_all_3611_; lean_object* v_ctors_3612_; lean_object* v_numNested_3613_; uint8_t v_isRec_3614_; uint8_t v_isUnsafe_3615_; uint8_t v_isImpredicative_3616_; uint8_t v_isK_3617_; uint8_t v_hasProjections_3618_; uint8_t v_hasEta_3619_; uint8_t v_hasLargeElim_3620_; lean_object* v___x_3622_; uint8_t v_isShared_3623_; uint8_t v_isSharedCheck_3667_; 
v_toConstantVal_3608_ = lean_ctor_get(v_head_3603_, 0);
v_numParams_3609_ = lean_ctor_get(v_head_3603_, 1);
v_numIndices_3610_ = lean_ctor_get(v_head_3603_, 2);
v_all_3611_ = lean_ctor_get(v_head_3603_, 3);
v_ctors_3612_ = lean_ctor_get(v_head_3603_, 4);
v_numNested_3613_ = lean_ctor_get(v_head_3603_, 5);
v_isRec_3614_ = lean_ctor_get_uint8(v_head_3603_, sizeof(void*)*6);
v_isUnsafe_3615_ = lean_ctor_get_uint8(v_head_3603_, sizeof(void*)*6 + 1);
v_isImpredicative_3616_ = lean_ctor_get_uint8(v_head_3603_, sizeof(void*)*6 + 2);
v_isK_3617_ = lean_ctor_get_uint8(v_head_3603_, sizeof(void*)*6 + 3);
v_hasProjections_3618_ = lean_ctor_get_uint8(v_head_3603_, sizeof(void*)*6 + 4);
v_hasEta_3619_ = lean_ctor_get_uint8(v_head_3603_, sizeof(void*)*6 + 5);
v_hasLargeElim_3620_ = lean_ctor_get_uint8(v_head_3603_, sizeof(void*)*6 + 6);
v_isSharedCheck_3667_ = !lean_is_exclusive(v_head_3603_);
if (v_isSharedCheck_3667_ == 0)
{
v___x_3622_ = v_head_3603_;
v_isShared_3623_ = v_isSharedCheck_3667_;
goto v_resetjp_3621_;
}
else
{
lean_inc(v_numNested_3613_);
lean_inc(v_ctors_3612_);
lean_inc(v_all_3611_);
lean_inc(v_numIndices_3610_);
lean_inc(v_numParams_3609_);
lean_inc(v_toConstantVal_3608_);
lean_dec(v_head_3603_);
v___x_3622_ = lean_box(0);
v_isShared_3623_ = v_isSharedCheck_3667_;
goto v_resetjp_3621_;
}
v_resetjp_3621_:
{
lean_object* v___x_3624_; 
v___x_3624_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3608_, v___y_3597_, v___y_3598_);
if (lean_ptr_tag(v___x_3624_) == 0)
{
lean_object* v_a_3625_; lean_object* v_fst_3626_; lean_object* v_snd_3627_; lean_object* v___x_3628_; 
v_a_3625_ = lean_ctor_get(v___x_3624_, 0);
lean_inc(v_a_3625_);
lean_dec_ref_known(v___x_3624_, 1);
v_fst_3626_ = lean_ctor_get(v_a_3625_, 0);
lean_inc(v_fst_3626_);
v_snd_3627_ = lean_ctor_get(v_a_3625_, 1);
lean_inc(v_snd_3627_);
lean_dec(v_a_3625_);
v___x_3628_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3611_, v___y_3597_, v_snd_3627_);
if (lean_ptr_tag(v___x_3628_) == 0)
{
lean_object* v_a_3629_; lean_object* v_fst_3630_; lean_object* v_snd_3631_; lean_object* v___x_3632_; 
v_a_3629_ = lean_ctor_get(v___x_3628_, 0);
lean_inc(v_a_3629_);
lean_dec_ref_known(v___x_3628_, 1);
v_fst_3630_ = lean_ctor_get(v_a_3629_, 0);
lean_inc(v_fst_3630_);
v_snd_3631_ = lean_ctor_get(v_a_3629_, 1);
lean_inc(v_snd_3631_);
lean_dec(v_a_3629_);
v___x_3632_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_ctors_3612_, v___y_3597_, v_snd_3631_);
if (lean_ptr_tag(v___x_3632_) == 0)
{
lean_object* v_a_3633_; lean_object* v_fst_3634_; lean_object* v_snd_3635_; lean_object* v___x_3637_; 
v_a_3633_ = lean_ctor_get(v___x_3632_, 0);
lean_inc(v_a_3633_);
lean_dec_ref_known(v___x_3632_, 1);
v_fst_3634_ = lean_ctor_get(v_a_3633_, 0);
lean_inc(v_fst_3634_);
v_snd_3635_ = lean_ctor_get(v_a_3633_, 1);
lean_inc(v_snd_3635_);
lean_dec(v_a_3633_);
if (v_isShared_3623_ == 0)
{
lean_ctor_set(v___x_3622_, 5, v_fst_3630_);
lean_ctor_set(v___x_3622_, 4, v_numParams_3609_);
lean_ctor_set(v___x_3622_, 3, v_numNested_3613_);
lean_ctor_set(v___x_3622_, 1, v_fst_3634_);
lean_ctor_set(v___x_3622_, 0, v_fst_3626_);
v___x_3637_ = v___x_3622_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3642_; 
v_reuseFailAlloc_3642_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_3642_, 0, v_fst_3626_);
lean_ctor_set(v_reuseFailAlloc_3642_, 1, v_fst_3634_);
lean_ctor_set(v_reuseFailAlloc_3642_, 2, v_numIndices_3610_);
lean_ctor_set(v_reuseFailAlloc_3642_, 3, v_numNested_3613_);
lean_ctor_set(v_reuseFailAlloc_3642_, 4, v_numParams_3609_);
lean_ctor_set(v_reuseFailAlloc_3642_, 5, v_fst_3630_);
lean_ctor_set_uint8(v_reuseFailAlloc_3642_, sizeof(void*)*6, v_isRec_3614_);
lean_ctor_set_uint8(v_reuseFailAlloc_3642_, sizeof(void*)*6 + 1, v_isUnsafe_3615_);
lean_ctor_set_uint8(v_reuseFailAlloc_3642_, sizeof(void*)*6 + 2, v_isImpredicative_3616_);
lean_ctor_set_uint8(v_reuseFailAlloc_3642_, sizeof(void*)*6 + 3, v_isK_3617_);
lean_ctor_set_uint8(v_reuseFailAlloc_3642_, sizeof(void*)*6 + 4, v_hasProjections_3618_);
lean_ctor_set_uint8(v_reuseFailAlloc_3642_, sizeof(void*)*6 + 5, v_hasEta_3619_);
lean_ctor_set_uint8(v_reuseFailAlloc_3642_, sizeof(void*)*6 + 6, v_hasLargeElim_3620_);
v___x_3637_ = v_reuseFailAlloc_3642_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
lean_object* v___x_3639_; 
if (v_isShared_3607_ == 0)
{
lean_ctor_set(v___x_3606_, 1, v_x_3596_);
lean_ctor_set(v___x_3606_, 0, v___x_3637_);
v___x_3639_ = v___x_3606_;
goto v_reusejp_3638_;
}
else
{
lean_object* v_reuseFailAlloc_3641_; 
v_reuseFailAlloc_3641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3641_, 0, v___x_3637_);
lean_ctor_set(v_reuseFailAlloc_3641_, 1, v_x_3596_);
v___x_3639_ = v_reuseFailAlloc_3641_;
goto v_reusejp_3638_;
}
v_reusejp_3638_:
{
v_x_3595_ = v_tail_3604_;
v_x_3596_ = v___x_3639_;
v___y_3598_ = v_snd_3635_;
goto _start;
}
}
}
else
{
lean_object* v_a_3643_; lean_object* v___x_3645_; uint8_t v_isShared_3646_; uint8_t v_isSharedCheck_3650_; 
lean_dec(v_fst_3630_);
lean_dec(v_fst_3626_);
lean_del_object(v___x_3622_);
lean_dec(v_numNested_3613_);
lean_dec(v_numIndices_3610_);
lean_dec(v_numParams_3609_);
lean_del_object(v___x_3606_);
lean_dec(v_tail_3604_);
lean_dec(v_x_3596_);
v_a_3643_ = lean_ctor_get(v___x_3632_, 0);
v_isSharedCheck_3650_ = !lean_is_exclusive(v___x_3632_);
if (v_isSharedCheck_3650_ == 0)
{
v___x_3645_ = v___x_3632_;
v_isShared_3646_ = v_isSharedCheck_3650_;
goto v_resetjp_3644_;
}
else
{
lean_inc(v_a_3643_);
lean_dec(v___x_3632_);
v___x_3645_ = lean_box(0);
v_isShared_3646_ = v_isSharedCheck_3650_;
goto v_resetjp_3644_;
}
v_resetjp_3644_:
{
lean_object* v___x_3648_; 
if (v_isShared_3646_ == 0)
{
v___x_3648_ = v___x_3645_;
goto v_reusejp_3647_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v_a_3643_);
v___x_3648_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3647_;
}
v_reusejp_3647_:
{
return v___x_3648_;
}
}
}
}
else
{
lean_object* v_a_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3658_; 
lean_dec(v_fst_3626_);
lean_del_object(v___x_3622_);
lean_dec(v_numNested_3613_);
lean_dec(v_ctors_3612_);
lean_dec(v_numIndices_3610_);
lean_dec(v_numParams_3609_);
lean_del_object(v___x_3606_);
lean_dec(v_tail_3604_);
lean_dec(v_x_3596_);
v_a_3651_ = lean_ctor_get(v___x_3628_, 0);
v_isSharedCheck_3658_ = !lean_is_exclusive(v___x_3628_);
if (v_isSharedCheck_3658_ == 0)
{
v___x_3653_ = v___x_3628_;
v_isShared_3654_ = v_isSharedCheck_3658_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_a_3651_);
lean_dec(v___x_3628_);
v___x_3653_ = lean_box(0);
v_isShared_3654_ = v_isSharedCheck_3658_;
goto v_resetjp_3652_;
}
v_resetjp_3652_:
{
lean_object* v___x_3656_; 
if (v_isShared_3654_ == 0)
{
v___x_3656_ = v___x_3653_;
goto v_reusejp_3655_;
}
else
{
lean_object* v_reuseFailAlloc_3657_; 
v_reuseFailAlloc_3657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3657_, 0, v_a_3651_);
v___x_3656_ = v_reuseFailAlloc_3657_;
goto v_reusejp_3655_;
}
v_reusejp_3655_:
{
return v___x_3656_;
}
}
}
}
else
{
lean_object* v_a_3659_; lean_object* v___x_3661_; uint8_t v_isShared_3662_; uint8_t v_isSharedCheck_3666_; 
lean_del_object(v___x_3622_);
lean_dec(v_numNested_3613_);
lean_dec(v_ctors_3612_);
lean_dec(v_all_3611_);
lean_dec(v_numIndices_3610_);
lean_dec(v_numParams_3609_);
lean_del_object(v___x_3606_);
lean_dec(v_tail_3604_);
lean_dec(v_x_3596_);
v_a_3659_ = lean_ctor_get(v___x_3624_, 0);
v_isSharedCheck_3666_ = !lean_is_exclusive(v___x_3624_);
if (v_isSharedCheck_3666_ == 0)
{
v___x_3661_ = v___x_3624_;
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
else
{
lean_inc(v_a_3659_);
lean_dec(v___x_3624_);
v___x_3661_ = lean_box(0);
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
v_resetjp_3660_:
{
lean_object* v___x_3664_; 
if (v_isShared_3662_ == 0)
{
v___x_3664_ = v___x_3661_;
goto v_reusejp_3663_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v_a_3659_);
v___x_3664_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3663_;
}
v_reusejp_3663_:
{
return v___x_3664_;
}
}
}
}
}
}
else
{
lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
v___x_3600_ = l_List_reverse___redArg(v_x_3596_);
v___x_3601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3601_, 0, v___x_3600_);
lean_ctor_set(v___x_3601_, 1, v___y_3598_);
v___x_3602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3602_, 0, v___x_3601_);
return v___x_3602_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(lean_object* v_x_3669_, lean_object* v_x_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_){
_start:
{
if (!lean_is_scalar(v_x_3669_))
{
lean_object* v_head_3677_; lean_object* v_tail_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3723_; 
v_head_3677_ = lean_ctor_get(v_x_3669_, 0);
v_tail_3678_ = lean_ctor_get(v_x_3669_, 1);
v_isSharedCheck_3723_ = !lean_is_exclusive(v_x_3669_);
if (v_isSharedCheck_3723_ == 0)
{
v___x_3680_ = v_x_3669_;
v_isShared_3681_ = v_isSharedCheck_3723_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_tail_3678_);
lean_inc(v_head_3677_);
lean_dec(v_x_3669_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3723_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v_toConstantVal_3682_; lean_object* v_induct_3683_; lean_object* v_cidx_3684_; lean_object* v_numParams_3685_; lean_object* v_numFields_3686_; uint8_t v_isUnsafe_3687_; lean_object* v___x_3689_; uint8_t v_isShared_3690_; uint8_t v_isSharedCheck_3722_; 
v_toConstantVal_3682_ = lean_ctor_get(v_head_3677_, 0);
v_induct_3683_ = lean_ctor_get(v_head_3677_, 1);
v_cidx_3684_ = lean_ctor_get(v_head_3677_, 2);
v_numParams_3685_ = lean_ctor_get(v_head_3677_, 3);
v_numFields_3686_ = lean_ctor_get(v_head_3677_, 4);
v_isUnsafe_3687_ = lean_ctor_get_uint8(v_head_3677_, sizeof(void*)*5);
v_isSharedCheck_3722_ = !lean_is_exclusive(v_head_3677_);
if (v_isSharedCheck_3722_ == 0)
{
v___x_3689_ = v_head_3677_;
v_isShared_3690_ = v_isSharedCheck_3722_;
goto v_resetjp_3688_;
}
else
{
lean_inc(v_numFields_3686_);
lean_inc(v_numParams_3685_);
lean_inc(v_cidx_3684_);
lean_inc(v_induct_3683_);
lean_inc(v_toConstantVal_3682_);
lean_dec(v_head_3677_);
v___x_3689_ = lean_box(0);
v_isShared_3690_ = v_isSharedCheck_3722_;
goto v_resetjp_3688_;
}
v_resetjp_3688_:
{
lean_object* v___x_3691_; 
v___x_3691_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3682_, v___y_3671_, v___y_3672_);
if (lean_ptr_tag(v___x_3691_) == 0)
{
lean_object* v_a_3692_; lean_object* v_fst_3693_; lean_object* v_snd_3694_; lean_object* v___x_3695_; 
v_a_3692_ = lean_ctor_get(v___x_3691_, 0);
lean_inc(v_a_3692_);
lean_dec_ref_known(v___x_3691_, 1);
v_fst_3693_ = lean_ctor_get(v_a_3692_, 0);
lean_inc(v_fst_3693_);
v_snd_3694_ = lean_ctor_get(v_a_3692_, 1);
lean_inc(v_snd_3694_);
lean_dec(v_a_3692_);
v___x_3695_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_induct_3683_, v___y_3671_, v_snd_3694_);
if (lean_ptr_tag(v___x_3695_) == 0)
{
lean_object* v_a_3696_; lean_object* v_fst_3697_; lean_object* v_snd_3698_; lean_object* v___x_3700_; 
v_a_3696_ = lean_ctor_get(v___x_3695_, 0);
lean_inc(v_a_3696_);
lean_dec_ref_known(v___x_3695_, 1);
v_fst_3697_ = lean_ctor_get(v_a_3696_, 0);
lean_inc(v_fst_3697_);
v_snd_3698_ = lean_ctor_get(v_a_3696_, 1);
lean_inc(v_snd_3698_);
lean_dec(v_a_3696_);
if (v_isShared_3690_ == 0)
{
lean_ctor_set(v___x_3689_, 4, v_fst_3697_);
lean_ctor_set(v___x_3689_, 3, v_cidx_3684_);
lean_ctor_set(v___x_3689_, 2, v_numParams_3685_);
lean_ctor_set(v___x_3689_, 1, v_numFields_3686_);
lean_ctor_set(v___x_3689_, 0, v_fst_3693_);
v___x_3700_ = v___x_3689_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3705_; 
v_reuseFailAlloc_3705_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3705_, 0, v_fst_3693_);
lean_ctor_set(v_reuseFailAlloc_3705_, 1, v_numFields_3686_);
lean_ctor_set(v_reuseFailAlloc_3705_, 2, v_numParams_3685_);
lean_ctor_set(v_reuseFailAlloc_3705_, 3, v_cidx_3684_);
lean_ctor_set(v_reuseFailAlloc_3705_, 4, v_fst_3697_);
lean_ctor_set_uint8(v_reuseFailAlloc_3705_, sizeof(void*)*5, v_isUnsafe_3687_);
v___x_3700_ = v_reuseFailAlloc_3705_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
lean_object* v___x_3702_; 
if (v_isShared_3681_ == 0)
{
lean_ctor_set(v___x_3680_, 1, v_x_3670_);
lean_ctor_set(v___x_3680_, 0, v___x_3700_);
v___x_3702_ = v___x_3680_;
goto v_reusejp_3701_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v___x_3700_);
lean_ctor_set(v_reuseFailAlloc_3704_, 1, v_x_3670_);
v___x_3702_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3701_;
}
v_reusejp_3701_:
{
v_x_3669_ = v_tail_3678_;
v_x_3670_ = v___x_3702_;
v___y_3672_ = v_snd_3698_;
goto _start;
}
}
}
else
{
lean_object* v_a_3706_; lean_object* v___x_3708_; uint8_t v_isShared_3709_; uint8_t v_isSharedCheck_3713_; 
lean_dec(v_fst_3693_);
lean_del_object(v___x_3689_);
lean_dec(v_numFields_3686_);
lean_dec(v_numParams_3685_);
lean_dec(v_cidx_3684_);
lean_del_object(v___x_3680_);
lean_dec(v_tail_3678_);
lean_dec(v_x_3670_);
v_a_3706_ = lean_ctor_get(v___x_3695_, 0);
v_isSharedCheck_3713_ = !lean_is_exclusive(v___x_3695_);
if (v_isSharedCheck_3713_ == 0)
{
v___x_3708_ = v___x_3695_;
v_isShared_3709_ = v_isSharedCheck_3713_;
goto v_resetjp_3707_;
}
else
{
lean_inc(v_a_3706_);
lean_dec(v___x_3695_);
v___x_3708_ = lean_box(0);
v_isShared_3709_ = v_isSharedCheck_3713_;
goto v_resetjp_3707_;
}
v_resetjp_3707_:
{
lean_object* v___x_3711_; 
if (v_isShared_3709_ == 0)
{
v___x_3711_ = v___x_3708_;
goto v_reusejp_3710_;
}
else
{
lean_object* v_reuseFailAlloc_3712_; 
v_reuseFailAlloc_3712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3712_, 0, v_a_3706_);
v___x_3711_ = v_reuseFailAlloc_3712_;
goto v_reusejp_3710_;
}
v_reusejp_3710_:
{
return v___x_3711_;
}
}
}
}
else
{
lean_object* v_a_3714_; lean_object* v___x_3716_; uint8_t v_isShared_3717_; uint8_t v_isSharedCheck_3721_; 
lean_del_object(v___x_3689_);
lean_dec(v_numFields_3686_);
lean_dec(v_numParams_3685_);
lean_dec(v_cidx_3684_);
lean_dec(v_induct_3683_);
lean_del_object(v___x_3680_);
lean_dec(v_tail_3678_);
lean_dec(v_x_3670_);
v_a_3714_ = lean_ctor_get(v___x_3691_, 0);
v_isSharedCheck_3721_ = !lean_is_exclusive(v___x_3691_);
if (v_isSharedCheck_3721_ == 0)
{
v___x_3716_ = v___x_3691_;
v_isShared_3717_ = v_isSharedCheck_3721_;
goto v_resetjp_3715_;
}
else
{
lean_inc(v_a_3714_);
lean_dec(v___x_3691_);
v___x_3716_ = lean_box(0);
v_isShared_3717_ = v_isSharedCheck_3721_;
goto v_resetjp_3715_;
}
v_resetjp_3715_:
{
lean_object* v___x_3719_; 
if (v_isShared_3717_ == 0)
{
v___x_3719_ = v___x_3716_;
goto v_reusejp_3718_;
}
else
{
lean_object* v_reuseFailAlloc_3720_; 
v_reuseFailAlloc_3720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3720_, 0, v_a_3714_);
v___x_3719_ = v_reuseFailAlloc_3720_;
goto v_reusejp_3718_;
}
v_reusejp_3718_:
{
return v___x_3719_;
}
}
}
}
}
}
else
{
lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; 
v___x_3674_ = l_List_reverse___redArg(v_x_3670_);
v___x_3675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3675_, 0, v___x_3674_);
lean_ctor_set(v___x_3675_, 1, v___y_3672_);
v___x_3676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3676_, 0, v___x_3675_);
return v___x_3676_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(lean_object* v_rule_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_){
_start:
{
lean_object* v_ctor_3728_; lean_object* v_nfields_3729_; lean_object* v_rhs_3730_; lean_object* v___x_3732_; uint8_t v_isShared_3733_; uint8_t v_isSharedCheck_3775_; 
v_ctor_3728_ = lean_ctor_get(v_rule_3724_, 0);
v_nfields_3729_ = lean_ctor_get(v_rule_3724_, 1);
v_rhs_3730_ = lean_ctor_get(v_rule_3724_, 2);
v_isSharedCheck_3775_ = !lean_is_exclusive(v_rule_3724_);
if (v_isSharedCheck_3775_ == 0)
{
v___x_3732_ = v_rule_3724_;
v_isShared_3733_ = v_isSharedCheck_3775_;
goto v_resetjp_3731_;
}
else
{
lean_inc(v_rhs_3730_);
lean_inc(v_nfields_3729_);
lean_inc(v_ctor_3728_);
lean_dec(v_rule_3724_);
v___x_3732_ = lean_box(0);
v_isShared_3733_ = v_isSharedCheck_3775_;
goto v_resetjp_3731_;
}
v_resetjp_3731_:
{
lean_object* v___x_3734_; 
v___x_3734_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_ctor_3728_, v_a_3725_, v_a_3726_);
if (lean_ptr_tag(v___x_3734_) == 0)
{
lean_object* v_a_3735_; lean_object* v_fst_3736_; lean_object* v_snd_3737_; lean_object* v___x_3738_; 
v_a_3735_ = lean_ctor_get(v___x_3734_, 0);
lean_inc(v_a_3735_);
lean_dec_ref_known(v___x_3734_, 1);
v_fst_3736_ = lean_ctor_get(v_a_3735_, 0);
lean_inc(v_fst_3736_);
v_snd_3737_ = lean_ctor_get(v_a_3735_, 1);
lean_inc(v_snd_3737_);
lean_dec(v_a_3735_);
v___x_3738_ = l_LeanExport_dumpExpr(v_rhs_3730_, v_a_3725_, v_snd_3737_);
if (lean_ptr_tag(v___x_3738_) == 0)
{
lean_object* v_a_3739_; lean_object* v___x_3741_; uint8_t v_isShared_3742_; uint8_t v_isSharedCheck_3758_; 
v_a_3739_ = lean_ctor_get(v___x_3738_, 0);
v_isSharedCheck_3758_ = !lean_is_exclusive(v___x_3738_);
if (v_isSharedCheck_3758_ == 0)
{
v___x_3741_ = v___x_3738_;
v_isShared_3742_ = v_isSharedCheck_3758_;
goto v_resetjp_3740_;
}
else
{
lean_inc(v_a_3739_);
lean_dec(v___x_3738_);
v___x_3741_ = lean_box(0);
v_isShared_3742_ = v_isSharedCheck_3758_;
goto v_resetjp_3740_;
}
v_resetjp_3740_:
{
lean_object* v_fst_3743_; lean_object* v_snd_3744_; lean_object* v___x_3746_; uint8_t v_isShared_3747_; uint8_t v_isSharedCheck_3757_; 
v_fst_3743_ = lean_ctor_get(v_a_3739_, 0);
v_snd_3744_ = lean_ctor_get(v_a_3739_, 1);
v_isSharedCheck_3757_ = !lean_is_exclusive(v_a_3739_);
if (v_isSharedCheck_3757_ == 0)
{
v___x_3746_ = v_a_3739_;
v_isShared_3747_ = v_isSharedCheck_3757_;
goto v_resetjp_3745_;
}
else
{
lean_inc(v_snd_3744_);
lean_inc(v_fst_3743_);
lean_dec(v_a_3739_);
v___x_3746_ = lean_box(0);
v_isShared_3747_ = v_isSharedCheck_3757_;
goto v_resetjp_3745_;
}
v_resetjp_3745_:
{
lean_object* v___x_3749_; 
if (v_isShared_3733_ == 0)
{
lean_ctor_set(v___x_3732_, 2, v_fst_3743_);
lean_ctor_set(v___x_3732_, 0, v_fst_3736_);
v___x_3749_ = v___x_3732_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3756_; 
v_reuseFailAlloc_3756_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3756_, 0, v_fst_3736_);
lean_ctor_set(v_reuseFailAlloc_3756_, 1, v_nfields_3729_);
lean_ctor_set(v_reuseFailAlloc_3756_, 2, v_fst_3743_);
v___x_3749_ = v_reuseFailAlloc_3756_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
lean_object* v___x_3751_; 
if (v_isShared_3747_ == 0)
{
lean_ctor_set(v___x_3746_, 0, v___x_3749_);
v___x_3751_ = v___x_3746_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v___x_3749_);
lean_ctor_set(v_reuseFailAlloc_3755_, 1, v_snd_3744_);
v___x_3751_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3750_;
}
v_reusejp_3750_:
{
lean_object* v___x_3753_; 
if (v_isShared_3742_ == 0)
{
lean_ctor_set(v___x_3741_, 0, v___x_3751_);
v___x_3753_ = v___x_3741_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v___x_3751_);
v___x_3753_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
return v___x_3753_;
}
}
}
}
}
}
else
{
lean_object* v_a_3759_; lean_object* v___x_3761_; uint8_t v_isShared_3762_; uint8_t v_isSharedCheck_3766_; 
lean_dec(v_fst_3736_);
lean_del_object(v___x_3732_);
lean_dec(v_nfields_3729_);
v_a_3759_ = lean_ctor_get(v___x_3738_, 0);
v_isSharedCheck_3766_ = !lean_is_exclusive(v___x_3738_);
if (v_isSharedCheck_3766_ == 0)
{
v___x_3761_ = v___x_3738_;
v_isShared_3762_ = v_isSharedCheck_3766_;
goto v_resetjp_3760_;
}
else
{
lean_inc(v_a_3759_);
lean_dec(v___x_3738_);
v___x_3761_ = lean_box(0);
v_isShared_3762_ = v_isSharedCheck_3766_;
goto v_resetjp_3760_;
}
v_resetjp_3760_:
{
lean_object* v___x_3764_; 
if (v_isShared_3762_ == 0)
{
v___x_3764_ = v___x_3761_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v_a_3759_);
v___x_3764_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
return v___x_3764_;
}
}
}
}
else
{
lean_object* v_a_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3774_; 
lean_del_object(v___x_3732_);
lean_dec_ref(v_rhs_3730_);
lean_dec(v_nfields_3729_);
v_a_3767_ = lean_ctor_get(v___x_3734_, 0);
v_isSharedCheck_3774_ = !lean_is_exclusive(v___x_3734_);
if (v_isSharedCheck_3774_ == 0)
{
v___x_3769_ = v___x_3734_;
v_isShared_3770_ = v_isSharedCheck_3774_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_a_3767_);
lean_dec(v___x_3734_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3774_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
lean_object* v___x_3772_; 
if (v_isShared_3770_ == 0)
{
v___x_3772_ = v___x_3769_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3773_; 
v_reuseFailAlloc_3773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3773_, 0, v_a_3767_);
v___x_3772_ = v_reuseFailAlloc_3773_;
goto v_reusejp_3771_;
}
v_reusejp_3771_:
{
return v___x_3772_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(lean_object* v_x_3776_, lean_object* v_x_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_){
_start:
{
if (!lean_is_scalar(v_x_3776_))
{
lean_object* v_head_3784_; lean_object* v_tail_3785_; lean_object* v___x_3787_; uint8_t v_isShared_3788_; uint8_t v_isSharedCheck_3805_; 
v_head_3784_ = lean_ctor_get(v_x_3776_, 0);
v_tail_3785_ = lean_ctor_get(v_x_3776_, 1);
v_isSharedCheck_3805_ = !lean_is_exclusive(v_x_3776_);
if (v_isSharedCheck_3805_ == 0)
{
v___x_3787_ = v_x_3776_;
v_isShared_3788_ = v_isSharedCheck_3805_;
goto v_resetjp_3786_;
}
else
{
lean_inc(v_tail_3785_);
lean_inc(v_head_3784_);
lean_dec(v_x_3776_);
v___x_3787_ = lean_box(0);
v_isShared_3788_ = v_isSharedCheck_3805_;
goto v_resetjp_3786_;
}
v_resetjp_3786_:
{
lean_object* v___x_3789_; 
v___x_3789_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_head_3784_, v___y_3778_, v___y_3779_);
if (lean_ptr_tag(v___x_3789_) == 0)
{
lean_object* v_a_3790_; lean_object* v_fst_3791_; lean_object* v_snd_3792_; lean_object* v___x_3794_; 
v_a_3790_ = lean_ctor_get(v___x_3789_, 0);
lean_inc(v_a_3790_);
lean_dec_ref_known(v___x_3789_, 1);
v_fst_3791_ = lean_ctor_get(v_a_3790_, 0);
lean_inc(v_fst_3791_);
v_snd_3792_ = lean_ctor_get(v_a_3790_, 1);
lean_inc(v_snd_3792_);
lean_dec(v_a_3790_);
if (v_isShared_3788_ == 0)
{
lean_ctor_set(v___x_3787_, 1, v_x_3777_);
lean_ctor_set(v___x_3787_, 0, v_fst_3791_);
v___x_3794_ = v___x_3787_;
goto v_reusejp_3793_;
}
else
{
lean_object* v_reuseFailAlloc_3796_; 
v_reuseFailAlloc_3796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3796_, 0, v_fst_3791_);
lean_ctor_set(v_reuseFailAlloc_3796_, 1, v_x_3777_);
v___x_3794_ = v_reuseFailAlloc_3796_;
goto v_reusejp_3793_;
}
v_reusejp_3793_:
{
v_x_3776_ = v_tail_3785_;
v_x_3777_ = v___x_3794_;
v___y_3779_ = v_snd_3792_;
goto _start;
}
}
else
{
lean_object* v_a_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3804_; 
lean_del_object(v___x_3787_);
lean_dec(v_tail_3785_);
lean_dec(v_x_3777_);
v_a_3797_ = lean_ctor_get(v___x_3789_, 0);
v_isSharedCheck_3804_ = !lean_is_exclusive(v___x_3789_);
if (v_isSharedCheck_3804_ == 0)
{
v___x_3799_ = v___x_3789_;
v_isShared_3800_ = v_isSharedCheck_3804_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_a_3797_);
lean_dec(v___x_3789_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3804_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
lean_object* v___x_3802_; 
if (v_isShared_3800_ == 0)
{
v___x_3802_ = v___x_3799_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v_a_3797_);
v___x_3802_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
return v___x_3802_;
}
}
}
}
}
else
{
lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; 
v___x_3781_ = l_List_reverse___redArg(v_x_3777_);
v___x_3782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3782_, 0, v___x_3781_);
lean_ctor_set(v___x_3782_, 1, v___y_3779_);
v___x_3783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3783_, 0, v___x_3782_);
return v___x_3783_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(lean_object* v_x_3806_, lean_object* v_x_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_){
_start:
{
if (!lean_is_scalar(v_x_3806_))
{
lean_object* v_head_3814_; lean_object* v_tail_3815_; lean_object* v___x_3817_; uint8_t v_isShared_3818_; uint8_t v_isSharedCheck_3876_; 
v_head_3814_ = lean_ctor_get(v_x_3806_, 0);
v_tail_3815_ = lean_ctor_get(v_x_3806_, 1);
v_isSharedCheck_3876_ = !lean_is_exclusive(v_x_3806_);
if (v_isSharedCheck_3876_ == 0)
{
v___x_3817_ = v_x_3806_;
v_isShared_3818_ = v_isSharedCheck_3876_;
goto v_resetjp_3816_;
}
else
{
lean_inc(v_tail_3815_);
lean_inc(v_head_3814_);
lean_dec(v_x_3806_);
v___x_3817_ = lean_box(0);
v_isShared_3818_ = v_isSharedCheck_3876_;
goto v_resetjp_3816_;
}
v_resetjp_3816_:
{
lean_object* v_toConstantVal_3819_; lean_object* v_all_3820_; lean_object* v_numParams_3821_; lean_object* v_numIndices_3822_; lean_object* v_numMotives_3823_; lean_object* v_numMinors_3824_; lean_object* v_rules_3825_; uint8_t v_k_3826_; uint8_t v_isUnsafe_3827_; lean_object* v___x_3829_; uint8_t v_isShared_3830_; uint8_t v_isSharedCheck_3875_; 
v_toConstantVal_3819_ = lean_ctor_get(v_head_3814_, 0);
v_all_3820_ = lean_ctor_get(v_head_3814_, 1);
v_numParams_3821_ = lean_ctor_get(v_head_3814_, 2);
v_numIndices_3822_ = lean_ctor_get(v_head_3814_, 3);
v_numMotives_3823_ = lean_ctor_get(v_head_3814_, 4);
v_numMinors_3824_ = lean_ctor_get(v_head_3814_, 5);
v_rules_3825_ = lean_ctor_get(v_head_3814_, 6);
v_k_3826_ = lean_ctor_get_uint8(v_head_3814_, sizeof(void*)*7);
v_isUnsafe_3827_ = lean_ctor_get_uint8(v_head_3814_, sizeof(void*)*7 + 1);
v_isSharedCheck_3875_ = !lean_is_exclusive(v_head_3814_);
if (v_isSharedCheck_3875_ == 0)
{
v___x_3829_ = v_head_3814_;
v_isShared_3830_ = v_isSharedCheck_3875_;
goto v_resetjp_3828_;
}
else
{
lean_inc(v_rules_3825_);
lean_inc(v_numMinors_3824_);
lean_inc(v_numMotives_3823_);
lean_inc(v_numIndices_3822_);
lean_inc(v_numParams_3821_);
lean_inc(v_all_3820_);
lean_inc(v_toConstantVal_3819_);
lean_dec(v_head_3814_);
v___x_3829_ = lean_box(0);
v_isShared_3830_ = v_isSharedCheck_3875_;
goto v_resetjp_3828_;
}
v_resetjp_3828_:
{
lean_object* v___x_3831_; 
v___x_3831_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3819_, v___y_3808_, v___y_3809_);
if (lean_ptr_tag(v___x_3831_) == 0)
{
lean_object* v_a_3832_; lean_object* v_fst_3833_; lean_object* v_snd_3834_; lean_object* v___x_3835_; 
v_a_3832_ = lean_ctor_get(v___x_3831_, 0);
lean_inc(v_a_3832_);
lean_dec_ref_known(v___x_3831_, 1);
v_fst_3833_ = lean_ctor_get(v_a_3832_, 0);
lean_inc(v_fst_3833_);
v_snd_3834_ = lean_ctor_get(v_a_3832_, 1);
lean_inc(v_snd_3834_);
lean_dec(v_a_3832_);
v___x_3835_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3820_, v___y_3808_, v_snd_3834_);
if (lean_ptr_tag(v___x_3835_) == 0)
{
lean_object* v_a_3836_; lean_object* v_fst_3837_; lean_object* v_snd_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; 
v_a_3836_ = lean_ctor_get(v___x_3835_, 0);
lean_inc(v_a_3836_);
lean_dec_ref_known(v___x_3835_, 1);
v_fst_3837_ = lean_ctor_get(v_a_3836_, 0);
lean_inc(v_fst_3837_);
v_snd_3838_ = lean_ctor_get(v_a_3836_, 1);
lean_inc(v_snd_3838_);
lean_dec(v_a_3836_);
v___x_3839_ = lean_box(0);
v___x_3840_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_rules_3825_, v___x_3839_, v___y_3808_, v_snd_3838_);
if (lean_ptr_tag(v___x_3840_) == 0)
{
lean_object* v_a_3841_; lean_object* v_fst_3842_; lean_object* v_snd_3843_; lean_object* v___x_3845_; 
v_a_3841_ = lean_ctor_get(v___x_3840_, 0);
lean_inc(v_a_3841_);
lean_dec_ref_known(v___x_3840_, 1);
v_fst_3842_ = lean_ctor_get(v_a_3841_, 0);
lean_inc(v_fst_3842_);
v_snd_3843_ = lean_ctor_get(v_a_3841_, 1);
lean_inc(v_snd_3843_);
lean_dec(v_a_3841_);
if (v_isShared_3830_ == 0)
{
lean_ctor_set(v___x_3829_, 6, v_fst_3837_);
lean_ctor_set(v___x_3829_, 5, v_fst_3842_);
lean_ctor_set(v___x_3829_, 4, v_numParams_3821_);
lean_ctor_set(v___x_3829_, 3, v_numMotives_3823_);
lean_ctor_set(v___x_3829_, 2, v_numMinors_3824_);
lean_ctor_set(v___x_3829_, 1, v_numIndices_3822_);
lean_ctor_set(v___x_3829_, 0, v_fst_3833_);
v___x_3845_ = v___x_3829_;
goto v_reusejp_3844_;
}
else
{
lean_object* v_reuseFailAlloc_3850_; 
v_reuseFailAlloc_3850_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_3850_, 0, v_fst_3833_);
lean_ctor_set(v_reuseFailAlloc_3850_, 1, v_numIndices_3822_);
lean_ctor_set(v_reuseFailAlloc_3850_, 2, v_numMinors_3824_);
lean_ctor_set(v_reuseFailAlloc_3850_, 3, v_numMotives_3823_);
lean_ctor_set(v_reuseFailAlloc_3850_, 4, v_numParams_3821_);
lean_ctor_set(v_reuseFailAlloc_3850_, 5, v_fst_3842_);
lean_ctor_set(v_reuseFailAlloc_3850_, 6, v_fst_3837_);
v___x_3845_ = v_reuseFailAlloc_3850_;
goto v_reusejp_3844_;
}
v_reusejp_3844_:
{
lean_object* v___x_3847_; 
lean_ctor_set_uint8(v___x_3845_, sizeof(void*)*7, v_isUnsafe_3827_);
lean_ctor_set_uint8(v___x_3845_, sizeof(void*)*7 + 1, v_k_3826_);
if (v_isShared_3818_ == 0)
{
lean_ctor_set(v___x_3817_, 1, v_x_3807_);
lean_ctor_set(v___x_3817_, 0, v___x_3845_);
v___x_3847_ = v___x_3817_;
goto v_reusejp_3846_;
}
else
{
lean_object* v_reuseFailAlloc_3849_; 
v_reuseFailAlloc_3849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3849_, 0, v___x_3845_);
lean_ctor_set(v_reuseFailAlloc_3849_, 1, v_x_3807_);
v___x_3847_ = v_reuseFailAlloc_3849_;
goto v_reusejp_3846_;
}
v_reusejp_3846_:
{
v_x_3806_ = v_tail_3815_;
v_x_3807_ = v___x_3847_;
v___y_3809_ = v_snd_3843_;
goto _start;
}
}
}
else
{
lean_object* v_a_3851_; lean_object* v___x_3853_; uint8_t v_isShared_3854_; uint8_t v_isSharedCheck_3858_; 
lean_dec(v_fst_3837_);
lean_dec(v_fst_3833_);
lean_del_object(v___x_3829_);
lean_dec(v_numMinors_3824_);
lean_dec(v_numMotives_3823_);
lean_dec(v_numIndices_3822_);
lean_dec(v_numParams_3821_);
lean_del_object(v___x_3817_);
lean_dec(v_tail_3815_);
lean_dec(v_x_3807_);
v_a_3851_ = lean_ctor_get(v___x_3840_, 0);
v_isSharedCheck_3858_ = !lean_is_exclusive(v___x_3840_);
if (v_isSharedCheck_3858_ == 0)
{
v___x_3853_ = v___x_3840_;
v_isShared_3854_ = v_isSharedCheck_3858_;
goto v_resetjp_3852_;
}
else
{
lean_inc(v_a_3851_);
lean_dec(v___x_3840_);
v___x_3853_ = lean_box(0);
v_isShared_3854_ = v_isSharedCheck_3858_;
goto v_resetjp_3852_;
}
v_resetjp_3852_:
{
lean_object* v___x_3856_; 
if (v_isShared_3854_ == 0)
{
v___x_3856_ = v___x_3853_;
goto v_reusejp_3855_;
}
else
{
lean_object* v_reuseFailAlloc_3857_; 
v_reuseFailAlloc_3857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3857_, 0, v_a_3851_);
v___x_3856_ = v_reuseFailAlloc_3857_;
goto v_reusejp_3855_;
}
v_reusejp_3855_:
{
return v___x_3856_;
}
}
}
}
else
{
lean_object* v_a_3859_; lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3866_; 
lean_dec(v_fst_3833_);
lean_del_object(v___x_3829_);
lean_dec(v_rules_3825_);
lean_dec(v_numMinors_3824_);
lean_dec(v_numMotives_3823_);
lean_dec(v_numIndices_3822_);
lean_dec(v_numParams_3821_);
lean_del_object(v___x_3817_);
lean_dec(v_tail_3815_);
lean_dec(v_x_3807_);
v_a_3859_ = lean_ctor_get(v___x_3835_, 0);
v_isSharedCheck_3866_ = !lean_is_exclusive(v___x_3835_);
if (v_isSharedCheck_3866_ == 0)
{
v___x_3861_ = v___x_3835_;
v_isShared_3862_ = v_isSharedCheck_3866_;
goto v_resetjp_3860_;
}
else
{
lean_inc(v_a_3859_);
lean_dec(v___x_3835_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3866_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v___x_3864_; 
if (v_isShared_3862_ == 0)
{
v___x_3864_ = v___x_3861_;
goto v_reusejp_3863_;
}
else
{
lean_object* v_reuseFailAlloc_3865_; 
v_reuseFailAlloc_3865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3865_, 0, v_a_3859_);
v___x_3864_ = v_reuseFailAlloc_3865_;
goto v_reusejp_3863_;
}
v_reusejp_3863_:
{
return v___x_3864_;
}
}
}
}
else
{
lean_object* v_a_3867_; lean_object* v___x_3869_; uint8_t v_isShared_3870_; uint8_t v_isSharedCheck_3874_; 
lean_del_object(v___x_3829_);
lean_dec(v_rules_3825_);
lean_dec(v_numMinors_3824_);
lean_dec(v_numMotives_3823_);
lean_dec(v_numIndices_3822_);
lean_dec(v_numParams_3821_);
lean_dec(v_all_3820_);
lean_del_object(v___x_3817_);
lean_dec(v_tail_3815_);
lean_dec(v_x_3807_);
v_a_3867_ = lean_ctor_get(v___x_3831_, 0);
v_isSharedCheck_3874_ = !lean_is_exclusive(v___x_3831_);
if (v_isSharedCheck_3874_ == 0)
{
v___x_3869_ = v___x_3831_;
v_isShared_3870_ = v_isSharedCheck_3874_;
goto v_resetjp_3868_;
}
else
{
lean_inc(v_a_3867_);
lean_dec(v___x_3831_);
v___x_3869_ = lean_box(0);
v_isShared_3870_ = v_isSharedCheck_3874_;
goto v_resetjp_3868_;
}
v_resetjp_3868_:
{
lean_object* v___x_3872_; 
if (v_isShared_3870_ == 0)
{
v___x_3872_ = v___x_3869_;
goto v_reusejp_3871_;
}
else
{
lean_object* v_reuseFailAlloc_3873_; 
v_reuseFailAlloc_3873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3873_, 0, v_a_3867_);
v___x_3872_ = v_reuseFailAlloc_3873_;
goto v_reusejp_3871_;
}
v_reusejp_3871_:
{
return v___x_3872_;
}
}
}
}
}
}
else
{
lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; 
v___x_3811_ = l_List_reverse___redArg(v_x_3807_);
v___x_3812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3812_, 0, v___x_3811_);
lean_ctor_set(v___x_3812_, 1, v___y_3809_);
v___x_3813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
return v___x_3813_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(uint8_t v___x_3915_, lean_object* v_as_x27_3916_, lean_object* v_b_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_){
_start:
{
if (!lean_is_scalar(v_as_x27_3916_))
{
lean_object* v_head_3923_; lean_object* v_tail_3924_; lean_object* v_env_3925_; lean_object* v___y_3927_; lean_object* v___x_3940_; 
lean_dec_ref(v_b_3917_);
v_head_3923_ = lean_ctor_get(v_as_x27_3916_, 0);
v_tail_3924_ = lean_ctor_get(v_as_x27_3916_, 1);
v_env_3925_ = lean_ctor_get(v___y_3918_, 0);
v___x_3940_ = l_Lean_Environment_find_x3f(v_env_3925_, v_head_3923_, v___x_3915_);
if (lean_obj_tag(v___x_3940_) == 1)
{
lean_object* v_val_3941_; 
v_val_3941_ = lean_ctor_get(v___x_3940_, 0);
lean_inc(v_val_3941_);
lean_dec_ref_known(v___x_3940_, 1);
if (lean_obj_tag(v_val_3941_) == 4)
{
lean_object* v_val_3942_; lean_object* v_visitedNames_3943_; lean_object* v_visitedLevels_3944_; lean_object* v_visitedExprs_3945_; lean_object* v_visitedConstants_3946_; lean_object* v_noMDataExprs_3947_; uint8_t v_exportMData_3948_; uint8_t v_exportUnsafe_3949_; uint8_t v_ignoreMissing_3950_; lean_object* v_recursorMap_3951_; lean_object* v___x_3953_; uint8_t v_isShared_3954_; uint8_t v_isSharedCheck_3994_; 
v_val_3942_ = lean_ctor_get(v_val_3941_, 0);
lean_inc_ref(v_val_3942_);
lean_dec_ref_known(v_val_3941_, 1);
v_visitedNames_3943_ = lean_ctor_get(v___y_3919_, 0);
v_visitedLevels_3944_ = lean_ctor_get(v___y_3919_, 1);
v_visitedExprs_3945_ = lean_ctor_get(v___y_3919_, 2);
v_visitedConstants_3946_ = lean_ctor_get(v___y_3919_, 3);
v_noMDataExprs_3947_ = lean_ctor_get(v___y_3919_, 4);
v_exportMData_3948_ = lean_ctor_get_uint8(v___y_3919_, sizeof(void*)*6);
v_exportUnsafe_3949_ = lean_ctor_get_uint8(v___y_3919_, sizeof(void*)*6 + 1);
v_ignoreMissing_3950_ = lean_ctor_get_uint8(v___y_3919_, sizeof(void*)*6 + 2);
v_recursorMap_3951_ = lean_ctor_get(v___y_3919_, 5);
v_isSharedCheck_3994_ = !lean_is_exclusive(v___y_3919_);
if (v_isSharedCheck_3994_ == 0)
{
v___x_3953_ = v___y_3919_;
v_isShared_3954_ = v_isSharedCheck_3994_;
goto v_resetjp_3952_;
}
else
{
lean_inc(v_recursorMap_3951_);
lean_inc(v_noMDataExprs_3947_);
lean_inc(v_visitedConstants_3946_);
lean_inc(v_visitedExprs_3945_);
lean_inc(v_visitedLevels_3944_);
lean_inc(v_visitedNames_3943_);
lean_dec(v___y_3919_);
v___x_3953_ = lean_box(0);
v_isShared_3954_ = v_isSharedCheck_3994_;
goto v_resetjp_3952_;
}
v_resetjp_3952_:
{
lean_object* v_toConstantVal_3955_; uint8_t v_kind_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; lean_object* v___x_3960_; 
v_toConstantVal_3955_ = lean_ctor_get(v_val_3942_, 0);
lean_inc_ref(v_toConstantVal_3955_);
v_kind_3956_ = lean_ctor_get_uint8(v_val_3942_, sizeof(void*)*1);
lean_dec_ref(v_val_3942_);
v___x_3957_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4));
lean_inc(v_head_3923_);
v___x_3958_ = l_Lean_NameHashSet_insert(v_visitedConstants_3946_, v_head_3923_);
if (v_isShared_3954_ == 0)
{
lean_ctor_set(v___x_3953_, 3, v___x_3958_);
v___x_3960_ = v___x_3953_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3993_; 
v_reuseFailAlloc_3993_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3993_, 0, v_visitedNames_3943_);
lean_ctor_set(v_reuseFailAlloc_3993_, 1, v_visitedLevels_3944_);
lean_ctor_set(v_reuseFailAlloc_3993_, 2, v_visitedExprs_3945_);
lean_ctor_set(v_reuseFailAlloc_3993_, 3, v___x_3958_);
lean_ctor_set(v_reuseFailAlloc_3993_, 4, v_noMDataExprs_3947_);
lean_ctor_set(v_reuseFailAlloc_3993_, 5, v_recursorMap_3951_);
lean_ctor_set_uint8(v_reuseFailAlloc_3993_, sizeof(void*)*6, v_exportMData_3948_);
lean_ctor_set_uint8(v_reuseFailAlloc_3993_, sizeof(void*)*6 + 1, v_exportUnsafe_3949_);
lean_ctor_set_uint8(v_reuseFailAlloc_3993_, sizeof(void*)*6 + 2, v_ignoreMissing_3950_);
v___x_3960_ = v_reuseFailAlloc_3993_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
lean_object* v___x_3961_; 
v___x_3961_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3955_, v___y_3918_, v___x_3960_);
if (lean_ptr_tag(v___x_3961_) == 0)
{
lean_object* v_a_3962_; lean_object* v_fst_3963_; lean_object* v_snd_3964_; lean_object* v___x_3966_; uint8_t v_isShared_3967_; uint8_t v_isSharedCheck_3984_; 
v_a_3962_ = lean_ctor_get(v___x_3961_, 0);
lean_inc(v_a_3962_);
lean_dec_ref_known(v___x_3961_, 1);
v_fst_3963_ = lean_ctor_get(v_a_3962_, 0);
v_snd_3964_ = lean_ctor_get(v_a_3962_, 1);
v_isSharedCheck_3984_ = !lean_is_exclusive(v_a_3962_);
if (v_isSharedCheck_3984_ == 0)
{
v___x_3966_ = v_a_3962_;
v_isShared_3967_ = v_isSharedCheck_3984_;
goto v_resetjp_3965_;
}
else
{
lean_inc(v_snd_3964_);
lean_inc(v_fst_3963_);
lean_dec(v_a_3962_);
v___x_3966_ = lean_box(0);
v_isShared_3967_ = v_isSharedCheck_3984_;
goto v_resetjp_3965_;
}
v_resetjp_3965_:
{
lean_object* v___x_3968_; lean_object* v___x_3970_; 
v___x_3968_ = l___private_LeanExport_Basic_0__Lean_QuotKind_spelling(v_kind_3956_);
if (v_isShared_3967_ == 0)
{
lean_ctor_set_tag(v___x_3966_, 4);
lean_ctor_set(v___x_3966_, 1, v___x_3968_);
v___x_3970_ = v___x_3966_;
goto v_reusejp_3969_;
}
else
{
lean_object* v_reuseFailAlloc_3983_; 
v_reuseFailAlloc_3983_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3983_, 0, v_fst_3963_);
lean_ctor_set(v_reuseFailAlloc_3983_, 1, v___x_3968_);
v___x_3970_ = v_reuseFailAlloc_3983_;
goto v_reusejp_3969_;
}
v_reusejp_3969_:
{
lean_object* v___x_3971_; 
v___x_3971_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3970_, v___y_3918_, v_snd_3964_);
if (lean_ptr_tag(v___x_3971_) == 0)
{
lean_object* v_a_3972_; lean_object* v_snd_3973_; 
v_a_3972_ = lean_ctor_get(v___x_3971_, 0);
lean_inc(v_a_3972_);
lean_dec_ref_known(v___x_3971_, 1);
v_snd_3973_ = lean_ctor_get(v_a_3972_, 1);
lean_inc(v_snd_3973_);
lean_dec(v_a_3972_);
v_as_x27_3916_ = v_tail_3924_;
v_b_3917_ = v___x_3957_;
v___y_3919_ = v_snd_3973_;
goto _start;
}
else
{
lean_object* v_a_3975_; lean_object* v___x_3977_; uint8_t v_isShared_3978_; uint8_t v_isSharedCheck_3982_; 
v_a_3975_ = lean_ctor_get(v___x_3971_, 0);
v_isSharedCheck_3982_ = !lean_is_exclusive(v___x_3971_);
if (v_isSharedCheck_3982_ == 0)
{
v___x_3977_ = v___x_3971_;
v_isShared_3978_ = v_isSharedCheck_3982_;
goto v_resetjp_3976_;
}
else
{
lean_inc(v_a_3975_);
lean_dec(v___x_3971_);
v___x_3977_ = lean_box(0);
v_isShared_3978_ = v_isSharedCheck_3982_;
goto v_resetjp_3976_;
}
v_resetjp_3976_:
{
lean_object* v___x_3980_; 
if (v_isShared_3978_ == 0)
{
v___x_3980_ = v___x_3977_;
goto v_reusejp_3979_;
}
else
{
lean_object* v_reuseFailAlloc_3981_; 
v_reuseFailAlloc_3981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3981_, 0, v_a_3975_);
v___x_3980_ = v_reuseFailAlloc_3981_;
goto v_reusejp_3979_;
}
v_reusejp_3979_:
{
return v___x_3980_;
}
}
}
}
}
}
else
{
lean_object* v_a_3985_; lean_object* v___x_3987_; uint8_t v_isShared_3988_; uint8_t v_isSharedCheck_3992_; 
v_a_3985_ = lean_ctor_get(v___x_3961_, 0);
v_isSharedCheck_3992_ = !lean_is_exclusive(v___x_3961_);
if (v_isSharedCheck_3992_ == 0)
{
v___x_3987_ = v___x_3961_;
v_isShared_3988_ = v_isSharedCheck_3992_;
goto v_resetjp_3986_;
}
else
{
lean_inc(v_a_3985_);
lean_dec(v___x_3961_);
v___x_3987_ = lean_box(0);
v_isShared_3988_ = v_isSharedCheck_3992_;
goto v_resetjp_3986_;
}
v_resetjp_3986_:
{
lean_object* v___x_3990_; 
if (v_isShared_3988_ == 0)
{
v___x_3990_ = v___x_3987_;
goto v_reusejp_3989_;
}
else
{
lean_object* v_reuseFailAlloc_3991_; 
v_reuseFailAlloc_3991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3991_, 0, v_a_3985_);
v___x_3990_ = v_reuseFailAlloc_3991_;
goto v_reusejp_3989_;
}
v_reusejp_3989_:
{
return v___x_3990_;
}
}
}
}
}
}
else
{
lean_dec(v_val_3941_);
v___y_3927_ = v___y_3919_;
goto v___jp_3926_;
}
}
else
{
lean_dec(v___x_3940_);
v___y_3927_ = v___y_3919_;
goto v___jp_3926_;
}
v___jp_3926_:
{
uint8_t v_ignoreMissing_3928_; 
v_ignoreMissing_3928_ = lean_ctor_get_uint8(v___y_3927_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_3928_ == 0)
{
lean_object* v___x_3929_; uint8_t v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; 
lean_dec_ref(v___y_3927_);
v___x_3929_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
v___x_3930_ = 1;
lean_inc(v_head_3923_);
v___x_3931_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_head_3923_, v___x_3930_);
v___x_3932_ = lean_string_append(v___x_3929_, v___x_3931_);
lean_dec_ref(v___x_3931_);
v___x_3933_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_3934_ = lean_string_append(v___x_3932_, v___x_3933_);
v___x_3935_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_3935_, 0, v___x_3934_);
v___x_3936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3936_, 0, v___x_3935_);
return v___x_3936_;
}
else
{
lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; 
v___x_3937_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3));
v___x_3938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3938_, 0, v___x_3937_);
lean_ctor_set(v___x_3938_, 1, v___y_3927_);
v___x_3939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3939_, 0, v___x_3938_);
return v___x_3939_;
}
}
}
else
{
lean_object* v___x_3921_; lean_object* v___x_3922_; 
v___x_3921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3921_, 0, v_b_3917_);
lean_ctor_set(v___x_3921_, 1, v___y_3919_);
v___x_3922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3922_, 0, v___x_3921_);
return v___x_3922_;
}
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__13(void){
_start:
{
lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; 
v___x_3997_ = l_Lean_NameSet_empty;
v___x_3998_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_3999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3999_, 0, v___x_3998_);
lean_ctor_set(v___x_3999_, 1, v___x_3997_);
return v___x_3999_;
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__14(void){
_start:
{
lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; 
v___x_4000_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__13, &l_LeanExport_dumpConstant___closed__13_once, _init_l_LeanExport_dumpConstant___closed__13);
v___x_4001_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4002_, 0, v___x_4001_);
lean_ctor_set(v___x_4002_, 1, v___x_4000_);
return v___x_4002_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; 
v___x_4005_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__1));
v___x_4006_ = lean_unsigned_to_nat(11u);
v___x_4007_ = lean_unsigned_to_nat(317u);
v___x_4008_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4009_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4010_ = l_mkPanicMessageWithDecl(v___x_4009_, v___x_4008_, v___x_4007_, v___x_4006_, v___x_4005_);
return v___x_4010_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; 
v___x_4012_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3));
v___x_4013_ = lean_unsigned_to_nat(6u);
v___x_4014_ = lean_unsigned_to_nat(305u);
v___x_4015_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4016_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4017_ = l_mkPanicMessageWithDecl(v___x_4016_, v___x_4015_, v___x_4014_, v___x_4013_, v___x_4012_);
return v___x_4017_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(uint8_t v___x_4018_, lean_object* v_val_4019_, lean_object* v_as_x27_4020_, lean_object* v_b_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_){
_start:
{
if (!lean_is_scalar(v_as_x27_4020_))
{
lean_object* v_head_4027_; lean_object* v_tail_4028_; lean_object* v___y_4030_; lean_object* v_snd_4061_; lean_object* v_fst_4062_; lean_object* v_fst_4063_; lean_object* v_snd_4064_; lean_object* v___y_4066_; lean_object* v_toConstantVal_4067_; lean_object* v_ctors_4068_; uint8_t v___y_4069_; lean_object* v___y_4148_; lean_object* v_env_4159_; lean_object* v___x_4160_; 
v_head_4027_ = lean_ctor_get(v_as_x27_4020_, 0);
v_tail_4028_ = lean_ctor_get(v_as_x27_4020_, 1);
v_snd_4061_ = lean_ctor_get(v_b_4021_, 1);
lean_inc(v_snd_4061_);
v_fst_4062_ = lean_ctor_get(v_b_4021_, 0);
lean_inc(v_fst_4062_);
lean_dec_ref(v_b_4021_);
v_fst_4063_ = lean_ctor_get(v_snd_4061_, 0);
lean_inc(v_fst_4063_);
v_snd_4064_ = lean_ctor_get(v_snd_4061_, 1);
lean_inc(v_snd_4064_);
lean_dec(v_snd_4061_);
v_env_4159_ = lean_ctor_get(v___y_4022_, 0);
v___x_4160_ = l_Lean_Environment_find_x3f(v_env_4159_, v_head_4027_, v___x_4018_);
if (!lean_is_scalar(v___x_4160_))
{
lean_object* v_val_4163_; 
v_val_4163_ = lean_ctor_get(v___x_4160_, 0);
lean_inc(v_val_4163_);
lean_dec_ref_known(v___x_4160_, 1);
v___y_4148_ = v_val_4163_;
goto v___jp_4147_;
}
else
{
lean_object* v___x_4161_; lean_object* v___x_4162_; 
v___x_4161_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_4162_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_4161_);
v___y_4148_ = v___x_4162_;
goto v___jp_4147_;
}
v___jp_4029_:
{
if (lean_ptr_tag(v___y_4030_) == 0)
{
lean_object* v_a_4031_; lean_object* v___x_4033_; uint8_t v_isShared_4034_; uint8_t v_isSharedCheck_4052_; 
v_a_4031_ = lean_ctor_get(v___y_4030_, 0);
v_isSharedCheck_4052_ = !lean_is_exclusive(v___y_4030_);
if (v_isSharedCheck_4052_ == 0)
{
v___x_4033_ = v___y_4030_;
v_isShared_4034_ = v_isSharedCheck_4052_;
goto v_resetjp_4032_;
}
else
{
lean_inc(v_a_4031_);
lean_dec(v___y_4030_);
v___x_4033_ = lean_box(0);
v_isShared_4034_ = v_isSharedCheck_4052_;
goto v_resetjp_4032_;
}
v_resetjp_4032_:
{
lean_object* v_fst_4035_; 
v_fst_4035_ = lean_ctor_get(v_a_4031_, 0);
lean_inc(v_fst_4035_);
if (lean_obj_tag(v_fst_4035_) == 0)
{
lean_object* v_snd_4036_; lean_object* v___x_4038_; uint8_t v_isShared_4039_; uint8_t v_isSharedCheck_4047_; 
v_snd_4036_ = lean_ctor_get(v_a_4031_, 1);
v_isSharedCheck_4047_ = !lean_is_exclusive(v_a_4031_);
if (v_isSharedCheck_4047_ == 0)
{
lean_object* v_unused_4048_; 
v_unused_4048_ = lean_ctor_get(v_a_4031_, 0);
lean_dec(v_unused_4048_);
v___x_4038_ = v_a_4031_;
v_isShared_4039_ = v_isSharedCheck_4047_;
goto v_resetjp_4037_;
}
else
{
lean_inc(v_snd_4036_);
lean_dec(v_a_4031_);
v___x_4038_ = lean_box(0);
v_isShared_4039_ = v_isSharedCheck_4047_;
goto v_resetjp_4037_;
}
v_resetjp_4037_:
{
lean_object* v_a_4040_; lean_object* v___x_4042_; 
v_a_4040_ = lean_ctor_get(v_fst_4035_, 0);
lean_inc(v_a_4040_);
lean_dec_ref_known(v_fst_4035_, 1);
if (v_isShared_4039_ == 0)
{
lean_ctor_set(v___x_4038_, 0, v_a_4040_);
v___x_4042_ = v___x_4038_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4046_; 
v_reuseFailAlloc_4046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4046_, 0, v_a_4040_);
lean_ctor_set(v_reuseFailAlloc_4046_, 1, v_snd_4036_);
v___x_4042_ = v_reuseFailAlloc_4046_;
goto v_reusejp_4041_;
}
v_reusejp_4041_:
{
lean_object* v___x_4044_; 
if (v_isShared_4034_ == 0)
{
lean_ctor_set(v___x_4033_, 0, v___x_4042_);
v___x_4044_ = v___x_4033_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4045_; 
v_reuseFailAlloc_4045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4045_, 0, v___x_4042_);
v___x_4044_ = v_reuseFailAlloc_4045_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
return v___x_4044_;
}
}
}
}
else
{
lean_object* v_snd_4049_; lean_object* v_a_4050_; 
lean_del_object(v___x_4033_);
v_snd_4049_ = lean_ctor_get(v_a_4031_, 1);
lean_inc(v_snd_4049_);
lean_dec(v_a_4031_);
v_a_4050_ = lean_ctor_get(v_fst_4035_, 0);
lean_inc(v_a_4050_);
lean_dec_ref_known(v_fst_4035_, 1);
v_as_x27_4020_ = v_tail_4028_;
v_b_4021_ = v_a_4050_;
v___y_4023_ = v_snd_4049_;
goto _start;
}
}
}
else
{
lean_object* v_a_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4060_; 
v_a_4053_ = lean_ctor_get(v___y_4030_, 0);
v_isSharedCheck_4060_ = !lean_is_exclusive(v___y_4030_);
if (v_isSharedCheck_4060_ == 0)
{
v___x_4055_ = v___y_4030_;
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_a_4053_);
lean_dec(v___y_4030_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v___x_4058_; 
if (v_isShared_4056_ == 0)
{
v___x_4058_ = v___x_4055_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_a_4053_);
v___x_4058_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
return v___x_4058_;
}
}
}
}
v___jp_4065_:
{
lean_object* v___x_4070_; lean_object* v___x_4071_; 
v___x_4070_ = lean_array_push(v_fst_4062_, v___y_4066_);
v___x_4071_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_4069_, v___x_4018_, v_ctors_4068_, v_fst_4063_, v___y_4022_, v___y_4023_);
lean_dec(v_ctors_4068_);
if (lean_ptr_tag(v___x_4071_) == 0)
{
lean_object* v_a_4072_; lean_object* v_snd_4073_; lean_object* v_fst_4074_; lean_object* v___x_4076_; uint8_t v_isShared_4077_; uint8_t v_isSharedCheck_4138_; 
v_a_4072_ = lean_ctor_get(v___x_4071_, 0);
lean_inc(v_a_4072_);
lean_dec_ref_known(v___x_4071_, 1);
v_snd_4073_ = lean_ctor_get(v_a_4072_, 1);
v_fst_4074_ = lean_ctor_get(v_a_4072_, 0);
v_isSharedCheck_4138_ = !lean_is_exclusive(v_a_4072_);
if (v_isSharedCheck_4138_ == 0)
{
v___x_4076_ = v_a_4072_;
v_isShared_4077_ = v_isSharedCheck_4138_;
goto v_resetjp_4075_;
}
else
{
lean_inc(v_snd_4073_);
lean_inc(v_fst_4074_);
lean_dec(v_a_4072_);
v___x_4076_ = lean_box(0);
v_isShared_4077_ = v_isSharedCheck_4138_;
goto v_resetjp_4075_;
}
v_resetjp_4075_:
{
lean_object* v_visitedNames_4078_; lean_object* v_visitedLevels_4079_; lean_object* v_visitedExprs_4080_; lean_object* v_visitedConstants_4081_; lean_object* v_noMDataExprs_4082_; uint8_t v_exportMData_4083_; uint8_t v_exportUnsafe_4084_; uint8_t v_ignoreMissing_4085_; lean_object* v_recursorMap_4086_; lean_object* v___x_4088_; uint8_t v_isShared_4089_; uint8_t v_isSharedCheck_4137_; 
v_visitedNames_4078_ = lean_ctor_get(v_snd_4073_, 0);
v_visitedLevels_4079_ = lean_ctor_get(v_snd_4073_, 1);
v_visitedExprs_4080_ = lean_ctor_get(v_snd_4073_, 2);
v_visitedConstants_4081_ = lean_ctor_get(v_snd_4073_, 3);
v_noMDataExprs_4082_ = lean_ctor_get(v_snd_4073_, 4);
v_exportMData_4083_ = lean_ctor_get_uint8(v_snd_4073_, sizeof(void*)*6);
v_exportUnsafe_4084_ = lean_ctor_get_uint8(v_snd_4073_, sizeof(void*)*6 + 1);
v_ignoreMissing_4085_ = lean_ctor_get_uint8(v_snd_4073_, sizeof(void*)*6 + 2);
v_recursorMap_4086_ = lean_ctor_get(v_snd_4073_, 5);
v_isSharedCheck_4137_ = !lean_is_exclusive(v_snd_4073_);
if (v_isSharedCheck_4137_ == 0)
{
v___x_4088_ = v_snd_4073_;
v_isShared_4089_ = v_isSharedCheck_4137_;
goto v_resetjp_4087_;
}
else
{
lean_inc(v_recursorMap_4086_);
lean_inc(v_noMDataExprs_4082_);
lean_inc(v_visitedConstants_4081_);
lean_inc(v_visitedExprs_4080_);
lean_inc(v_visitedLevels_4079_);
lean_inc(v_visitedNames_4078_);
lean_dec(v_snd_4073_);
v___x_4088_ = lean_box(0);
v_isShared_4089_ = v_isSharedCheck_4137_;
goto v_resetjp_4087_;
}
v_resetjp_4087_:
{
lean_object* v_type_4090_; lean_object* v___x_4091_; lean_object* v___x_4093_; 
v_type_4090_ = lean_ctor_get(v_toConstantVal_4067_, 2);
lean_inc_ref(v_type_4090_);
lean_dec_ref(v_toConstantVal_4067_);
lean_inc(v_head_4027_);
v___x_4091_ = l_Lean_NameHashSet_insert(v_visitedConstants_4081_, v_head_4027_);
if (v_isShared_4089_ == 0)
{
lean_ctor_set(v___x_4088_, 3, v___x_4091_);
v___x_4093_ = v___x_4088_;
goto v_reusejp_4092_;
}
else
{
lean_object* v_reuseFailAlloc_4136_; 
v_reuseFailAlloc_4136_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4136_, 0, v_visitedNames_4078_);
lean_ctor_set(v_reuseFailAlloc_4136_, 1, v_visitedLevels_4079_);
lean_ctor_set(v_reuseFailAlloc_4136_, 2, v_visitedExprs_4080_);
lean_ctor_set(v_reuseFailAlloc_4136_, 3, v___x_4091_);
lean_ctor_set(v_reuseFailAlloc_4136_, 4, v_noMDataExprs_4082_);
lean_ctor_set(v_reuseFailAlloc_4136_, 5, v_recursorMap_4086_);
lean_ctor_set_uint8(v_reuseFailAlloc_4136_, sizeof(void*)*6, v_exportMData_4083_);
lean_ctor_set_uint8(v_reuseFailAlloc_4136_, sizeof(void*)*6 + 1, v_exportUnsafe_4084_);
lean_ctor_set_uint8(v_reuseFailAlloc_4136_, sizeof(void*)*6 + 2, v_ignoreMissing_4085_);
v___x_4093_ = v_reuseFailAlloc_4136_;
goto v_reusejp_4092_;
}
v_reusejp_4092_:
{
lean_object* v___x_4094_; 
v___x_4094_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4090_, v___y_4022_, v___x_4093_);
if (lean_ptr_tag(v___x_4094_) == 0)
{
lean_object* v_a_4095_; lean_object* v_snd_4096_; lean_object* v___x_4098_; uint8_t v_isShared_4099_; uint8_t v_isSharedCheck_4126_; 
v_a_4095_ = lean_ctor_get(v___x_4094_, 0);
lean_inc(v_a_4095_);
lean_dec_ref_known(v___x_4094_, 1);
v_snd_4096_ = lean_ctor_get(v_a_4095_, 1);
v_isSharedCheck_4126_ = !lean_is_exclusive(v_a_4095_);
if (v_isSharedCheck_4126_ == 0)
{
lean_object* v_unused_4127_; 
v_unused_4127_ = lean_ctor_get(v_a_4095_, 0);
lean_dec(v_unused_4127_);
v___x_4098_ = v_a_4095_;
v_isShared_4099_ = v_isSharedCheck_4126_;
goto v_resetjp_4097_;
}
else
{
lean_inc(v_snd_4096_);
lean_dec(v_a_4095_);
v___x_4098_ = lean_box(0);
v_isShared_4099_ = v_isSharedCheck_4126_;
goto v_resetjp_4097_;
}
v_resetjp_4097_:
{
lean_object* v_toConstantVal_4100_; lean_object* v_recursorMap_4101_; lean_object* v_name_4102_; lean_object* v___x_4103_; 
v_toConstantVal_4100_ = lean_ctor_get(v_val_4019_, 0);
v_recursorMap_4101_ = lean_ctor_get(v_snd_4096_, 5);
v_name_4102_ = lean_ctor_get(v_toConstantVal_4100_, 0);
v___x_4103_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_recursorMap_4101_, v_name_4102_);
if (lean_obj_tag(v___x_4103_) == 1)
{
lean_object* v_val_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4108_; 
v_val_4104_ = lean_ctor_get(v___x_4103_, 0);
lean_inc(v_val_4104_);
lean_dec_ref_known(v___x_4103_, 1);
v___x_4105_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__0));
v___x_4106_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___x_4105_, v_snd_4064_, v_val_4104_);
if (v_isShared_4099_ == 0)
{
lean_ctor_set(v___x_4098_, 1, v___x_4106_);
lean_ctor_set(v___x_4098_, 0, v_fst_4074_);
v___x_4108_ = v___x_4098_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4113_; 
v_reuseFailAlloc_4113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4113_, 0, v_fst_4074_);
lean_ctor_set(v_reuseFailAlloc_4113_, 1, v___x_4106_);
v___x_4108_ = v_reuseFailAlloc_4113_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
lean_object* v___x_4110_; 
if (v_isShared_4077_ == 0)
{
lean_ctor_set(v___x_4076_, 1, v___x_4108_);
lean_ctor_set(v___x_4076_, 0, v___x_4070_);
v___x_4110_ = v___x_4076_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v___x_4070_);
lean_ctor_set(v_reuseFailAlloc_4112_, 1, v___x_4108_);
v___x_4110_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
v_as_x27_4020_ = v_tail_4028_;
v_b_4021_ = v___x_4110_;
v___y_4023_ = v_snd_4096_;
goto _start;
}
}
}
else
{
lean_object* v___x_4114_; lean_object* v___x_4115_; uint8_t v___x_4116_; 
lean_dec(v___x_4103_);
v___x_4114_ = lean_array_get_size(v_fst_4074_);
v___x_4115_ = lean_unsigned_to_nat(0u);
v___x_4116_ = lean_nat_dec_eq(v___x_4114_, v___x_4115_);
if (v___x_4116_ == 0)
{
lean_object* v___x_4117_; lean_object* v___x_4118_; 
lean_del_object(v___x_4098_);
lean_del_object(v___x_4076_);
lean_dec(v_fst_4074_);
lean_dec_ref(v___x_4070_);
lean_dec(v_snd_4064_);
v___x_4117_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2);
v___x_4118_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_4117_, v___y_4022_, v_snd_4096_);
v___y_4030_ = v___x_4118_;
goto v___jp_4029_;
}
else
{
lean_object* v___x_4120_; 
if (v_isShared_4099_ == 0)
{
lean_ctor_set(v___x_4098_, 1, v_snd_4064_);
lean_ctor_set(v___x_4098_, 0, v_fst_4074_);
v___x_4120_ = v___x_4098_;
goto v_reusejp_4119_;
}
else
{
lean_object* v_reuseFailAlloc_4125_; 
v_reuseFailAlloc_4125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4125_, 0, v_fst_4074_);
lean_ctor_set(v_reuseFailAlloc_4125_, 1, v_snd_4064_);
v___x_4120_ = v_reuseFailAlloc_4125_;
goto v_reusejp_4119_;
}
v_reusejp_4119_:
{
lean_object* v___x_4122_; 
if (v_isShared_4077_ == 0)
{
lean_ctor_set(v___x_4076_, 1, v___x_4120_);
lean_ctor_set(v___x_4076_, 0, v___x_4070_);
v___x_4122_ = v___x_4076_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4124_; 
v_reuseFailAlloc_4124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4124_, 0, v___x_4070_);
lean_ctor_set(v_reuseFailAlloc_4124_, 1, v___x_4120_);
v___x_4122_ = v_reuseFailAlloc_4124_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
v_as_x27_4020_ = v_tail_4028_;
v_b_4021_ = v___x_4122_;
v___y_4023_ = v_snd_4096_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_a_4128_; lean_object* v___x_4130_; uint8_t v_isShared_4131_; uint8_t v_isSharedCheck_4135_; 
lean_del_object(v___x_4076_);
lean_dec(v_fst_4074_);
lean_dec_ref(v___x_4070_);
lean_dec(v_snd_4064_);
v_a_4128_ = lean_ctor_get(v___x_4094_, 0);
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4094_);
if (v_isSharedCheck_4135_ == 0)
{
v___x_4130_ = v___x_4094_;
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
else
{
lean_inc(v_a_4128_);
lean_dec(v___x_4094_);
v___x_4130_ = lean_box(0);
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
v_resetjp_4129_:
{
lean_object* v___x_4133_; 
if (v_isShared_4131_ == 0)
{
v___x_4133_ = v___x_4130_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_a_4128_);
v___x_4133_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
return v___x_4133_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4139_; lean_object* v___x_4141_; uint8_t v_isShared_4142_; uint8_t v_isSharedCheck_4146_; 
lean_dec_ref(v___x_4070_);
lean_dec_ref(v_toConstantVal_4067_);
lean_dec(v_snd_4064_);
v_a_4139_ = lean_ctor_get(v___x_4071_, 0);
v_isSharedCheck_4146_ = !lean_is_exclusive(v___x_4071_);
if (v_isSharedCheck_4146_ == 0)
{
v___x_4141_ = v___x_4071_;
v_isShared_4142_ = v_isSharedCheck_4146_;
goto v_resetjp_4140_;
}
else
{
lean_inc(v_a_4139_);
lean_dec(v___x_4071_);
v___x_4141_ = lean_box(0);
v_isShared_4142_ = v_isSharedCheck_4146_;
goto v_resetjp_4140_;
}
v_resetjp_4140_:
{
lean_object* v___x_4144_; 
if (v_isShared_4142_ == 0)
{
v___x_4144_ = v___x_4141_;
goto v_reusejp_4143_;
}
else
{
lean_object* v_reuseFailAlloc_4145_; 
v_reuseFailAlloc_4145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4145_, 0, v_a_4139_);
v___x_4144_ = v_reuseFailAlloc_4145_;
goto v_reusejp_4143_;
}
v_reusejp_4143_:
{
return v___x_4144_;
}
}
}
}
v___jp_4147_:
{
lean_object* v___x_4149_; uint8_t v_isUnsafe_4150_; 
v___x_4149_ = l_Lean_ConstantInfo_inductiveVal_x21(v___y_4148_);
lean_dec_ref(v___y_4148_);
v_isUnsafe_4150_ = lean_ctor_get_uint8(v___x_4149_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4150_ == 0)
{
lean_object* v_toConstantVal_4151_; lean_object* v_ctors_4152_; uint8_t v___x_4153_; 
v_toConstantVal_4151_ = lean_ctor_get(v___x_4149_, 0);
lean_inc_ref(v_toConstantVal_4151_);
v_ctors_4152_ = lean_ctor_get(v___x_4149_, 4);
lean_inc(v_ctors_4152_);
v___x_4153_ = 1;
v___y_4066_ = v___x_4149_;
v_toConstantVal_4067_ = v_toConstantVal_4151_;
v_ctors_4068_ = v_ctors_4152_;
v___y_4069_ = v___x_4153_;
goto v___jp_4065_;
}
else
{
uint8_t v_exportUnsafe_4154_; 
v_exportUnsafe_4154_ = lean_ctor_get_uint8(v___y_4023_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_4154_ == 0)
{
lean_object* v___x_4155_; lean_object* v___x_4156_; 
lean_dec_ref(v___x_4149_);
lean_dec(v_snd_4064_);
lean_dec(v_fst_4063_);
lean_dec(v_fst_4062_);
v___x_4155_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4);
v___x_4156_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_4155_, v___y_4022_, v___y_4023_);
v___y_4030_ = v___x_4156_;
goto v___jp_4029_;
}
else
{
lean_object* v_toConstantVal_4157_; lean_object* v_ctors_4158_; 
v_toConstantVal_4157_ = lean_ctor_get(v___x_4149_, 0);
lean_inc_ref(v_toConstantVal_4157_);
v_ctors_4158_ = lean_ctor_get(v___x_4149_, 4);
lean_inc(v_ctors_4158_);
v___y_4066_ = v___x_4149_;
v_toConstantVal_4067_ = v_toConstantVal_4157_;
v_ctors_4068_ = v_ctors_4158_;
v___y_4069_ = v_exportUnsafe_4154_;
goto v___jp_4065_;
}
}
}
}
else
{
lean_object* v___x_4025_; lean_object* v___x_4026_; 
v___x_4025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4025_, 0, v_b_4021_);
lean_ctor_set(v___x_4025_, 1, v___y_4023_);
v___x_4026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4026_, 0, v___x_4025_);
return v___x_4026_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(lean_object* v_as_4164_, size_t v_sz_4165_, size_t v_i_4166_, lean_object* v_b_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_){
_start:
{
uint8_t v___x_4171_; 
v___x_4171_ = lean_usize_dec_lt(v_i_4166_, v_sz_4165_);
if (v___x_4171_ == 0)
{
lean_object* v___x_4172_; lean_object* v___x_4173_; 
v___x_4172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4172_, 0, v_b_4167_);
lean_ctor_set(v___x_4172_, 1, v___y_4169_);
v___x_4173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4173_, 0, v___x_4172_);
return v___x_4173_;
}
else
{
lean_object* v_visitedNames_4174_; lean_object* v_visitedLevels_4175_; lean_object* v_visitedExprs_4176_; lean_object* v_visitedConstants_4177_; lean_object* v_noMDataExprs_4178_; uint8_t v_exportMData_4179_; uint8_t v_exportUnsafe_4180_; uint8_t v_ignoreMissing_4181_; lean_object* v_recursorMap_4182_; lean_object* v___x_4184_; uint8_t v_isShared_4185_; uint8_t v_isSharedCheck_4201_; 
v_visitedNames_4174_ = lean_ctor_get(v___y_4169_, 0);
v_visitedLevels_4175_ = lean_ctor_get(v___y_4169_, 1);
v_visitedExprs_4176_ = lean_ctor_get(v___y_4169_, 2);
v_visitedConstants_4177_ = lean_ctor_get(v___y_4169_, 3);
v_noMDataExprs_4178_ = lean_ctor_get(v___y_4169_, 4);
v_exportMData_4179_ = lean_ctor_get_uint8(v___y_4169_, sizeof(void*)*6);
v_exportUnsafe_4180_ = lean_ctor_get_uint8(v___y_4169_, sizeof(void*)*6 + 1);
v_ignoreMissing_4181_ = lean_ctor_get_uint8(v___y_4169_, sizeof(void*)*6 + 2);
v_recursorMap_4182_ = lean_ctor_get(v___y_4169_, 5);
v_isSharedCheck_4201_ = !lean_is_exclusive(v___y_4169_);
if (v_isSharedCheck_4201_ == 0)
{
v___x_4184_ = v___y_4169_;
v_isShared_4185_ = v_isSharedCheck_4201_;
goto v_resetjp_4183_;
}
else
{
lean_inc(v_recursorMap_4182_);
lean_inc(v_noMDataExprs_4178_);
lean_inc(v_visitedConstants_4177_);
lean_inc(v_visitedExprs_4176_);
lean_inc(v_visitedLevels_4175_);
lean_inc(v_visitedNames_4174_);
lean_dec(v___y_4169_);
v___x_4184_ = lean_box(0);
v_isShared_4185_ = v_isSharedCheck_4201_;
goto v_resetjp_4183_;
}
v_resetjp_4183_:
{
lean_object* v_a_4186_; lean_object* v_toConstantVal_4187_; lean_object* v_name_4188_; lean_object* v_type_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4193_; 
v_a_4186_ = lean_array_uget_borrowed(v_as_4164_, v_i_4166_);
v_toConstantVal_4187_ = lean_ctor_get(v_a_4186_, 0);
v_name_4188_ = lean_ctor_get(v_toConstantVal_4187_, 0);
v_type_4189_ = lean_ctor_get(v_toConstantVal_4187_, 2);
v___x_4190_ = lean_box(0);
lean_inc(v_name_4188_);
v___x_4191_ = l_Lean_NameHashSet_insert(v_visitedConstants_4177_, v_name_4188_);
if (v_isShared_4185_ == 0)
{
lean_ctor_set(v___x_4184_, 3, v___x_4191_);
v___x_4193_ = v___x_4184_;
goto v_reusejp_4192_;
}
else
{
lean_object* v_reuseFailAlloc_4200_; 
v_reuseFailAlloc_4200_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4200_, 0, v_visitedNames_4174_);
lean_ctor_set(v_reuseFailAlloc_4200_, 1, v_visitedLevels_4175_);
lean_ctor_set(v_reuseFailAlloc_4200_, 2, v_visitedExprs_4176_);
lean_ctor_set(v_reuseFailAlloc_4200_, 3, v___x_4191_);
lean_ctor_set(v_reuseFailAlloc_4200_, 4, v_noMDataExprs_4178_);
lean_ctor_set(v_reuseFailAlloc_4200_, 5, v_recursorMap_4182_);
lean_ctor_set_uint8(v_reuseFailAlloc_4200_, sizeof(void*)*6, v_exportMData_4179_);
lean_ctor_set_uint8(v_reuseFailAlloc_4200_, sizeof(void*)*6 + 1, v_exportUnsafe_4180_);
lean_ctor_set_uint8(v_reuseFailAlloc_4200_, sizeof(void*)*6 + 2, v_ignoreMissing_4181_);
v___x_4193_ = v_reuseFailAlloc_4200_;
goto v_reusejp_4192_;
}
v_reusejp_4192_:
{
lean_object* v___x_4194_; 
lean_inc_ref(v_type_4189_);
v___x_4194_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4189_, v___y_4168_, v___x_4193_);
if (lean_ptr_tag(v___x_4194_) == 0)
{
lean_object* v_a_4195_; lean_object* v_snd_4196_; size_t v___x_4197_; size_t v___x_4198_; 
v_a_4195_ = lean_ctor_get(v___x_4194_, 0);
lean_inc(v_a_4195_);
lean_dec_ref_known(v___x_4194_, 1);
v_snd_4196_ = lean_ctor_get(v_a_4195_, 1);
lean_inc(v_snd_4196_);
lean_dec(v_a_4195_);
v___x_4197_ = ((size_t)1ULL);
v___x_4198_ = lean_usize_add(v_i_4166_, v___x_4197_);
v_i_4166_ = v___x_4198_;
v_b_4167_ = v___x_4190_;
v___y_4169_ = v_snd_4196_;
goto _start;
}
else
{
return v___x_4194_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(lean_object* v_as_x27_4202_, lean_object* v_b_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_){
_start:
{
if (!lean_is_scalar(v_as_x27_4202_))
{
lean_object* v_head_4209_; lean_object* v_tail_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; 
v_head_4209_ = lean_ctor_get(v_as_x27_4202_, 0);
v_tail_4210_ = lean_ctor_get(v_as_x27_4202_, 1);
v___x_4211_ = lean_box(0);
lean_inc(v_head_4209_);
v___x_4212_ = l_LeanExport_dumpConstant(v_head_4209_, v___y_4204_, v___y_4205_);
if (lean_ptr_tag(v___x_4212_) == 0)
{
lean_object* v_a_4213_; lean_object* v_snd_4214_; 
v_a_4213_ = lean_ctor_get(v___x_4212_, 0);
lean_inc(v_a_4213_);
lean_dec_ref_known(v___x_4212_, 1);
v_snd_4214_ = lean_ctor_get(v_a_4213_, 1);
lean_inc(v_snd_4214_);
lean_dec(v_a_4213_);
v_as_x27_4202_ = v_tail_4210_;
v_b_4203_ = v___x_4211_;
v___y_4205_ = v_snd_4214_;
goto _start;
}
else
{
return v___x_4212_;
}
}
else
{
lean_object* v___x_4207_; lean_object* v___x_4208_; 
v___x_4207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4207_, 0, v_b_4203_);
lean_ctor_set(v___x_4207_, 1, v___y_4205_);
v___x_4208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4208_, 0, v___x_4207_);
return v___x_4208_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant(lean_object* v_c_4216_, lean_object* v_a_4217_, lean_object* v_a_4218_){
_start:
{
lean_object* v___y_4225_; lean_object* v___y_4226_; lean_object* v___y_4227_; lean_object* v_fst_4228_; lean_object* v_snd_4229_; lean_object* v_env_4280_; uint8_t v___x_4281_; lean_object* v___x_4282_; 
v_env_4280_ = lean_ctor_get(v_a_4217_, 0);
v___x_4281_ = 0;
v___x_4282_ = l_Lean_Environment_find_x3f(v_env_4280_, v_c_4216_, v___x_4281_);
if (lean_obj_tag(v___x_4282_) == 1)
{
lean_object* v_val_4283_; uint8_t v___x_4608_; 
v_val_4283_ = lean_ctor_get(v___x_4282_, 0);
lean_inc(v_val_4283_);
lean_dec_ref_known(v___x_4282_, 1);
v___x_4608_ = l_Lean_ConstantInfo_isUnsafe(v_val_4283_);
if (v___x_4608_ == 0)
{
uint8_t v___x_4609_; 
v___x_4609_ = l_Lean_ConstantInfo_isPartial(v_val_4283_);
if (v___x_4609_ == 0)
{
goto v___jp_4284_;
}
else
{
goto v___jp_4606_;
}
}
else
{
goto v___jp_4606_;
}
v___jp_4284_:
{
lean_object* v_visitedNames_4285_; lean_object* v_visitedLevels_4286_; lean_object* v_visitedExprs_4287_; lean_object* v_visitedConstants_4288_; lean_object* v_noMDataExprs_4289_; uint8_t v_exportMData_4290_; uint8_t v_exportUnsafe_4291_; uint8_t v_ignoreMissing_4292_; lean_object* v_recursorMap_4293_; uint8_t v___x_4294_; 
v_visitedNames_4285_ = lean_ctor_get(v_a_4218_, 0);
v_visitedLevels_4286_ = lean_ctor_get(v_a_4218_, 1);
v_visitedExprs_4287_ = lean_ctor_get(v_a_4218_, 2);
v_visitedConstants_4288_ = lean_ctor_get(v_a_4218_, 3);
v_noMDataExprs_4289_ = lean_ctor_get(v_a_4218_, 4);
v_exportMData_4290_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*6);
v_exportUnsafe_4291_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*6 + 1);
v_ignoreMissing_4292_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*6 + 2);
v_recursorMap_4293_ = lean_ctor_get(v_a_4218_, 5);
v___x_4294_ = l_Lean_NameHashSet_contains(v_visitedConstants_4288_, v_c_4216_);
if (v___x_4294_ == 0)
{
lean_object* v___x_4296_; uint8_t v_isShared_4297_; uint8_t v_isSharedCheck_4599_; 
lean_inc(v_recursorMap_4293_);
lean_inc_ref(v_noMDataExprs_4289_);
lean_inc_ref(v_visitedConstants_4288_);
lean_inc_ref(v_visitedExprs_4287_);
lean_inc_ref(v_visitedLevels_4286_);
lean_inc_ref(v_visitedNames_4285_);
v_isSharedCheck_4599_ = !lean_is_exclusive(v_a_4218_);
if (v_isSharedCheck_4599_ == 0)
{
lean_object* v_unused_4600_; lean_object* v_unused_4601_; lean_object* v_unused_4602_; lean_object* v_unused_4603_; lean_object* v_unused_4604_; lean_object* v_unused_4605_; 
v_unused_4600_ = lean_ctor_get(v_a_4218_, 5);
lean_dec(v_unused_4600_);
v_unused_4601_ = lean_ctor_get(v_a_4218_, 4);
lean_dec(v_unused_4601_);
v_unused_4602_ = lean_ctor_get(v_a_4218_, 3);
lean_dec(v_unused_4602_);
v_unused_4603_ = lean_ctor_get(v_a_4218_, 2);
lean_dec(v_unused_4603_);
v_unused_4604_ = lean_ctor_get(v_a_4218_, 1);
lean_dec(v_unused_4604_);
v_unused_4605_ = lean_ctor_get(v_a_4218_, 0);
lean_dec(v_unused_4605_);
v___x_4296_ = v_a_4218_;
v_isShared_4297_ = v_isSharedCheck_4599_;
goto v_resetjp_4295_;
}
else
{
lean_dec(v_a_4218_);
v___x_4296_ = lean_box(0);
v_isShared_4297_ = v_isSharedCheck_4599_;
goto v_resetjp_4295_;
}
v_resetjp_4295_:
{
lean_object* v___x_4298_; lean_object* v___x_4300_; 
v___x_4298_ = l_Lean_NameHashSet_insert(v_visitedConstants_4288_, v_c_4216_);
if (v_isShared_4297_ == 0)
{
lean_ctor_set(v___x_4296_, 3, v___x_4298_);
v___x_4300_ = v___x_4296_;
goto v_reusejp_4299_;
}
else
{
lean_object* v_reuseFailAlloc_4598_; 
v_reuseFailAlloc_4598_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4598_, 0, v_visitedNames_4285_);
lean_ctor_set(v_reuseFailAlloc_4598_, 1, v_visitedLevels_4286_);
lean_ctor_set(v_reuseFailAlloc_4598_, 2, v_visitedExprs_4287_);
lean_ctor_set(v_reuseFailAlloc_4598_, 3, v___x_4298_);
lean_ctor_set(v_reuseFailAlloc_4598_, 4, v_noMDataExprs_4289_);
lean_ctor_set(v_reuseFailAlloc_4598_, 5, v_recursorMap_4293_);
lean_ctor_set_uint8(v_reuseFailAlloc_4598_, sizeof(void*)*6, v_exportMData_4290_);
lean_ctor_set_uint8(v_reuseFailAlloc_4598_, sizeof(void*)*6 + 1, v_exportUnsafe_4291_);
lean_ctor_set_uint8(v_reuseFailAlloc_4598_, sizeof(void*)*6 + 2, v_ignoreMissing_4292_);
v___x_4300_ = v_reuseFailAlloc_4598_;
goto v_reusejp_4299_;
}
v_reusejp_4299_:
{
switch(lean_obj_tag(v_val_4283_))
{
case 0:
{
lean_object* v_val_4301_; lean_object* v_toConstantVal_4302_; uint8_t v_isUnsafe_4303_; lean_object* v___x_4305_; uint8_t v_isShared_4306_; uint8_t v_isSharedCheck_4327_; 
v_val_4301_ = lean_ctor_get(v_val_4283_, 0);
lean_inc_ref(v_val_4301_);
lean_dec_ref_known(v_val_4283_, 1);
v_toConstantVal_4302_ = lean_ctor_get(v_val_4301_, 0);
v_isUnsafe_4303_ = lean_ctor_get_uint8(v_val_4301_, sizeof(void*)*1);
v_isSharedCheck_4327_ = !lean_is_exclusive(v_val_4301_);
if (v_isSharedCheck_4327_ == 0)
{
v___x_4305_ = v_val_4301_;
v_isShared_4306_ = v_isSharedCheck_4327_;
goto v_resetjp_4304_;
}
else
{
lean_inc(v_toConstantVal_4302_);
lean_dec(v_val_4301_);
v___x_4305_ = lean_box(0);
v_isShared_4306_ = v_isSharedCheck_4327_;
goto v_resetjp_4304_;
}
v_resetjp_4304_:
{
lean_object* v_type_4307_; lean_object* v___x_4308_; 
v_type_4307_ = lean_ctor_get(v_toConstantVal_4302_, 2);
lean_inc_ref(v_type_4307_);
v___x_4308_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4307_, v_a_4217_, v___x_4300_);
if (lean_ptr_tag(v___x_4308_) == 0)
{
lean_object* v_a_4309_; lean_object* v_snd_4310_; lean_object* v___x_4311_; 
v_a_4309_ = lean_ctor_get(v___x_4308_, 0);
lean_inc(v_a_4309_);
lean_dec_ref_known(v___x_4308_, 1);
v_snd_4310_ = lean_ctor_get(v_a_4309_, 1);
lean_inc(v_snd_4310_);
lean_dec(v_a_4309_);
v___x_4311_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4302_, v_a_4217_, v_snd_4310_);
if (lean_ptr_tag(v___x_4311_) == 0)
{
lean_object* v_a_4312_; lean_object* v_fst_4313_; lean_object* v_snd_4314_; lean_object* v___x_4316_; 
v_a_4312_ = lean_ctor_get(v___x_4311_, 0);
lean_inc(v_a_4312_);
lean_dec_ref_known(v___x_4311_, 1);
v_fst_4313_ = lean_ctor_get(v_a_4312_, 0);
lean_inc(v_fst_4313_);
v_snd_4314_ = lean_ctor_get(v_a_4312_, 1);
lean_inc(v_snd_4314_);
lean_dec(v_a_4312_);
if (v_isShared_4306_ == 0)
{
lean_ctor_set(v___x_4305_, 0, v_fst_4313_);
v___x_4316_ = v___x_4305_;
goto v_reusejp_4315_;
}
else
{
lean_object* v_reuseFailAlloc_4318_; 
v_reuseFailAlloc_4318_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4318_, 0, v_fst_4313_);
lean_ctor_set_uint8(v_reuseFailAlloc_4318_, sizeof(void*)*1, v_isUnsafe_4303_);
v___x_4316_ = v_reuseFailAlloc_4318_;
goto v_reusejp_4315_;
}
v_reusejp_4315_:
{
lean_object* v___x_4317_; 
v___x_4317_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4316_, v_a_4217_, v_snd_4314_);
return v___x_4317_;
}
}
else
{
lean_object* v_a_4319_; lean_object* v___x_4321_; uint8_t v_isShared_4322_; uint8_t v_isSharedCheck_4326_; 
lean_del_object(v___x_4305_);
v_a_4319_ = lean_ctor_get(v___x_4311_, 0);
v_isSharedCheck_4326_ = !lean_is_exclusive(v___x_4311_);
if (v_isSharedCheck_4326_ == 0)
{
v___x_4321_ = v___x_4311_;
v_isShared_4322_ = v_isSharedCheck_4326_;
goto v_resetjp_4320_;
}
else
{
lean_inc(v_a_4319_);
lean_dec(v___x_4311_);
v___x_4321_ = lean_box(0);
v_isShared_4322_ = v_isSharedCheck_4326_;
goto v_resetjp_4320_;
}
v_resetjp_4320_:
{
lean_object* v___x_4324_; 
if (v_isShared_4322_ == 0)
{
v___x_4324_ = v___x_4321_;
goto v_reusejp_4323_;
}
else
{
lean_object* v_reuseFailAlloc_4325_; 
v_reuseFailAlloc_4325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4325_, 0, v_a_4319_);
v___x_4324_ = v_reuseFailAlloc_4325_;
goto v_reusejp_4323_;
}
v_reusejp_4323_:
{
return v___x_4324_;
}
}
}
}
else
{
lean_del_object(v___x_4305_);
lean_dec_ref(v_toConstantVal_4302_);
return v___x_4308_;
}
}
}
case 1:
{
lean_object* v_val_4328_; lean_object* v_toConstantVal_4329_; lean_object* v_value_4330_; lean_object* v_hints_4331_; uint8_t v_safety_4332_; lean_object* v_all_4333_; lean_object* v_type_4334_; lean_object* v___x_4335_; 
v_val_4328_ = lean_ctor_get(v_val_4283_, 0);
lean_inc_ref(v_val_4328_);
lean_dec_ref_known(v_val_4283_, 1);
v_toConstantVal_4329_ = lean_ctor_get(v_val_4328_, 0);
lean_inc_ref(v_toConstantVal_4329_);
v_value_4330_ = lean_ctor_get(v_val_4328_, 1);
lean_inc_ref(v_value_4330_);
v_hints_4331_ = lean_ctor_get(v_val_4328_, 2);
lean_inc(v_hints_4331_);
v_safety_4332_ = lean_ctor_get_uint8(v_val_4328_, sizeof(void*)*4);
v_all_4333_ = lean_ctor_get(v_val_4328_, 3);
lean_inc(v_all_4333_);
lean_dec_ref(v_val_4328_);
v_type_4334_ = lean_ctor_get(v_toConstantVal_4329_, 2);
lean_inc_ref(v_type_4334_);
v___x_4335_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4334_, v_a_4217_, v___x_4300_);
if (lean_ptr_tag(v___x_4335_) == 0)
{
lean_object* v_a_4336_; lean_object* v_snd_4337_; lean_object* v___x_4338_; 
v_a_4336_ = lean_ctor_get(v___x_4335_, 0);
lean_inc(v_a_4336_);
lean_dec_ref_known(v___x_4335_, 1);
v_snd_4337_ = lean_ctor_get(v_a_4336_, 1);
lean_inc(v_snd_4337_);
lean_dec(v_a_4336_);
lean_inc_ref(v_value_4330_);
v___x_4338_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4330_, v_a_4217_, v_snd_4337_);
if (lean_ptr_tag(v___x_4338_) == 0)
{
lean_object* v_a_4339_; lean_object* v_snd_4340_; lean_object* v___x_4341_; 
v_a_4339_ = lean_ctor_get(v___x_4338_, 0);
lean_inc(v_a_4339_);
lean_dec_ref_known(v___x_4338_, 1);
v_snd_4340_ = lean_ctor_get(v_a_4339_, 1);
lean_inc(v_snd_4340_);
lean_dec(v_a_4339_);
v___x_4341_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4329_, v_a_4217_, v_snd_4340_);
if (lean_ptr_tag(v___x_4341_) == 0)
{
lean_object* v_a_4342_; lean_object* v_fst_4343_; lean_object* v_snd_4344_; lean_object* v___x_4345_; 
v_a_4342_ = lean_ctor_get(v___x_4341_, 0);
lean_inc(v_a_4342_);
lean_dec_ref_known(v___x_4341_, 1);
v_fst_4343_ = lean_ctor_get(v_a_4342_, 0);
lean_inc(v_fst_4343_);
v_snd_4344_ = lean_ctor_get(v_a_4342_, 1);
lean_inc(v_snd_4344_);
lean_dec(v_a_4342_);
v___x_4345_ = l_LeanExport_dumpExpr(v_value_4330_, v_a_4217_, v_snd_4344_);
if (lean_ptr_tag(v___x_4345_) == 0)
{
lean_object* v_a_4346_; lean_object* v_fst_4347_; lean_object* v_snd_4348_; lean_object* v___x_4349_; 
v_a_4346_ = lean_ctor_get(v___x_4345_, 0);
lean_inc(v_a_4346_);
lean_dec_ref_known(v___x_4345_, 1);
v_fst_4347_ = lean_ctor_get(v_a_4346_, 0);
lean_inc(v_fst_4347_);
v_snd_4348_ = lean_ctor_get(v_a_4346_, 1);
lean_inc(v_snd_4348_);
lean_dec(v_a_4346_);
v___x_4349_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4333_, v_a_4217_, v_snd_4348_);
if (lean_ptr_tag(v___x_4349_) == 0)
{
lean_object* v_a_4350_; lean_object* v_fst_4351_; lean_object* v_snd_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; 
v_a_4350_ = lean_ctor_get(v___x_4349_, 0);
lean_inc(v_a_4350_);
lean_dec_ref_known(v___x_4349_, 1);
v_fst_4351_ = lean_ctor_get(v_a_4350_, 0);
lean_inc(v_fst_4351_);
v_snd_4352_ = lean_ctor_get(v_a_4350_, 1);
lean_inc(v_snd_4352_);
lean_dec(v_a_4350_);
v___x_4353_ = l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec(v_hints_4331_);
lean_dec(v_hints_4331_);
v___x_4354_ = l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling(v_safety_4332_);
v___x_4355_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_4355_, 0, v_fst_4343_);
lean_ctor_set(v___x_4355_, 1, v_fst_4347_);
lean_ctor_set(v___x_4355_, 2, v___x_4353_);
lean_ctor_set(v___x_4355_, 3, v___x_4354_);
lean_ctor_set(v___x_4355_, 4, v_fst_4351_);
v___x_4356_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4355_, v_a_4217_, v_snd_4352_);
return v___x_4356_;
}
else
{
lean_object* v_a_4357_; lean_object* v___x_4359_; uint8_t v_isShared_4360_; uint8_t v_isSharedCheck_4364_; 
lean_dec(v_fst_4347_);
lean_dec(v_fst_4343_);
lean_dec(v_hints_4331_);
v_a_4357_ = lean_ctor_get(v___x_4349_, 0);
v_isSharedCheck_4364_ = !lean_is_exclusive(v___x_4349_);
if (v_isSharedCheck_4364_ == 0)
{
v___x_4359_ = v___x_4349_;
v_isShared_4360_ = v_isSharedCheck_4364_;
goto v_resetjp_4358_;
}
else
{
lean_inc(v_a_4357_);
lean_dec(v___x_4349_);
v___x_4359_ = lean_box(0);
v_isShared_4360_ = v_isSharedCheck_4364_;
goto v_resetjp_4358_;
}
v_resetjp_4358_:
{
lean_object* v___x_4362_; 
if (v_isShared_4360_ == 0)
{
v___x_4362_ = v___x_4359_;
goto v_reusejp_4361_;
}
else
{
lean_object* v_reuseFailAlloc_4363_; 
v_reuseFailAlloc_4363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4363_, 0, v_a_4357_);
v___x_4362_ = v_reuseFailAlloc_4363_;
goto v_reusejp_4361_;
}
v_reusejp_4361_:
{
return v___x_4362_;
}
}
}
}
else
{
lean_object* v_a_4365_; lean_object* v___x_4367_; uint8_t v_isShared_4368_; uint8_t v_isSharedCheck_4372_; 
lean_dec(v_fst_4343_);
lean_dec(v_all_4333_);
lean_dec(v_hints_4331_);
v_a_4365_ = lean_ctor_get(v___x_4345_, 0);
v_isSharedCheck_4372_ = !lean_is_exclusive(v___x_4345_);
if (v_isSharedCheck_4372_ == 0)
{
v___x_4367_ = v___x_4345_;
v_isShared_4368_ = v_isSharedCheck_4372_;
goto v_resetjp_4366_;
}
else
{
lean_inc(v_a_4365_);
lean_dec(v___x_4345_);
v___x_4367_ = lean_box(0);
v_isShared_4368_ = v_isSharedCheck_4372_;
goto v_resetjp_4366_;
}
v_resetjp_4366_:
{
lean_object* v___x_4370_; 
if (v_isShared_4368_ == 0)
{
v___x_4370_ = v___x_4367_;
goto v_reusejp_4369_;
}
else
{
lean_object* v_reuseFailAlloc_4371_; 
v_reuseFailAlloc_4371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4371_, 0, v_a_4365_);
v___x_4370_ = v_reuseFailAlloc_4371_;
goto v_reusejp_4369_;
}
v_reusejp_4369_:
{
return v___x_4370_;
}
}
}
}
else
{
lean_object* v_a_4373_; lean_object* v___x_4375_; uint8_t v_isShared_4376_; uint8_t v_isSharedCheck_4380_; 
lean_dec(v_all_4333_);
lean_dec(v_hints_4331_);
lean_dec_ref(v_value_4330_);
v_a_4373_ = lean_ctor_get(v___x_4341_, 0);
v_isSharedCheck_4380_ = !lean_is_exclusive(v___x_4341_);
if (v_isSharedCheck_4380_ == 0)
{
v___x_4375_ = v___x_4341_;
v_isShared_4376_ = v_isSharedCheck_4380_;
goto v_resetjp_4374_;
}
else
{
lean_inc(v_a_4373_);
lean_dec(v___x_4341_);
v___x_4375_ = lean_box(0);
v_isShared_4376_ = v_isSharedCheck_4380_;
goto v_resetjp_4374_;
}
v_resetjp_4374_:
{
lean_object* v___x_4378_; 
if (v_isShared_4376_ == 0)
{
v___x_4378_ = v___x_4375_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4379_; 
v_reuseFailAlloc_4379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4379_, 0, v_a_4373_);
v___x_4378_ = v_reuseFailAlloc_4379_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
return v___x_4378_;
}
}
}
}
else
{
lean_dec(v_all_4333_);
lean_dec(v_hints_4331_);
lean_dec_ref(v_value_4330_);
lean_dec_ref(v_toConstantVal_4329_);
return v___x_4338_;
}
}
else
{
lean_dec(v_all_4333_);
lean_dec(v_hints_4331_);
lean_dec_ref(v_value_4330_);
lean_dec_ref(v_toConstantVal_4329_);
return v___x_4335_;
}
}
case 2:
{
lean_object* v_val_4381_; lean_object* v_toConstantVal_4382_; lean_object* v_value_4383_; lean_object* v_all_4384_; lean_object* v___x_4386_; uint8_t v_isShared_4387_; uint8_t v_isSharedCheck_4435_; 
v_val_4381_ = lean_ctor_get(v_val_4283_, 0);
lean_inc_ref(v_val_4381_);
lean_dec_ref_known(v_val_4283_, 1);
v_toConstantVal_4382_ = lean_ctor_get(v_val_4381_, 0);
v_value_4383_ = lean_ctor_get(v_val_4381_, 1);
v_all_4384_ = lean_ctor_get(v_val_4381_, 2);
v_isSharedCheck_4435_ = !lean_is_exclusive(v_val_4381_);
if (v_isSharedCheck_4435_ == 0)
{
v___x_4386_ = v_val_4381_;
v_isShared_4387_ = v_isSharedCheck_4435_;
goto v_resetjp_4385_;
}
else
{
lean_inc(v_all_4384_);
lean_inc(v_value_4383_);
lean_inc(v_toConstantVal_4382_);
lean_dec(v_val_4381_);
v___x_4386_ = lean_box(0);
v_isShared_4387_ = v_isSharedCheck_4435_;
goto v_resetjp_4385_;
}
v_resetjp_4385_:
{
lean_object* v_type_4388_; lean_object* v___x_4389_; 
v_type_4388_ = lean_ctor_get(v_toConstantVal_4382_, 2);
lean_inc_ref(v_type_4388_);
v___x_4389_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4388_, v_a_4217_, v___x_4300_);
if (lean_ptr_tag(v___x_4389_) == 0)
{
lean_object* v_a_4390_; lean_object* v_snd_4391_; lean_object* v___x_4392_; 
v_a_4390_ = lean_ctor_get(v___x_4389_, 0);
lean_inc(v_a_4390_);
lean_dec_ref_known(v___x_4389_, 1);
v_snd_4391_ = lean_ctor_get(v_a_4390_, 1);
lean_inc(v_snd_4391_);
lean_dec(v_a_4390_);
lean_inc_ref(v_value_4383_);
v___x_4392_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4383_, v_a_4217_, v_snd_4391_);
if (lean_ptr_tag(v___x_4392_) == 0)
{
lean_object* v_a_4393_; lean_object* v_snd_4394_; lean_object* v___x_4395_; 
v_a_4393_ = lean_ctor_get(v___x_4392_, 0);
lean_inc(v_a_4393_);
lean_dec_ref_known(v___x_4392_, 1);
v_snd_4394_ = lean_ctor_get(v_a_4393_, 1);
lean_inc(v_snd_4394_);
lean_dec(v_a_4393_);
v___x_4395_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4382_, v_a_4217_, v_snd_4394_);
if (lean_ptr_tag(v___x_4395_) == 0)
{
lean_object* v_a_4396_; lean_object* v_fst_4397_; lean_object* v_snd_4398_; lean_object* v___x_4399_; 
v_a_4396_ = lean_ctor_get(v___x_4395_, 0);
lean_inc(v_a_4396_);
lean_dec_ref_known(v___x_4395_, 1);
v_fst_4397_ = lean_ctor_get(v_a_4396_, 0);
lean_inc(v_fst_4397_);
v_snd_4398_ = lean_ctor_get(v_a_4396_, 1);
lean_inc(v_snd_4398_);
lean_dec(v_a_4396_);
v___x_4399_ = l_LeanExport_dumpExpr(v_value_4383_, v_a_4217_, v_snd_4398_);
if (lean_ptr_tag(v___x_4399_) == 0)
{
lean_object* v_a_4400_; lean_object* v_fst_4401_; lean_object* v_snd_4402_; lean_object* v___x_4403_; 
v_a_4400_ = lean_ctor_get(v___x_4399_, 0);
lean_inc(v_a_4400_);
lean_dec_ref_known(v___x_4399_, 1);
v_fst_4401_ = lean_ctor_get(v_a_4400_, 0);
lean_inc(v_fst_4401_);
v_snd_4402_ = lean_ctor_get(v_a_4400_, 1);
lean_inc(v_snd_4402_);
lean_dec(v_a_4400_);
v___x_4403_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4384_, v_a_4217_, v_snd_4402_);
if (lean_ptr_tag(v___x_4403_) == 0)
{
lean_object* v_a_4404_; lean_object* v_fst_4405_; lean_object* v_snd_4406_; lean_object* v___x_4408_; 
v_a_4404_ = lean_ctor_get(v___x_4403_, 0);
lean_inc(v_a_4404_);
lean_dec_ref_known(v___x_4403_, 1);
v_fst_4405_ = lean_ctor_get(v_a_4404_, 0);
lean_inc(v_fst_4405_);
v_snd_4406_ = lean_ctor_get(v_a_4404_, 1);
lean_inc(v_snd_4406_);
lean_dec(v_a_4404_);
if (v_isShared_4387_ == 0)
{
lean_ctor_set_tag(v___x_4386_, 2);
lean_ctor_set(v___x_4386_, 2, v_fst_4405_);
lean_ctor_set(v___x_4386_, 1, v_fst_4401_);
lean_ctor_set(v___x_4386_, 0, v_fst_4397_);
v___x_4408_ = v___x_4386_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4410_; 
v_reuseFailAlloc_4410_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4410_, 0, v_fst_4397_);
lean_ctor_set(v_reuseFailAlloc_4410_, 1, v_fst_4401_);
lean_ctor_set(v_reuseFailAlloc_4410_, 2, v_fst_4405_);
v___x_4408_ = v_reuseFailAlloc_4410_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
lean_object* v___x_4409_; 
v___x_4409_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4408_, v_a_4217_, v_snd_4406_);
return v___x_4409_;
}
}
else
{
lean_object* v_a_4411_; lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4418_; 
lean_dec(v_fst_4401_);
lean_dec(v_fst_4397_);
lean_del_object(v___x_4386_);
v_a_4411_ = lean_ctor_get(v___x_4403_, 0);
v_isSharedCheck_4418_ = !lean_is_exclusive(v___x_4403_);
if (v_isSharedCheck_4418_ == 0)
{
v___x_4413_ = v___x_4403_;
v_isShared_4414_ = v_isSharedCheck_4418_;
goto v_resetjp_4412_;
}
else
{
lean_inc(v_a_4411_);
lean_dec(v___x_4403_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4418_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
lean_object* v___x_4416_; 
if (v_isShared_4414_ == 0)
{
v___x_4416_ = v___x_4413_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4417_; 
v_reuseFailAlloc_4417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4417_, 0, v_a_4411_);
v___x_4416_ = v_reuseFailAlloc_4417_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
return v___x_4416_;
}
}
}
}
else
{
lean_object* v_a_4419_; lean_object* v___x_4421_; uint8_t v_isShared_4422_; uint8_t v_isSharedCheck_4426_; 
lean_dec(v_fst_4397_);
lean_del_object(v___x_4386_);
lean_dec(v_all_4384_);
v_a_4419_ = lean_ctor_get(v___x_4399_, 0);
v_isSharedCheck_4426_ = !lean_is_exclusive(v___x_4399_);
if (v_isSharedCheck_4426_ == 0)
{
v___x_4421_ = v___x_4399_;
v_isShared_4422_ = v_isSharedCheck_4426_;
goto v_resetjp_4420_;
}
else
{
lean_inc(v_a_4419_);
lean_dec(v___x_4399_);
v___x_4421_ = lean_box(0);
v_isShared_4422_ = v_isSharedCheck_4426_;
goto v_resetjp_4420_;
}
v_resetjp_4420_:
{
lean_object* v___x_4424_; 
if (v_isShared_4422_ == 0)
{
v___x_4424_ = v___x_4421_;
goto v_reusejp_4423_;
}
else
{
lean_object* v_reuseFailAlloc_4425_; 
v_reuseFailAlloc_4425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4425_, 0, v_a_4419_);
v___x_4424_ = v_reuseFailAlloc_4425_;
goto v_reusejp_4423_;
}
v_reusejp_4423_:
{
return v___x_4424_;
}
}
}
}
else
{
lean_object* v_a_4427_; lean_object* v___x_4429_; uint8_t v_isShared_4430_; uint8_t v_isSharedCheck_4434_; 
lean_del_object(v___x_4386_);
lean_dec(v_all_4384_);
lean_dec_ref(v_value_4383_);
v_a_4427_ = lean_ctor_get(v___x_4395_, 0);
v_isSharedCheck_4434_ = !lean_is_exclusive(v___x_4395_);
if (v_isSharedCheck_4434_ == 0)
{
v___x_4429_ = v___x_4395_;
v_isShared_4430_ = v_isSharedCheck_4434_;
goto v_resetjp_4428_;
}
else
{
lean_inc(v_a_4427_);
lean_dec(v___x_4395_);
v___x_4429_ = lean_box(0);
v_isShared_4430_ = v_isSharedCheck_4434_;
goto v_resetjp_4428_;
}
v_resetjp_4428_:
{
lean_object* v___x_4432_; 
if (v_isShared_4430_ == 0)
{
v___x_4432_ = v___x_4429_;
goto v_reusejp_4431_;
}
else
{
lean_object* v_reuseFailAlloc_4433_; 
v_reuseFailAlloc_4433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4433_, 0, v_a_4427_);
v___x_4432_ = v_reuseFailAlloc_4433_;
goto v_reusejp_4431_;
}
v_reusejp_4431_:
{
return v___x_4432_;
}
}
}
}
else
{
lean_del_object(v___x_4386_);
lean_dec(v_all_4384_);
lean_dec_ref(v_value_4383_);
lean_dec_ref(v_toConstantVal_4382_);
return v___x_4392_;
}
}
else
{
lean_del_object(v___x_4386_);
lean_dec(v_all_4384_);
lean_dec_ref(v_value_4383_);
lean_dec_ref(v_toConstantVal_4382_);
return v___x_4389_;
}
}
}
case 3:
{
lean_object* v_val_4436_; lean_object* v_toConstantVal_4437_; lean_object* v_value_4438_; uint8_t v_isUnsafe_4439_; lean_object* v_all_4440_; lean_object* v___x_4442_; uint8_t v_isShared_4443_; uint8_t v_isSharedCheck_4491_; 
v_val_4436_ = lean_ctor_get(v_val_4283_, 0);
lean_inc_ref(v_val_4436_);
lean_dec_ref_known(v_val_4283_, 1);
v_toConstantVal_4437_ = lean_ctor_get(v_val_4436_, 0);
v_value_4438_ = lean_ctor_get(v_val_4436_, 1);
v_isUnsafe_4439_ = lean_ctor_get_uint8(v_val_4436_, sizeof(void*)*3);
v_all_4440_ = lean_ctor_get(v_val_4436_, 2);
v_isSharedCheck_4491_ = !lean_is_exclusive(v_val_4436_);
if (v_isSharedCheck_4491_ == 0)
{
v___x_4442_ = v_val_4436_;
v_isShared_4443_ = v_isSharedCheck_4491_;
goto v_resetjp_4441_;
}
else
{
lean_inc(v_all_4440_);
lean_inc(v_value_4438_);
lean_inc(v_toConstantVal_4437_);
lean_dec(v_val_4436_);
v___x_4442_ = lean_box(0);
v_isShared_4443_ = v_isSharedCheck_4491_;
goto v_resetjp_4441_;
}
v_resetjp_4441_:
{
lean_object* v_type_4444_; lean_object* v___x_4445_; 
v_type_4444_ = lean_ctor_get(v_toConstantVal_4437_, 2);
lean_inc_ref(v_type_4444_);
v___x_4445_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4444_, v_a_4217_, v___x_4300_);
if (lean_ptr_tag(v___x_4445_) == 0)
{
lean_object* v_a_4446_; lean_object* v_snd_4447_; lean_object* v___x_4448_; 
v_a_4446_ = lean_ctor_get(v___x_4445_, 0);
lean_inc(v_a_4446_);
lean_dec_ref_known(v___x_4445_, 1);
v_snd_4447_ = lean_ctor_get(v_a_4446_, 1);
lean_inc(v_snd_4447_);
lean_dec(v_a_4446_);
lean_inc_ref(v_value_4438_);
v___x_4448_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4438_, v_a_4217_, v_snd_4447_);
if (lean_ptr_tag(v___x_4448_) == 0)
{
lean_object* v_a_4449_; lean_object* v_snd_4450_; lean_object* v___x_4451_; 
v_a_4449_ = lean_ctor_get(v___x_4448_, 0);
lean_inc(v_a_4449_);
lean_dec_ref_known(v___x_4448_, 1);
v_snd_4450_ = lean_ctor_get(v_a_4449_, 1);
lean_inc(v_snd_4450_);
lean_dec(v_a_4449_);
v___x_4451_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4437_, v_a_4217_, v_snd_4450_);
if (lean_ptr_tag(v___x_4451_) == 0)
{
lean_object* v_a_4452_; lean_object* v_fst_4453_; lean_object* v_snd_4454_; lean_object* v___x_4455_; 
v_a_4452_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_a_4452_);
lean_dec_ref_known(v___x_4451_, 1);
v_fst_4453_ = lean_ctor_get(v_a_4452_, 0);
lean_inc(v_fst_4453_);
v_snd_4454_ = lean_ctor_get(v_a_4452_, 1);
lean_inc(v_snd_4454_);
lean_dec(v_a_4452_);
v___x_4455_ = l_LeanExport_dumpExpr(v_value_4438_, v_a_4217_, v_snd_4454_);
if (lean_ptr_tag(v___x_4455_) == 0)
{
lean_object* v_a_4456_; lean_object* v_fst_4457_; lean_object* v_snd_4458_; lean_object* v___x_4459_; 
v_a_4456_ = lean_ctor_get(v___x_4455_, 0);
lean_inc(v_a_4456_);
lean_dec_ref_known(v___x_4455_, 1);
v_fst_4457_ = lean_ctor_get(v_a_4456_, 0);
lean_inc(v_fst_4457_);
v_snd_4458_ = lean_ctor_get(v_a_4456_, 1);
lean_inc(v_snd_4458_);
lean_dec(v_a_4456_);
v___x_4459_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4440_, v_a_4217_, v_snd_4458_);
if (lean_ptr_tag(v___x_4459_) == 0)
{
lean_object* v_a_4460_; lean_object* v_fst_4461_; lean_object* v_snd_4462_; lean_object* v___x_4464_; 
v_a_4460_ = lean_ctor_get(v___x_4459_, 0);
lean_inc(v_a_4460_);
lean_dec_ref_known(v___x_4459_, 1);
v_fst_4461_ = lean_ctor_get(v_a_4460_, 0);
lean_inc(v_fst_4461_);
v_snd_4462_ = lean_ctor_get(v_a_4460_, 1);
lean_inc(v_snd_4462_);
lean_dec(v_a_4460_);
if (v_isShared_4443_ == 0)
{
lean_ctor_set_tag(v___x_4442_, 3);
lean_ctor_set(v___x_4442_, 2, v_fst_4461_);
lean_ctor_set(v___x_4442_, 1, v_fst_4457_);
lean_ctor_set(v___x_4442_, 0, v_fst_4453_);
v___x_4464_ = v___x_4442_;
goto v_reusejp_4463_;
}
else
{
lean_object* v_reuseFailAlloc_4466_; 
v_reuseFailAlloc_4466_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4466_, 0, v_fst_4453_);
lean_ctor_set(v_reuseFailAlloc_4466_, 1, v_fst_4457_);
lean_ctor_set(v_reuseFailAlloc_4466_, 2, v_fst_4461_);
lean_ctor_set_uint8(v_reuseFailAlloc_4466_, sizeof(void*)*3, v_isUnsafe_4439_);
v___x_4464_ = v_reuseFailAlloc_4466_;
goto v_reusejp_4463_;
}
v_reusejp_4463_:
{
lean_object* v___x_4465_; 
v___x_4465_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4464_, v_a_4217_, v_snd_4462_);
return v___x_4465_;
}
}
else
{
lean_object* v_a_4467_; lean_object* v___x_4469_; uint8_t v_isShared_4470_; uint8_t v_isSharedCheck_4474_; 
lean_dec(v_fst_4457_);
lean_dec(v_fst_4453_);
lean_del_object(v___x_4442_);
v_a_4467_ = lean_ctor_get(v___x_4459_, 0);
v_isSharedCheck_4474_ = !lean_is_exclusive(v___x_4459_);
if (v_isSharedCheck_4474_ == 0)
{
v___x_4469_ = v___x_4459_;
v_isShared_4470_ = v_isSharedCheck_4474_;
goto v_resetjp_4468_;
}
else
{
lean_inc(v_a_4467_);
lean_dec(v___x_4459_);
v___x_4469_ = lean_box(0);
v_isShared_4470_ = v_isSharedCheck_4474_;
goto v_resetjp_4468_;
}
v_resetjp_4468_:
{
lean_object* v___x_4472_; 
if (v_isShared_4470_ == 0)
{
v___x_4472_ = v___x_4469_;
goto v_reusejp_4471_;
}
else
{
lean_object* v_reuseFailAlloc_4473_; 
v_reuseFailAlloc_4473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4473_, 0, v_a_4467_);
v___x_4472_ = v_reuseFailAlloc_4473_;
goto v_reusejp_4471_;
}
v_reusejp_4471_:
{
return v___x_4472_;
}
}
}
}
else
{
lean_object* v_a_4475_; lean_object* v___x_4477_; uint8_t v_isShared_4478_; uint8_t v_isSharedCheck_4482_; 
lean_dec(v_fst_4453_);
lean_del_object(v___x_4442_);
lean_dec(v_all_4440_);
v_a_4475_ = lean_ctor_get(v___x_4455_, 0);
v_isSharedCheck_4482_ = !lean_is_exclusive(v___x_4455_);
if (v_isSharedCheck_4482_ == 0)
{
v___x_4477_ = v___x_4455_;
v_isShared_4478_ = v_isSharedCheck_4482_;
goto v_resetjp_4476_;
}
else
{
lean_inc(v_a_4475_);
lean_dec(v___x_4455_);
v___x_4477_ = lean_box(0);
v_isShared_4478_ = v_isSharedCheck_4482_;
goto v_resetjp_4476_;
}
v_resetjp_4476_:
{
lean_object* v___x_4480_; 
if (v_isShared_4478_ == 0)
{
v___x_4480_ = v___x_4477_;
goto v_reusejp_4479_;
}
else
{
lean_object* v_reuseFailAlloc_4481_; 
v_reuseFailAlloc_4481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4481_, 0, v_a_4475_);
v___x_4480_ = v_reuseFailAlloc_4481_;
goto v_reusejp_4479_;
}
v_reusejp_4479_:
{
return v___x_4480_;
}
}
}
}
else
{
lean_object* v_a_4483_; lean_object* v___x_4485_; uint8_t v_isShared_4486_; uint8_t v_isSharedCheck_4490_; 
lean_del_object(v___x_4442_);
lean_dec(v_all_4440_);
lean_dec_ref(v_value_4438_);
v_a_4483_ = lean_ctor_get(v___x_4451_, 0);
v_isSharedCheck_4490_ = !lean_is_exclusive(v___x_4451_);
if (v_isSharedCheck_4490_ == 0)
{
v___x_4485_ = v___x_4451_;
v_isShared_4486_ = v_isSharedCheck_4490_;
goto v_resetjp_4484_;
}
else
{
lean_inc(v_a_4483_);
lean_dec(v___x_4451_);
v___x_4485_ = lean_box(0);
v_isShared_4486_ = v_isSharedCheck_4490_;
goto v_resetjp_4484_;
}
v_resetjp_4484_:
{
lean_object* v___x_4488_; 
if (v_isShared_4486_ == 0)
{
v___x_4488_ = v___x_4485_;
goto v_reusejp_4487_;
}
else
{
lean_object* v_reuseFailAlloc_4489_; 
v_reuseFailAlloc_4489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4489_, 0, v_a_4483_);
v___x_4488_ = v_reuseFailAlloc_4489_;
goto v_reusejp_4487_;
}
v_reusejp_4487_:
{
return v___x_4488_;
}
}
}
}
else
{
lean_del_object(v___x_4442_);
lean_dec(v_all_4440_);
lean_dec_ref(v_value_4438_);
lean_dec_ref(v_toConstantVal_4437_);
return v___x_4448_;
}
}
else
{
lean_del_object(v___x_4442_);
lean_dec(v_all_4440_);
lean_dec_ref(v_value_4438_);
lean_dec_ref(v_toConstantVal_4437_);
return v___x_4445_;
}
}
}
case 4:
{
lean_object* v___x_4492_; lean_object* v___x_4493_; 
lean_dec_ref_known(v_val_4283_, 1);
v___x_4492_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__1));
v___x_4493_ = l_LeanExport_dumpConstant(v___x_4492_, v_a_4217_, v___x_4300_);
if (lean_ptr_tag(v___x_4493_) == 0)
{
lean_object* v_a_4494_; lean_object* v_snd_4495_; lean_object* v___x_4496_; lean_object* v___x_4497_; lean_object* v___x_4498_; lean_object* v___x_4499_; 
v_a_4494_ = lean_ctor_get(v___x_4493_, 0);
lean_inc(v_a_4494_);
lean_dec_ref_known(v___x_4493_, 1);
v_snd_4495_ = lean_ctor_get(v_a_4494_, 1);
lean_inc(v_snd_4495_);
lean_dec(v_a_4494_);
v___x_4496_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__11));
v___x_4497_ = lean_box(0);
v___x_4498_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4));
v___x_4499_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_4294_, v___x_4496_, v___x_4498_, v_a_4217_, v_snd_4495_);
if (lean_ptr_tag(v___x_4499_) == 0)
{
lean_object* v_a_4500_; lean_object* v___x_4502_; uint8_t v_isShared_4503_; uint8_t v_isSharedCheck_4526_; 
v_a_4500_ = lean_ctor_get(v___x_4499_, 0);
v_isSharedCheck_4526_ = !lean_is_exclusive(v___x_4499_);
if (v_isSharedCheck_4526_ == 0)
{
v___x_4502_ = v___x_4499_;
v_isShared_4503_ = v_isSharedCheck_4526_;
goto v_resetjp_4501_;
}
else
{
lean_inc(v_a_4500_);
lean_dec(v___x_4499_);
v___x_4502_ = lean_box(0);
v_isShared_4503_ = v_isSharedCheck_4526_;
goto v_resetjp_4501_;
}
v_resetjp_4501_:
{
lean_object* v_fst_4504_; lean_object* v_fst_4505_; lean_object* v___x_4507_; uint8_t v_isShared_4508_; uint8_t v_isSharedCheck_4524_; 
v_fst_4504_ = lean_ctor_get(v_a_4500_, 0);
lean_inc(v_fst_4504_);
v_fst_4505_ = lean_ctor_get(v_fst_4504_, 0);
v_isSharedCheck_4524_ = !lean_is_exclusive(v_fst_4504_);
if (v_isSharedCheck_4524_ == 0)
{
lean_object* v_unused_4525_; 
v_unused_4525_ = lean_ctor_get(v_fst_4504_, 1);
lean_dec(v_unused_4525_);
v___x_4507_ = v_fst_4504_;
v_isShared_4508_ = v_isSharedCheck_4524_;
goto v_resetjp_4506_;
}
else
{
lean_inc(v_fst_4505_);
lean_dec(v_fst_4504_);
v___x_4507_ = lean_box(0);
v_isShared_4508_ = v_isSharedCheck_4524_;
goto v_resetjp_4506_;
}
v_resetjp_4506_:
{
if (!lean_is_scalar(v_fst_4505_))
{
lean_object* v_snd_4516_; lean_object* v_val_4517_; lean_object* v___x_4519_; 
v_snd_4516_ = lean_ctor_get(v_a_4500_, 1);
lean_inc(v_snd_4516_);
lean_dec(v_a_4500_);
v_val_4517_ = lean_ctor_get(v_fst_4505_, 0);
lean_inc(v_val_4517_);
lean_dec_ref_known(v_fst_4505_, 1);
if (v_isShared_4508_ == 0)
{
lean_ctor_set(v___x_4507_, 1, v_snd_4516_);
lean_ctor_set(v___x_4507_, 0, v_val_4517_);
v___x_4519_ = v___x_4507_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4523_; 
v_reuseFailAlloc_4523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4523_, 0, v_val_4517_);
lean_ctor_set(v_reuseFailAlloc_4523_, 1, v_snd_4516_);
v___x_4519_ = v_reuseFailAlloc_4523_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
lean_object* v___x_4521_; 
if (v_isShared_4503_ == 0)
{
lean_ctor_set(v___x_4502_, 0, v___x_4519_);
v___x_4521_ = v___x_4502_;
goto v_reusejp_4520_;
}
else
{
lean_object* v_reuseFailAlloc_4522_; 
v_reuseFailAlloc_4522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4522_, 0, v___x_4519_);
v___x_4521_ = v_reuseFailAlloc_4522_;
goto v_reusejp_4520_;
}
v_reusejp_4520_:
{
return v___x_4521_;
}
}
}
else
{
lean_object* v_snd_4509_; lean_object* v___x_4511_; 
v_snd_4509_ = lean_ctor_get(v_a_4500_, 1);
lean_inc(v_snd_4509_);
lean_dec(v_a_4500_);
if (v_isShared_4508_ == 0)
{
lean_ctor_set(v___x_4507_, 1, v_snd_4509_);
lean_ctor_set(v___x_4507_, 0, v___x_4497_);
v___x_4511_ = v___x_4507_;
goto v_reusejp_4510_;
}
else
{
lean_object* v_reuseFailAlloc_4515_; 
v_reuseFailAlloc_4515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4515_, 0, v___x_4497_);
lean_ctor_set(v_reuseFailAlloc_4515_, 1, v_snd_4509_);
v___x_4511_ = v_reuseFailAlloc_4515_;
goto v_reusejp_4510_;
}
v_reusejp_4510_:
{
lean_object* v___x_4513_; 
if (v_isShared_4503_ == 0)
{
lean_ctor_set(v___x_4502_, 0, v___x_4511_);
v___x_4513_ = v___x_4502_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4514_; 
v_reuseFailAlloc_4514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4514_, 0, v___x_4511_);
v___x_4513_ = v_reuseFailAlloc_4514_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
return v___x_4513_;
}
}
}
}
}
}
else
{
lean_object* v_a_4527_; lean_object* v___x_4529_; uint8_t v_isShared_4530_; uint8_t v_isSharedCheck_4534_; 
v_a_4527_ = lean_ctor_get(v___x_4499_, 0);
v_isSharedCheck_4534_ = !lean_is_exclusive(v___x_4499_);
if (v_isSharedCheck_4534_ == 0)
{
v___x_4529_ = v___x_4499_;
v_isShared_4530_ = v_isSharedCheck_4534_;
goto v_resetjp_4528_;
}
else
{
lean_inc(v_a_4527_);
lean_dec(v___x_4499_);
v___x_4529_ = lean_box(0);
v_isShared_4530_ = v_isSharedCheck_4534_;
goto v_resetjp_4528_;
}
v_resetjp_4528_:
{
lean_object* v___x_4532_; 
if (v_isShared_4530_ == 0)
{
v___x_4532_ = v___x_4529_;
goto v_reusejp_4531_;
}
else
{
lean_object* v_reuseFailAlloc_4533_; 
v_reuseFailAlloc_4533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4533_, 0, v_a_4527_);
v___x_4532_ = v_reuseFailAlloc_4533_;
goto v_reusejp_4531_;
}
v_reusejp_4531_:
{
return v___x_4532_;
}
}
}
}
else
{
return v___x_4493_;
}
}
case 5:
{
lean_object* v_val_4535_; lean_object* v_all_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; 
v_val_4535_ = lean_ctor_get(v_val_4283_, 0);
lean_inc_ref(v_val_4535_);
lean_dec_ref_known(v_val_4283_, 1);
v_all_4536_ = lean_ctor_get(v_val_4535_, 3);
lean_inc(v_all_4536_);
v___x_4537_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4538_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__14, &l_LeanExport_dumpConstant___closed__14_once, _init_l_LeanExport_dumpConstant___closed__14);
v___x_4539_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_4294_, v_val_4535_, v_all_4536_, v___x_4538_, v_a_4217_, v___x_4300_);
lean_dec(v_all_4536_);
lean_dec_ref(v_val_4535_);
if (lean_ptr_tag(v___x_4539_) == 0)
{
lean_object* v_a_4540_; lean_object* v_fst_4541_; lean_object* v_snd_4542_; lean_object* v_snd_4543_; lean_object* v_fst_4544_; lean_object* v_fst_4545_; lean_object* v_snd_4546_; lean_object* v___x_4547_; size_t v_sz_4548_; size_t v___x_4549_; lean_object* v___x_4550_; 
v_a_4540_ = lean_ctor_get(v___x_4539_, 0);
lean_inc(v_a_4540_);
lean_dec_ref_known(v___x_4539_, 1);
v_fst_4541_ = lean_ctor_get(v_a_4540_, 0);
lean_inc(v_fst_4541_);
v_snd_4542_ = lean_ctor_get(v_fst_4541_, 1);
lean_inc(v_snd_4542_);
v_snd_4543_ = lean_ctor_get(v_a_4540_, 1);
lean_inc(v_snd_4543_);
lean_dec(v_a_4540_);
v_fst_4544_ = lean_ctor_get(v_fst_4541_, 0);
lean_inc(v_fst_4544_);
lean_dec(v_fst_4541_);
v_fst_4545_ = lean_ctor_get(v_snd_4542_, 0);
lean_inc(v_fst_4545_);
v_snd_4546_ = lean_ctor_get(v_snd_4542_, 1);
lean_inc(v_snd_4546_);
lean_dec(v_snd_4542_);
v___x_4547_ = lean_box(0);
v_sz_4548_ = lean_array_size(v_fst_4545_);
v___x_4549_ = ((size_t)0ULL);
v___x_4550_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_fst_4545_, v_sz_4548_, v___x_4549_, v___x_4547_, v_a_4217_, v_snd_4543_);
if (lean_ptr_tag(v___x_4550_) == 0)
{
lean_object* v_a_4551_; lean_object* v_snd_4552_; lean_object* v___x_4553_; 
v_a_4551_ = lean_ctor_get(v___x_4550_, 0);
lean_inc(v_a_4551_);
lean_dec_ref_known(v___x_4550_, 1);
v_snd_4552_ = lean_ctor_get(v_a_4551_, 1);
lean_inc(v_snd_4552_);
lean_dec(v_a_4551_);
v___x_4553_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_4294_, v___x_4537_, v_snd_4546_, v_a_4217_, v_snd_4552_);
lean_dec(v_snd_4546_);
if (lean_ptr_tag(v___x_4553_) == 0)
{
lean_object* v_a_4554_; lean_object* v_fst_4555_; lean_object* v_snd_4556_; lean_object* v_a_4557_; 
v_a_4554_ = lean_ctor_get(v___x_4553_, 0);
lean_inc(v_a_4554_);
lean_dec_ref_known(v___x_4553_, 1);
v_fst_4555_ = lean_ctor_get(v_a_4554_, 0);
lean_inc(v_fst_4555_);
v_snd_4556_ = lean_ctor_get(v_a_4554_, 1);
lean_inc(v_snd_4556_);
lean_dec(v_a_4554_);
v_a_4557_ = lean_ctor_get(v_fst_4555_, 0);
lean_inc(v_a_4557_);
lean_dec(v_fst_4555_);
v___y_4225_ = v_fst_4544_;
v___y_4226_ = v___x_4547_;
v___y_4227_ = v_fst_4545_;
v_fst_4228_ = v_a_4557_;
v_snd_4229_ = v_snd_4556_;
goto v___jp_4224_;
}
else
{
lean_object* v_a_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4565_; 
lean_dec(v_fst_4545_);
lean_dec(v_fst_4544_);
v_a_4558_ = lean_ctor_get(v___x_4553_, 0);
v_isSharedCheck_4565_ = !lean_is_exclusive(v___x_4553_);
if (v_isSharedCheck_4565_ == 0)
{
v___x_4560_ = v___x_4553_;
v_isShared_4561_ = v_isSharedCheck_4565_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_a_4558_);
lean_dec(v___x_4553_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4565_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
lean_object* v___x_4563_; 
if (v_isShared_4561_ == 0)
{
v___x_4563_ = v___x_4560_;
goto v_reusejp_4562_;
}
else
{
lean_object* v_reuseFailAlloc_4564_; 
v_reuseFailAlloc_4564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4564_, 0, v_a_4558_);
v___x_4563_ = v_reuseFailAlloc_4564_;
goto v_reusejp_4562_;
}
v_reusejp_4562_:
{
return v___x_4563_;
}
}
}
}
else
{
lean_dec(v_snd_4546_);
lean_dec(v_fst_4545_);
lean_dec(v_fst_4544_);
return v___x_4550_;
}
}
else
{
lean_object* v_a_4566_; lean_object* v___x_4568_; uint8_t v_isShared_4569_; uint8_t v_isSharedCheck_4573_; 
v_a_4566_ = lean_ctor_get(v___x_4539_, 0);
v_isSharedCheck_4573_ = !lean_is_exclusive(v___x_4539_);
if (v_isSharedCheck_4573_ == 0)
{
v___x_4568_ = v___x_4539_;
v_isShared_4569_ = v_isSharedCheck_4573_;
goto v_resetjp_4567_;
}
else
{
lean_inc(v_a_4566_);
lean_dec(v___x_4539_);
v___x_4568_ = lean_box(0);
v_isShared_4569_ = v_isSharedCheck_4573_;
goto v_resetjp_4567_;
}
v_resetjp_4567_:
{
lean_object* v___x_4571_; 
if (v_isShared_4569_ == 0)
{
v___x_4571_ = v___x_4568_;
goto v_reusejp_4570_;
}
else
{
lean_object* v_reuseFailAlloc_4572_; 
v_reuseFailAlloc_4572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4572_, 0, v_a_4566_);
v___x_4571_ = v_reuseFailAlloc_4572_;
goto v_reusejp_4570_;
}
v_reusejp_4570_:
{
return v___x_4571_;
}
}
}
}
case 6:
{
lean_object* v_val_4574_; lean_object* v_induct_4575_; 
v_val_4574_ = lean_ctor_get(v_val_4283_, 0);
lean_inc_ref(v_val_4574_);
lean_dec_ref_known(v_val_4283_, 1);
v_induct_4575_ = lean_ctor_get(v_val_4574_, 1);
lean_inc(v_induct_4575_);
lean_dec_ref(v_val_4574_);
v_c_4216_ = v_induct_4575_;
v_a_4218_ = v___x_4300_;
goto _start;
}
case 7:
{
lean_object* v_val_4577_; lean_object* v_all_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; 
v_val_4577_ = lean_ctor_get(v_val_4283_, 0);
lean_inc_ref(v_val_4577_);
lean_dec_ref_known(v_val_4283_, 1);
v_all_4578_ = lean_ctor_get(v_val_4577_, 1);
lean_inc(v_all_4578_);
lean_dec_ref(v_val_4577_);
v___x_4579_ = lean_box(0);
v___x_4580_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_all_4578_, v___x_4579_, v_a_4217_, v___x_4300_);
lean_dec(v_all_4578_);
if (lean_ptr_tag(v___x_4580_) == 0)
{
lean_object* v_a_4581_; lean_object* v___x_4583_; uint8_t v_isShared_4584_; uint8_t v_isSharedCheck_4597_; 
v_a_4581_ = lean_ctor_get(v___x_4580_, 0);
v_isSharedCheck_4597_ = !lean_is_exclusive(v___x_4580_);
if (v_isSharedCheck_4597_ == 0)
{
v___x_4583_ = v___x_4580_;
v_isShared_4584_ = v_isSharedCheck_4597_;
goto v_resetjp_4582_;
}
else
{
lean_inc(v_a_4581_);
lean_dec(v___x_4580_);
v___x_4583_ = lean_box(0);
v_isShared_4584_ = v_isSharedCheck_4597_;
goto v_resetjp_4582_;
}
v_resetjp_4582_:
{
lean_object* v_snd_4585_; lean_object* v___x_4587_; uint8_t v_isShared_4588_; uint8_t v_isSharedCheck_4595_; 
v_snd_4585_ = lean_ctor_get(v_a_4581_, 1);
v_isSharedCheck_4595_ = !lean_is_exclusive(v_a_4581_);
if (v_isSharedCheck_4595_ == 0)
{
lean_object* v_unused_4596_; 
v_unused_4596_ = lean_ctor_get(v_a_4581_, 0);
lean_dec(v_unused_4596_);
v___x_4587_ = v_a_4581_;
v_isShared_4588_ = v_isSharedCheck_4595_;
goto v_resetjp_4586_;
}
else
{
lean_inc(v_snd_4585_);
lean_dec(v_a_4581_);
v___x_4587_ = lean_box(0);
v_isShared_4588_ = v_isSharedCheck_4595_;
goto v_resetjp_4586_;
}
v_resetjp_4586_:
{
lean_object* v___x_4590_; 
if (v_isShared_4588_ == 0)
{
lean_ctor_set(v___x_4587_, 0, v___x_4579_);
v___x_4590_ = v___x_4587_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4594_; 
v_reuseFailAlloc_4594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4594_, 0, v___x_4579_);
lean_ctor_set(v_reuseFailAlloc_4594_, 1, v_snd_4585_);
v___x_4590_ = v_reuseFailAlloc_4594_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
lean_object* v___x_4592_; 
if (v_isShared_4584_ == 0)
{
lean_ctor_set(v___x_4583_, 0, v___x_4590_);
v___x_4592_ = v___x_4583_;
goto v_reusejp_4591_;
}
else
{
lean_object* v_reuseFailAlloc_4593_; 
v_reuseFailAlloc_4593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4593_, 0, v___x_4590_);
v___x_4592_ = v_reuseFailAlloc_4593_;
goto v_reusejp_4591_;
}
v_reusejp_4591_:
{
return v___x_4592_;
}
}
}
}
}
else
{
return v___x_4580_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
lean_dec(v_val_4283_);
lean_dec(v_c_4216_);
goto v___jp_4220_;
}
}
v___jp_4606_:
{
uint8_t v_exportUnsafe_4607_; 
v_exportUnsafe_4607_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_4607_ == 0)
{
lean_dec(v_val_4283_);
lean_dec(v_c_4216_);
goto v___jp_4220_;
}
else
{
goto v___jp_4284_;
}
}
}
else
{
uint8_t v_ignoreMissing_4610_; 
lean_dec(v___x_4282_);
v_ignoreMissing_4610_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_4610_ == 0)
{
lean_object* v___x_4611_; uint8_t v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v___x_4618_; 
lean_dec_ref(v_a_4218_);
v___x_4611_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
v___x_4612_ = 1;
v___x_4613_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_4216_, v___x_4612_);
v___x_4614_ = lean_string_append(v___x_4611_, v___x_4613_);
lean_dec_ref(v___x_4613_);
v___x_4615_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_4616_ = lean_string_append(v___x_4614_, v___x_4615_);
v___x_4617_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_4617_, 0, v___x_4616_);
v___x_4618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4618_, 0, v___x_4617_);
return v___x_4618_;
}
else
{
lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; 
lean_dec(v_c_4216_);
v___x_4619_ = lean_box(0);
v___x_4620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4620_, 0, v___x_4619_);
lean_ctor_set(v___x_4620_, 1, v_a_4218_);
v___x_4621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4621_, 0, v___x_4620_);
return v___x_4621_;
}
}
v___jp_4220_:
{
lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4221_ = lean_box(0);
v___x_4222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4222_, 0, v___x_4221_);
lean_ctor_set(v___x_4222_, 1, v_a_4218_);
v___x_4223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4223_, 0, v___x_4222_);
return v___x_4223_;
}
v___jp_4224_:
{
size_t v_sz_4230_; size_t v___x_4231_; lean_object* v___x_4232_; 
v_sz_4230_ = lean_array_size(v_fst_4228_);
v___x_4231_ = ((size_t)0ULL);
v___x_4232_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_fst_4228_, v_sz_4230_, v___x_4231_, v___y_4226_, v_a_4217_, v_snd_4229_);
if (lean_ptr_tag(v___x_4232_) == 0)
{
lean_object* v_a_4233_; lean_object* v_snd_4234_; lean_object* v___x_4235_; 
v_a_4233_ = lean_ctor_get(v___x_4232_, 0);
lean_inc(v_a_4233_);
lean_dec_ref_known(v___x_4232_, 1);
v_snd_4234_ = lean_ctor_get(v_a_4233_, 1);
lean_inc(v_snd_4234_);
lean_dec(v_a_4233_);
v___x_4235_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_fst_4228_, v_sz_4230_, v___x_4231_, v___y_4226_, v_a_4217_, v_snd_4234_);
if (lean_ptr_tag(v___x_4235_) == 0)
{
lean_object* v_a_4236_; lean_object* v_snd_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; 
v_a_4236_ = lean_ctor_get(v___x_4235_, 0);
lean_inc(v_a_4236_);
lean_dec_ref_known(v___x_4235_, 1);
v_snd_4237_ = lean_ctor_get(v_a_4236_, 1);
lean_inc(v_snd_4237_);
lean_dec(v_a_4236_);
v___x_4238_ = lean_array_to_list(v___y_4225_);
v___x_4239_ = lean_box(0);
v___x_4240_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v___x_4238_, v___x_4239_, v_a_4217_, v_snd_4237_);
if (lean_ptr_tag(v___x_4240_) == 0)
{
lean_object* v_a_4241_; lean_object* v_fst_4242_; lean_object* v_snd_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; 
v_a_4241_ = lean_ctor_get(v___x_4240_, 0);
lean_inc(v_a_4241_);
lean_dec_ref_known(v___x_4240_, 1);
v_fst_4242_ = lean_ctor_get(v_a_4241_, 0);
lean_inc(v_fst_4242_);
v_snd_4243_ = lean_ctor_get(v_a_4241_, 1);
lean_inc(v_snd_4243_);
lean_dec(v_a_4241_);
v___x_4244_ = lean_array_to_list(v___y_4227_);
v___x_4245_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v___x_4244_, v___x_4239_, v_a_4217_, v_snd_4243_);
if (lean_ptr_tag(v___x_4245_) == 0)
{
lean_object* v_a_4246_; lean_object* v_fst_4247_; lean_object* v_snd_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; 
v_a_4246_ = lean_ctor_get(v___x_4245_, 0);
lean_inc(v_a_4246_);
lean_dec_ref_known(v___x_4245_, 1);
v_fst_4247_ = lean_ctor_get(v_a_4246_, 0);
lean_inc(v_fst_4247_);
v_snd_4248_ = lean_ctor_get(v_a_4246_, 1);
lean_inc(v_snd_4248_);
lean_dec(v_a_4246_);
v___x_4249_ = lean_array_to_list(v_fst_4228_);
v___x_4250_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v___x_4249_, v___x_4239_, v_a_4217_, v_snd_4248_);
if (lean_ptr_tag(v___x_4250_) == 0)
{
lean_object* v_a_4251_; lean_object* v_fst_4252_; lean_object* v_snd_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; 
v_a_4251_ = lean_ctor_get(v___x_4250_, 0);
lean_inc(v_a_4251_);
lean_dec_ref_known(v___x_4250_, 1);
v_fst_4252_ = lean_ctor_get(v_a_4251_, 0);
lean_inc(v_fst_4252_);
v_snd_4253_ = lean_ctor_get(v_a_4251_, 1);
lean_inc(v_snd_4253_);
lean_dec(v_a_4251_);
v___x_4254_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_4254_, 0, v_fst_4242_);
lean_ctor_set(v___x_4254_, 1, v_fst_4247_);
lean_ctor_set(v___x_4254_, 2, v_fst_4252_);
v___x_4255_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4254_, v_a_4217_, v_snd_4253_);
return v___x_4255_;
}
else
{
lean_object* v_a_4256_; lean_object* v___x_4258_; uint8_t v_isShared_4259_; uint8_t v_isSharedCheck_4263_; 
lean_dec(v_fst_4247_);
lean_dec(v_fst_4242_);
v_a_4256_ = lean_ctor_get(v___x_4250_, 0);
v_isSharedCheck_4263_ = !lean_is_exclusive(v___x_4250_);
if (v_isSharedCheck_4263_ == 0)
{
v___x_4258_ = v___x_4250_;
v_isShared_4259_ = v_isSharedCheck_4263_;
goto v_resetjp_4257_;
}
else
{
lean_inc(v_a_4256_);
lean_dec(v___x_4250_);
v___x_4258_ = lean_box(0);
v_isShared_4259_ = v_isSharedCheck_4263_;
goto v_resetjp_4257_;
}
v_resetjp_4257_:
{
lean_object* v___x_4261_; 
if (v_isShared_4259_ == 0)
{
v___x_4261_ = v___x_4258_;
goto v_reusejp_4260_;
}
else
{
lean_object* v_reuseFailAlloc_4262_; 
v_reuseFailAlloc_4262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4262_, 0, v_a_4256_);
v___x_4261_ = v_reuseFailAlloc_4262_;
goto v_reusejp_4260_;
}
v_reusejp_4260_:
{
return v___x_4261_;
}
}
}
}
else
{
lean_object* v_a_4264_; lean_object* v___x_4266_; uint8_t v_isShared_4267_; uint8_t v_isSharedCheck_4271_; 
lean_dec(v_fst_4242_);
lean_dec_ref(v_fst_4228_);
v_a_4264_ = lean_ctor_get(v___x_4245_, 0);
v_isSharedCheck_4271_ = !lean_is_exclusive(v___x_4245_);
if (v_isSharedCheck_4271_ == 0)
{
v___x_4266_ = v___x_4245_;
v_isShared_4267_ = v_isSharedCheck_4271_;
goto v_resetjp_4265_;
}
else
{
lean_inc(v_a_4264_);
lean_dec(v___x_4245_);
v___x_4266_ = lean_box(0);
v_isShared_4267_ = v_isSharedCheck_4271_;
goto v_resetjp_4265_;
}
v_resetjp_4265_:
{
lean_object* v___x_4269_; 
if (v_isShared_4267_ == 0)
{
v___x_4269_ = v___x_4266_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4270_; 
v_reuseFailAlloc_4270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4270_, 0, v_a_4264_);
v___x_4269_ = v_reuseFailAlloc_4270_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
return v___x_4269_;
}
}
}
}
else
{
lean_object* v_a_4272_; lean_object* v___x_4274_; uint8_t v_isShared_4275_; uint8_t v_isSharedCheck_4279_; 
lean_dec_ref(v_fst_4228_);
lean_dec(v___y_4227_);
v_a_4272_ = lean_ctor_get(v___x_4240_, 0);
v_isSharedCheck_4279_ = !lean_is_exclusive(v___x_4240_);
if (v_isSharedCheck_4279_ == 0)
{
v___x_4274_ = v___x_4240_;
v_isShared_4275_ = v_isSharedCheck_4279_;
goto v_resetjp_4273_;
}
else
{
lean_inc(v_a_4272_);
lean_dec(v___x_4240_);
v___x_4274_ = lean_box(0);
v_isShared_4275_ = v_isSharedCheck_4279_;
goto v_resetjp_4273_;
}
v_resetjp_4273_:
{
lean_object* v___x_4277_; 
if (v_isShared_4275_ == 0)
{
v___x_4277_ = v___x_4274_;
goto v_reusejp_4276_;
}
else
{
lean_object* v_reuseFailAlloc_4278_; 
v_reuseFailAlloc_4278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4278_, 0, v_a_4272_);
v___x_4277_ = v_reuseFailAlloc_4278_;
goto v_reusejp_4276_;
}
v_reusejp_4276_:
{
return v___x_4277_;
}
}
}
}
else
{
lean_dec_ref(v_fst_4228_);
lean_dec(v___y_4227_);
lean_dec(v___y_4225_);
return v___x_4235_;
}
}
else
{
lean_dec_ref(v_fst_4228_);
lean_dec(v___y_4227_);
lean_dec(v___y_4225_);
return v___x_4232_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(lean_object* v_as_x27_4622_, lean_object* v_b_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_){
_start:
{
if (!lean_is_scalar(v_as_x27_4622_))
{
lean_object* v_head_4629_; lean_object* v_tail_4630_; lean_object* v_visitedConstants_4631_; lean_object* v___x_4632_; uint8_t v___x_4633_; 
v_head_4629_ = lean_ctor_get(v_as_x27_4622_, 0);
v_tail_4630_ = lean_ctor_get(v_as_x27_4622_, 1);
v_visitedConstants_4631_ = lean_ctor_get(v___y_4625_, 3);
v___x_4632_ = lean_box(0);
v___x_4633_ = l_Lean_NameHashSet_contains(v_visitedConstants_4631_, v_head_4629_);
if (v___x_4633_ == 0)
{
lean_object* v_env_4634_; lean_object* v___x_4635_; 
v_env_4634_ = lean_ctor_get(v___y_4624_, 0);
v___x_4635_ = l_Lean_Environment_find_x3f(v_env_4634_, v_head_4629_, v___x_4633_);
if (!lean_is_scalar(v___x_4635_))
{
lean_object* v___x_4637_; 
lean_dec_ref_known(v___x_4635_, 1);
lean_inc(v_head_4629_);
v___x_4637_ = l_LeanExport_dumpConstant(v_head_4629_, v___y_4624_, v___y_4625_);
if (lean_ptr_tag(v___x_4637_) == 0)
{
lean_object* v_a_4638_; lean_object* v_snd_4639_; 
v_a_4638_ = lean_ctor_get(v___x_4637_, 0);
lean_inc(v_a_4638_);
lean_dec_ref_known(v___x_4637_, 1);
v_snd_4639_ = lean_ctor_get(v_a_4638_, 1);
lean_inc(v_snd_4639_);
lean_dec(v_a_4638_);
v_as_x27_4622_ = v_tail_4630_;
v_b_4623_ = v___x_4632_;
v___y_4625_ = v_snd_4639_;
goto _start;
}
else
{
return v___x_4637_;
}
}
else
{
v_as_x27_4622_ = v_tail_4630_;
v_b_4623_ = v___x_4632_;
goto _start;
}
}
else
{
v_as_x27_4622_ = v_tail_4630_;
v_b_4623_ = v___x_4632_;
goto _start;
}
}
else
{
lean_object* v___x_4627_; lean_object* v___x_4628_; 
v___x_4627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4627_, 0, v_b_4623_);
lean_ctor_set(v___x_4627_, 1, v___y_4625_);
v___x_4628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4628_, 0, v___x_4627_);
return v___x_4628_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(lean_object* v_names_4642_, lean_object* v_a_4643_, lean_object* v_a_4644_){
_start:
{
lean_object* v___x_4646_; lean_object* v___x_4647_; 
v___x_4646_ = lean_box(0);
v___x_4647_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_names_4642_, v___x_4646_, v_a_4643_, v_a_4644_);
if (lean_ptr_tag(v___x_4647_) == 0)
{
lean_object* v_a_4648_; lean_object* v___x_4650_; uint8_t v_isShared_4651_; uint8_t v_isSharedCheck_4664_; 
v_a_4648_ = lean_ctor_get(v___x_4647_, 0);
v_isSharedCheck_4664_ = !lean_is_exclusive(v___x_4647_);
if (v_isSharedCheck_4664_ == 0)
{
v___x_4650_ = v___x_4647_;
v_isShared_4651_ = v_isSharedCheck_4664_;
goto v_resetjp_4649_;
}
else
{
lean_inc(v_a_4648_);
lean_dec(v___x_4647_);
v___x_4650_ = lean_box(0);
v_isShared_4651_ = v_isSharedCheck_4664_;
goto v_resetjp_4649_;
}
v_resetjp_4649_:
{
lean_object* v_snd_4652_; lean_object* v___x_4654_; uint8_t v_isShared_4655_; uint8_t v_isSharedCheck_4662_; 
v_snd_4652_ = lean_ctor_get(v_a_4648_, 1);
v_isSharedCheck_4662_ = !lean_is_exclusive(v_a_4648_);
if (v_isSharedCheck_4662_ == 0)
{
lean_object* v_unused_4663_; 
v_unused_4663_ = lean_ctor_get(v_a_4648_, 0);
lean_dec(v_unused_4663_);
v___x_4654_ = v_a_4648_;
v_isShared_4655_ = v_isSharedCheck_4662_;
goto v_resetjp_4653_;
}
else
{
lean_inc(v_snd_4652_);
lean_dec(v_a_4648_);
v___x_4654_ = lean_box(0);
v_isShared_4655_ = v_isSharedCheck_4662_;
goto v_resetjp_4653_;
}
v_resetjp_4653_:
{
lean_object* v___x_4657_; 
if (v_isShared_4655_ == 0)
{
lean_ctor_set(v___x_4654_, 0, v___x_4646_);
v___x_4657_ = v___x_4654_;
goto v_reusejp_4656_;
}
else
{
lean_object* v_reuseFailAlloc_4661_; 
v_reuseFailAlloc_4661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4661_, 0, v___x_4646_);
lean_ctor_set(v_reuseFailAlloc_4661_, 1, v_snd_4652_);
v___x_4657_ = v_reuseFailAlloc_4661_;
goto v_reusejp_4656_;
}
v_reusejp_4656_:
{
lean_object* v___x_4659_; 
if (v_isShared_4651_ == 0)
{
lean_ctor_set(v___x_4650_, 0, v___x_4657_);
v___x_4659_ = v___x_4650_;
goto v_reusejp_4658_;
}
else
{
lean_object* v_reuseFailAlloc_4660_; 
v_reuseFailAlloc_4660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4660_, 0, v___x_4657_);
v___x_4659_ = v_reuseFailAlloc_4660_;
goto v_reusejp_4658_;
}
v_reusejp_4658_:
{
return v___x_4659_;
}
}
}
}
}
else
{
return v___x_4647_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(lean_object* v_a_4665_, lean_object* v_a_4666_){
_start:
{
lean_object* v___x_4668_; lean_object* v___x_4669_; 
v___x_4668_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__6));
v___x_4669_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_4668_, v_a_4665_, v_a_4666_);
return v___x_4669_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___boxed(lean_object* v_a_4670_, lean_object* v_a_4671_, lean_object* v_a_4672_){
_start:
{
lean_object* v_res_4673_; 
v_res_4673_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_4670_, v_a_4671_);
lean_dec_ref(v_a_4670_);
return v_res_4673_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps___boxed(lean_object* v_names_4674_, lean_object* v_a_4675_, lean_object* v_a_4676_, lean_object* v_a_4677_){
_start:
{
lean_object* v_res_4678_; 
v_res_4678_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v_names_4674_, v_a_4675_, v_a_4676_);
lean_dec_ref(v_a_4675_);
lean_dec(v_names_4674_);
return v_res_4678_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps___boxed(lean_object* v_e_4679_, lean_object* v_a_4680_, lean_object* v_a_4681_, lean_object* v_a_4682_){
_start:
{
lean_object* v_res_4683_; 
v_res_4683_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_e_4679_, v_a_4680_, v_a_4681_);
lean_dec_ref(v_a_4680_);
return v_res_4683_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg___boxed(lean_object* v_as_x27_4684_, lean_object* v_b_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_){
_start:
{
lean_object* v_res_4689_; 
v_res_4689_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4684_, v_b_4685_, v___y_4686_, v___y_4687_);
lean_dec_ref(v___y_4686_);
lean_dec(v_as_x27_4684_);
return v_res_4689_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg___boxed(lean_object* v_as_x27_4690_, lean_object* v_b_4691_, lean_object* v___y_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_){
_start:
{
lean_object* v_res_4695_; 
v_res_4695_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4690_, v_b_4691_, v___y_4692_, v___y_4693_);
lean_dec_ref(v___y_4692_);
lean_dec(v_as_x27_4690_);
return v_res_4695_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2___boxed(lean_object* v_x_4696_, lean_object* v_x_4697_, lean_object* v___y_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_){
_start:
{
lean_object* v_res_4701_; 
v_res_4701_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_x_4696_, v_x_4697_, v___y_4698_, v___y_4699_);
lean_dec_ref(v___y_4698_);
return v_res_4701_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0___boxed(lean_object* v_as_4702_, lean_object* v_sz_4703_, lean_object* v_i_4704_, lean_object* v_b_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_){
_start:
{
size_t v_sz_boxed_4709_; size_t v_i_boxed_4710_; lean_object* v_res_4711_; 
v_sz_boxed_4709_ = lean_unbox_usize(v_sz_4703_);
lean_dec(v_sz_4703_);
v_i_boxed_4710_ = lean_unbox_usize(v_i_4704_);
lean_dec(v_i_4704_);
v_res_4711_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v_as_4702_, v_sz_boxed_4709_, v_i_boxed_4710_, v_b_4705_, v___y_4706_, v___y_4707_);
lean_dec_ref(v___y_4706_);
lean_dec_ref(v_as_4702_);
return v_res_4711_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___boxed(lean_object* v_a_4712_, lean_object* v_a_4713_, lean_object* v_a_4714_){
_start:
{
lean_object* v_res_4715_; 
v_res_4715_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_4712_, v_a_4713_);
lean_dec_ref(v_a_4712_);
return v_res_4715_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14___boxed(lean_object* v_as_4716_, lean_object* v_sz_4717_, lean_object* v_i_4718_, lean_object* v_b_4719_, lean_object* v___y_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_){
_start:
{
size_t v_sz_boxed_4723_; size_t v_i_boxed_4724_; lean_object* v_res_4725_; 
v_sz_boxed_4723_ = lean_unbox_usize(v_sz_4717_);
lean_dec(v_sz_4717_);
v_i_boxed_4724_ = lean_unbox_usize(v_i_4718_);
lean_dec(v_i_4718_);
v_res_4725_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_as_4716_, v_sz_boxed_4723_, v_i_boxed_4724_, v_b_4719_, v___y_4720_, v___y_4721_);
lean_dec_ref(v___y_4720_);
lean_dec_ref(v_as_4716_);
return v_res_4725_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule___boxed(lean_object* v_rule_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_){
_start:
{
lean_object* v_res_4730_; 
v_res_4730_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_rule_4726_, v_a_4727_, v_a_4728_);
lean_dec_ref(v_a_4727_);
return v_res_4730_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr___boxed(lean_object* v_e_4731_, lean_object* v_a_4732_, lean_object* v_a_4733_, lean_object* v_a_4734_){
_start:
{
lean_object* v_res_4735_; 
v_res_4735_ = l_LeanExport_dumpExpr(v_e_4731_, v_a_4732_, v_a_4733_);
lean_dec_ref(v_a_4732_);
return v_res_4735_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___boxed(lean_object* v_a_4736_, lean_object* v_a_4737_, lean_object* v_a_4738_){
_start:
{
lean_object* v_res_4739_; 
v_res_4739_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_4736_, v_a_4737_);
lean_dec_ref(v_a_4736_);
return v_res_4739_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16___boxed(lean_object* v_x_4740_, lean_object* v_x_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_){
_start:
{
lean_object* v_res_4745_; 
v_res_4745_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v_x_4740_, v_x_4741_, v___y_4742_, v___y_4743_);
lean_dec_ref(v___y_4742_);
return v_res_4745_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13___boxed(lean_object* v_as_4746_, lean_object* v_sz_4747_, lean_object* v_i_4748_, lean_object* v_b_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_){
_start:
{
size_t v_sz_boxed_4753_; size_t v_i_boxed_4754_; lean_object* v_res_4755_; 
v_sz_boxed_4753_ = lean_unbox_usize(v_sz_4747_);
lean_dec(v_sz_4747_);
v_i_boxed_4754_ = lean_unbox_usize(v_i_4748_);
lean_dec(v_i_4748_);
v_res_4755_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_as_4746_, v_sz_boxed_4753_, v_i_boxed_4754_, v_b_4749_, v___y_4750_, v___y_4751_);
lean_dec_ref(v___y_4750_);
lean_dec_ref(v_as_4746_);
return v_res_4755_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18___boxed(lean_object* v_as_4756_, lean_object* v_sz_4757_, lean_object* v_i_4758_, lean_object* v_b_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_){
_start:
{
size_t v_sz_boxed_4763_; size_t v_i_boxed_4764_; lean_object* v_res_4765_; 
v_sz_boxed_4763_ = lean_unbox_usize(v_sz_4757_);
lean_dec(v_sz_4757_);
v_i_boxed_4764_ = lean_unbox_usize(v_i_4758_);
lean_dec(v_i_4758_);
v_res_4765_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_as_4756_, v_sz_boxed_4763_, v_i_boxed_4764_, v_b_4759_, v___y_4760_, v___y_4761_);
lean_dec_ref(v___y_4760_);
lean_dec_ref(v_as_4756_);
return v_res_4765_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV___boxed(lean_object* v_cv_4766_, lean_object* v_a_4767_, lean_object* v_a_4768_, lean_object* v_a_4769_){
_start:
{
lean_object* v_res_4770_; 
v_res_4770_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_cv_4766_, v_a_4767_, v_a_4768_);
lean_dec_ref(v_a_4767_);
return v_res_4770_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg___boxed(lean_object* v_as_x27_4771_, lean_object* v_b_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_){
_start:
{
lean_object* v_res_4776_; 
v_res_4776_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4771_, v_b_4772_, v___y_4773_, v___y_4774_);
lean_dec_ref(v___y_4773_);
lean_dec(v_as_x27_4771_);
return v_res_4776_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15___boxed(lean_object* v_x_4777_, lean_object* v_x_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_){
_start:
{
lean_object* v_res_4782_; 
v_res_4782_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v_x_4777_, v_x_4778_, v___y_4779_, v___y_4780_);
lean_dec_ref(v___y_4779_);
return v_res_4782_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17___boxed(lean_object* v_x_4783_, lean_object* v_x_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_){
_start:
{
lean_object* v_res_4788_; 
v_res_4788_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v_x_4783_, v_x_4784_, v___y_4785_, v___y_4786_);
lean_dec_ref(v___y_4785_);
return v_res_4788_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___boxed(lean_object* v___x_4789_, lean_object* v_as_x27_4790_, lean_object* v_b_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_, lean_object* v___y_4794_){
_start:
{
uint8_t v___x_92994__boxed_4795_; lean_object* v_res_4796_; 
v___x_92994__boxed_4795_ = lean_unbox(v___x_4789_);
v_res_4796_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_92994__boxed_4795_, v_as_x27_4790_, v_b_4791_, v___y_4792_, v___y_4793_);
lean_dec_ref(v___y_4792_);
lean_dec(v_as_x27_4790_);
return v_res_4796_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___boxed(lean_object* v___x_4797_, lean_object* v_val_4798_, lean_object* v_as_x27_4799_, lean_object* v_b_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_){
_start:
{
uint8_t v___x_93051__boxed_4804_; lean_object* v_res_4805_; 
v___x_93051__boxed_4804_ = lean_unbox(v___x_4797_);
v_res_4805_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_93051__boxed_4804_, v_val_4798_, v_as_x27_4799_, v_b_4800_, v___y_4801_, v___y_4802_);
lean_dec_ref(v___y_4801_);
lean_dec(v_as_x27_4799_);
lean_dec_ref(v_val_4798_);
return v_res_4805_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux___boxed(lean_object* v_e_4806_, lean_object* v_a_4807_, lean_object* v_a_4808_, lean_object* v_a_4809_){
_start:
{
lean_object* v_res_4810_; 
v_res_4810_ = l_LeanExport_dumpExprAux(v_e_4806_, v_a_4807_, v_a_4808_);
lean_dec_ref(v_a_4807_);
return v_res_4810_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant___boxed(lean_object* v_c_4811_, lean_object* v_a_4812_, lean_object* v_a_4813_, lean_object* v_a_4814_){
_start:
{
lean_object* v_res_4815_; 
v_res_4815_ = l_LeanExport_dumpConstant(v_c_4811_, v_a_4812_, v_a_4813_);
lean_dec_ref(v_a_4812_);
return v_res_4815_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(uint8_t v___x_4816_, lean_object* v_as_4817_, lean_object* v_as_x27_4818_, lean_object* v_b_4819_, lean_object* v_a_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_){
_start:
{
lean_object* v___x_4824_; 
v___x_4824_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_4816_, v_as_x27_4818_, v_b_4819_, v___y_4821_, v___y_4822_);
return v___x_4824_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___boxed(lean_object* v___x_4825_, lean_object* v_as_4826_, lean_object* v_as_x27_4827_, lean_object* v_b_4828_, lean_object* v_a_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_){
_start:
{
uint8_t v___x_95710__boxed_4833_; lean_object* v_res_4834_; 
v___x_95710__boxed_4833_ = lean_unbox(v___x_4825_);
v_res_4834_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(v___x_95710__boxed_4833_, v_as_4826_, v_as_x27_4827_, v_b_4828_, v_a_4829_, v___y_4830_, v___y_4831_);
lean_dec_ref(v___y_4830_);
lean_dec(v_as_x27_4827_);
lean_dec(v_as_4826_);
return v_res_4834_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(uint8_t v___y_4835_, uint8_t v___x_4836_, lean_object* v_as_4837_, lean_object* v_as_x27_4838_, lean_object* v_b_4839_, lean_object* v_a_4840_, lean_object* v___y_4841_, lean_object* v___y_4842_){
_start:
{
lean_object* v___x_4844_; 
v___x_4844_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_4835_, v___x_4836_, v_as_x27_4838_, v_b_4839_, v___y_4841_, v___y_4842_);
return v___x_4844_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___boxed(lean_object* v___y_4845_, lean_object* v___x_4846_, lean_object* v_as_4847_, lean_object* v_as_x27_4848_, lean_object* v_b_4849_, lean_object* v_a_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_, lean_object* v___y_4853_){
_start:
{
uint8_t v___y_95727__boxed_4854_; uint8_t v___x_95728__boxed_4855_; lean_object* v_res_4856_; 
v___y_95727__boxed_4854_ = lean_unbox(v___y_4845_);
v___x_95728__boxed_4855_ = lean_unbox(v___x_4846_);
v_res_4856_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(v___y_95727__boxed_4854_, v___x_95728__boxed_4855_, v_as_4847_, v_as_x27_4848_, v_b_4849_, v_a_4850_, v___y_4851_, v___y_4852_);
lean_dec_ref(v___y_4851_);
lean_dec(v_as_x27_4848_);
lean_dec(v_as_4847_);
return v_res_4856_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(lean_object* v_00_u03b4_4857_, lean_object* v_t_4858_, lean_object* v_k_4859_){
_start:
{
lean_object* v___x_4860_; 
v___x_4860_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_4858_, v_k_4859_);
return v___x_4860_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___boxed(lean_object* v_00_u03b4_4861_, lean_object* v_t_4862_, lean_object* v_k_4863_){
_start:
{
lean_object* v_res_4864_; 
v_res_4864_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(v_00_u03b4_4861_, v_t_4862_, v_k_4863_);
lean_dec(v_k_4863_);
lean_dec(v_t_4862_);
return v_res_4864_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(uint8_t v___x_4865_, lean_object* v_val_4866_, lean_object* v_as_4867_, lean_object* v_as_x27_4868_, lean_object* v_b_4869_, lean_object* v_a_4870_, lean_object* v___y_4871_, lean_object* v___y_4872_){
_start:
{
lean_object* v___x_4874_; 
v___x_4874_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_4865_, v_val_4866_, v_as_x27_4868_, v_b_4869_, v___y_4871_, v___y_4872_);
return v___x_4874_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___boxed(lean_object* v___x_4875_, lean_object* v_val_4876_, lean_object* v_as_4877_, lean_object* v_as_x27_4878_, lean_object* v_b_4879_, lean_object* v_a_4880_, lean_object* v___y_4881_, lean_object* v___y_4882_, lean_object* v___y_4883_){
_start:
{
uint8_t v___x_95749__boxed_4884_; lean_object* v_res_4885_; 
v___x_95749__boxed_4884_ = lean_unbox(v___x_4875_);
v_res_4885_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(v___x_95749__boxed_4884_, v_val_4876_, v_as_4877_, v_as_x27_4878_, v_b_4879_, v_a_4880_, v___y_4881_, v___y_4882_);
lean_dec_ref(v___y_4881_);
lean_dec(v_as_x27_4878_);
lean_dec(v_as_4877_);
lean_dec_ref(v_val_4876_);
return v_res_4885_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(lean_object* v_as_4886_, lean_object* v_as_x27_4887_, lean_object* v_b_4888_, lean_object* v_a_4889_, lean_object* v___y_4890_, lean_object* v___y_4891_){
_start:
{
lean_object* v___x_4893_; 
v___x_4893_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4887_, v_b_4888_, v___y_4890_, v___y_4891_);
return v___x_4893_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___boxed(lean_object* v_as_4894_, lean_object* v_as_x27_4895_, lean_object* v_b_4896_, lean_object* v_a_4897_, lean_object* v___y_4898_, lean_object* v___y_4899_, lean_object* v___y_4900_){
_start:
{
lean_object* v_res_4901_; 
v_res_4901_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(v_as_4894_, v_as_x27_4895_, v_b_4896_, v_a_4897_, v___y_4898_, v___y_4899_);
lean_dec_ref(v___y_4898_);
lean_dec(v_as_x27_4895_);
lean_dec(v_as_4894_);
return v_res_4901_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(lean_object* v_as_4902_, lean_object* v_as_x27_4903_, lean_object* v_b_4904_, lean_object* v_a_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_){
_start:
{
lean_object* v___x_4909_; 
v___x_4909_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4903_, v_b_4904_, v___y_4906_, v___y_4907_);
return v___x_4909_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___boxed(lean_object* v_as_4910_, lean_object* v_as_x27_4911_, lean_object* v_b_4912_, lean_object* v_a_4913_, lean_object* v___y_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_){
_start:
{
lean_object* v_res_4917_; 
v_res_4917_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(v_as_4910_, v_as_x27_4911_, v_b_4912_, v_a_4913_, v___y_4914_, v___y_4915_);
lean_dec_ref(v___y_4914_);
lean_dec(v_as_x27_4911_);
lean_dec(v_as_4910_);
return v_res_4917_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(lean_object* v_as_4918_, lean_object* v_as_x27_4919_, lean_object* v_b_4920_, lean_object* v_a_4921_, lean_object* v___y_4922_, lean_object* v___y_4923_){
_start:
{
lean_object* v___x_4925_; 
v___x_4925_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4919_, v_b_4920_, v___y_4922_, v___y_4923_);
return v___x_4925_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___boxed(lean_object* v_as_4926_, lean_object* v_as_x27_4927_, lean_object* v_b_4928_, lean_object* v_a_4929_, lean_object* v___y_4930_, lean_object* v___y_4931_, lean_object* v___y_4932_){
_start:
{
lean_object* v_res_4933_; 
v_res_4933_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(v_as_4926_, v_as_x27_4927_, v_b_4928_, v_a_4929_, v___y_4930_, v___y_4931_);
lean_dec_ref(v___y_4930_);
lean_dec(v_as_x27_4927_);
lean_dec(v_as_4926_);
return v_res_4933_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1(void){
_start:
{
lean_object* v___x_4935_; lean_object* v___x_4936_; 
v___x_4935_ = l_Lean_versionString;
v___x_4936_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4936_, 0, v___x_4935_);
return v___x_4936_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2(void){
_start:
{
lean_object* v___x_4937_; lean_object* v___x_4938_; lean_object* v___x_4939_; 
v___x_4937_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1);
v___x_4938_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0));
v___x_4939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4939_, 0, v___x_4938_);
lean_ctor_set(v___x_4939_, 1, v___x_4937_);
return v___x_4939_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4(void){
_start:
{
lean_object* v___x_4941_; lean_object* v___x_4942_; 
v___x_4941_ = l_Lean_githash;
v___x_4942_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4942_, 0, v___x_4941_);
return v___x_4942_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5(void){
_start:
{
lean_object* v___x_4943_; lean_object* v___x_4944_; lean_object* v___x_4945_; 
v___x_4943_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4);
v___x_4944_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__3));
v___x_4945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4945_, 0, v___x_4944_);
lean_ctor_set(v___x_4945_, 1, v___x_4943_);
return v___x_4945_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6(void){
_start:
{
lean_object* v___x_4946_; lean_object* v___x_4947_; lean_object* v___x_4948_; 
v___x_4946_ = lean_box(0);
v___x_4947_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5);
v___x_4948_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4948_, 0, v___x_4947_);
lean_ctor_set(v___x_4948_, 1, v___x_4946_);
return v___x_4948_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7(void){
_start:
{
lean_object* v___x_4949_; lean_object* v___x_4950_; lean_object* v___x_4951_; 
v___x_4949_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6);
v___x_4950_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2);
v___x_4951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4951_, 0, v___x_4950_);
lean_ctor_set(v___x_4951_, 1, v___x_4949_);
return v___x_4951_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8(void){
_start:
{
lean_object* v___x_4952_; lean_object* v_leanMeta_4953_; 
v___x_4952_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7);
v_leanMeta_4953_ = l_Lean_Json_mkObj(v___x_4952_);
return v_leanMeta_4953_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18(void){
_start:
{
lean_object* v___x_4973_; lean_object* v_exporterMeta_4974_; 
v___x_4973_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__17));
v_exporterMeta_4974_ = l_Lean_Json_mkObj(v___x_4973_);
return v_exporterMeta_4974_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19(void){
_start:
{
lean_object* v___x_4975_; lean_object* v_formatMeta_4976_; 
v___x_4975_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16));
v_formatMeta_4976_ = l_Lean_Json_mkObj(v___x_4975_);
return v_formatMeta_4976_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22(void){
_start:
{
lean_object* v_exporterMeta_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; 
v_exporterMeta_4979_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18);
v___x_4980_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__21));
v___x_4981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4981_, 0, v___x_4980_);
lean_ctor_set(v___x_4981_, 1, v_exporterMeta_4979_);
return v___x_4981_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24(void){
_start:
{
lean_object* v_leanMeta_4983_; lean_object* v___x_4984_; lean_object* v___x_4985_; 
v_leanMeta_4983_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8);
v___x_4984_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__23));
v___x_4985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4985_, 0, v___x_4984_);
lean_ctor_set(v___x_4985_, 1, v_leanMeta_4983_);
return v___x_4985_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26(void){
_start:
{
lean_object* v_formatMeta_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; 
v_formatMeta_4987_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19);
v___x_4988_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__25));
v___x_4989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4989_, 0, v___x_4988_);
lean_ctor_set(v___x_4989_, 1, v_formatMeta_4987_);
return v___x_4989_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27(void){
_start:
{
lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; 
v___x_4990_ = lean_box(0);
v___x_4991_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26);
v___x_4992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4992_, 0, v___x_4991_);
lean_ctor_set(v___x_4992_, 1, v___x_4990_);
return v___x_4992_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28(void){
_start:
{
lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; 
v___x_4993_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27);
v___x_4994_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24);
v___x_4995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4995_, 0, v___x_4994_);
lean_ctor_set(v___x_4995_, 1, v___x_4993_);
return v___x_4995_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29(void){
_start:
{
lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; 
v___x_4996_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28);
v___x_4997_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22);
v___x_4998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4998_, 0, v___x_4997_);
lean_ctor_set(v___x_4998_, 1, v___x_4996_);
return v___x_4998_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30(void){
_start:
{
lean_object* v___x_4999_; lean_object* v___x_5000_; 
v___x_4999_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29);
v___x_5000_ = l_Lean_Json_mkObj(v___x_4999_);
return v___x_5000_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31(void){
_start:
{
lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; 
v___x_5001_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30);
v___x_5002_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_5003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5003_, 0, v___x_5002_);
lean_ctor_set(v___x_5003_, 1, v___x_5001_);
return v___x_5003_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32(void){
_start:
{
lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; 
v___x_5004_ = lean_box(0);
v___x_5005_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31);
v___x_5006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5006_, 0, v___x_5005_);
lean_ctor_set(v___x_5006_, 1, v___x_5004_);
return v___x_5006_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33(void){
_start:
{
lean_object* v___x_5007_; lean_object* v___x_5008_; 
v___x_5007_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32);
v___x_5008_ = l_Lean_Json_mkObj(v___x_5007_);
return v___x_5008_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata(void){
_start:
{
lean_object* v___x_5009_; 
v___x_5009_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33);
return v___x_5009_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__0(void){
_start:
{
lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; 
v___x_5010_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_5011_ = l___private_LeanExport_Basic_0__LeanExport_exportMetadata;
v___x_5012_ = l_Lean_Json_getObjVal_x3f(v___x_5011_, v___x_5010_);
return v___x_5012_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__2(void){
_start:
{
lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
v___x_5014_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_5015_ = lean_unsigned_to_nat(63u);
v___x_5016_ = lean_unsigned_to_nat(428u);
v___x_5017_ = ((lean_object*)(l_LeanExport_dumpMetadata___closed__1));
v___x_5018_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_5019_ = l_mkPanicMessageWithDecl(v___x_5018_, v___x_5017_, v___x_5016_, v___x_5015_, v___x_5014_);
return v___x_5019_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata(lean_object* v_a_5020_, lean_object* v_a_5021_){
_start:
{
lean_object* v___x_5023_; 
v___x_5023_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__0, &l_LeanExport_dumpMetadata___closed__0_once, _init_l_LeanExport_dumpMetadata___closed__0);
if (lean_ptr_tag(v___x_5023_) == 0)
{
lean_object* v___x_5024_; lean_object* v___x_5025_; 
v___x_5024_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__2, &l_LeanExport_dumpMetadata___closed__2_once, _init_l_LeanExport_dumpMetadata___closed__2);
v___x_5025_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_5024_, v_a_5020_, v_a_5021_);
return v___x_5025_;
}
else
{
lean_object* v_a_5026_; lean_object* v_out_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; lean_object* v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; uint8_t v___x_5035_; 
v_a_5026_ = lean_ctor_get(v___x_5023_, 0);
v_out_5027_ = lean_ctor_get(v_a_5020_, 1);
lean_inc(v_a_5026_);
v___x_5028_ = l_Lean_Json_compress(v_a_5026_);
v___x_5029_ = lean_st_ref_take(v_out_5027_);
v___x_5030_ = l_LeanExport_Scan_writeHeaderLine(v___x_5028_, v___x_5029_);
lean_dec_ref(v___x_5028_);
v___x_5031_ = lean_st_ref_put(v_out_5027_, v___x_5030_);
v___x_5032_ = lean_st_ref_get(v_out_5027_);
v___x_5033_ = lean_unsigned_to_nat(1048576u);
v___x_5034_ = lean_byte_array_size(v___x_5032_);
lean_dec(v___x_5032_);
v___x_5035_ = lean_nat_dec_le(v___x_5033_, v___x_5034_);
if (v___x_5035_ == 0)
{
lean_object* v___x_5036_; lean_object* v___x_5037_; lean_object* v___x_5038_; 
v___x_5036_ = lean_box(0);
v___x_5037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5037_, 0, v___x_5036_);
lean_ctor_set(v___x_5037_, 1, v_a_5021_);
v___x_5038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5038_, 0, v___x_5037_);
return v___x_5038_;
}
else
{
lean_object* v___x_5039_; 
v___x_5039_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_5027_);
if (lean_ptr_tag(v___x_5039_) == 0)
{
lean_object* v_a_5040_; lean_object* v___x_5042_; uint8_t v_isShared_5043_; uint8_t v_isSharedCheck_5048_; 
v_a_5040_ = lean_ctor_get(v___x_5039_, 0);
v_isSharedCheck_5048_ = !lean_is_exclusive(v___x_5039_);
if (v_isSharedCheck_5048_ == 0)
{
v___x_5042_ = v___x_5039_;
v_isShared_5043_ = v_isSharedCheck_5048_;
goto v_resetjp_5041_;
}
else
{
lean_inc(v_a_5040_);
lean_dec(v___x_5039_);
v___x_5042_ = lean_box(0);
v_isShared_5043_ = v_isSharedCheck_5048_;
goto v_resetjp_5041_;
}
v_resetjp_5041_:
{
lean_object* v___x_5044_; lean_object* v___x_5046_; 
v___x_5044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5044_, 0, v_a_5040_);
lean_ctor_set(v___x_5044_, 1, v_a_5021_);
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 0, v___x_5044_);
v___x_5046_ = v___x_5042_;
goto v_reusejp_5045_;
}
else
{
lean_object* v_reuseFailAlloc_5047_; 
v_reuseFailAlloc_5047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5047_, 0, v___x_5044_);
v___x_5046_ = v_reuseFailAlloc_5047_;
goto v_reusejp_5045_;
}
v_reusejp_5045_:
{
return v___x_5046_;
}
}
}
else
{
lean_object* v_a_5049_; lean_object* v___x_5051_; uint8_t v_isShared_5052_; uint8_t v_isSharedCheck_5056_; 
lean_dec_ref(v_a_5021_);
v_a_5049_ = lean_ctor_get(v___x_5039_, 0);
v_isSharedCheck_5056_ = !lean_is_exclusive(v___x_5039_);
if (v_isSharedCheck_5056_ == 0)
{
v___x_5051_ = v___x_5039_;
v_isShared_5052_ = v_isSharedCheck_5056_;
goto v_resetjp_5050_;
}
else
{
lean_inc(v_a_5049_);
lean_dec(v___x_5039_);
v___x_5051_ = lean_box(0);
v_isShared_5052_ = v_isSharedCheck_5056_;
goto v_resetjp_5050_;
}
v_resetjp_5050_:
{
lean_object* v___x_5054_; 
if (v_isShared_5052_ == 0)
{
v___x_5054_ = v___x_5051_;
goto v_reusejp_5053_;
}
else
{
lean_object* v_reuseFailAlloc_5055_; 
v_reuseFailAlloc_5055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5055_, 0, v_a_5049_);
v___x_5054_ = v_reuseFailAlloc_5055_;
goto v_reusejp_5053_;
}
v_reusejp_5053_:
{
return v___x_5054_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata___boxed(lean_object* v_a_5057_, lean_object* v_a_5058_, lean_object* v_a_5059_){
_start:
{
lean_object* v_res_5060_; 
v_res_5060_ = l_LeanExport_dumpMetadata(v_a_5057_, v_a_5058_);
lean_dec_ref(v_a_5057_);
return v_res_5060_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(lean_object* v_as_x27_5061_, lean_object* v_b_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_){
_start:
{
if (!lean_is_scalar(v_as_x27_5061_))
{
lean_object* v_head_5068_; lean_object* v_tail_5069_; lean_object* v_visitedNames_5070_; lean_object* v_visitedLevels_5071_; lean_object* v_visitedExprs_5072_; lean_object* v_visitedConstants_5073_; uint8_t v_exportMData_5074_; uint8_t v_exportUnsafe_5075_; uint8_t v_ignoreMissing_5076_; lean_object* v_recursorMap_5077_; lean_object* v___x_5079_; uint8_t v_isShared_5080_; uint8_t v_isSharedCheck_5090_; 
v_head_5068_ = lean_ctor_get(v_as_x27_5061_, 0);
v_tail_5069_ = lean_ctor_get(v_as_x27_5061_, 1);
v_visitedNames_5070_ = lean_ctor_get(v___y_5064_, 0);
v_visitedLevels_5071_ = lean_ctor_get(v___y_5064_, 1);
v_visitedExprs_5072_ = lean_ctor_get(v___y_5064_, 2);
v_visitedConstants_5073_ = lean_ctor_get(v___y_5064_, 3);
v_exportMData_5074_ = lean_ctor_get_uint8(v___y_5064_, sizeof(void*)*6);
v_exportUnsafe_5075_ = lean_ctor_get_uint8(v___y_5064_, sizeof(void*)*6 + 1);
v_ignoreMissing_5076_ = lean_ctor_get_uint8(v___y_5064_, sizeof(void*)*6 + 2);
v_recursorMap_5077_ = lean_ctor_get(v___y_5064_, 5);
v_isSharedCheck_5090_ = !lean_is_exclusive(v___y_5064_);
if (v_isSharedCheck_5090_ == 0)
{
lean_object* v_unused_5091_; 
v_unused_5091_ = lean_ctor_get(v___y_5064_, 4);
lean_dec(v_unused_5091_);
v___x_5079_ = v___y_5064_;
v_isShared_5080_ = v_isSharedCheck_5090_;
goto v_resetjp_5078_;
}
else
{
lean_inc(v_recursorMap_5077_);
lean_inc(v_visitedConstants_5073_);
lean_inc(v_visitedExprs_5072_);
lean_inc(v_visitedLevels_5071_);
lean_inc(v_visitedNames_5070_);
lean_dec(v___y_5064_);
v___x_5079_ = lean_box(0);
v_isShared_5080_ = v_isSharedCheck_5090_;
goto v_resetjp_5078_;
}
v_resetjp_5078_:
{
lean_object* v___x_5081_; lean_object* v___x_5082_; lean_object* v___x_5084_; 
v___x_5081_ = lean_box(0);
v___x_5082_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_5080_ == 0)
{
lean_ctor_set(v___x_5079_, 4, v___x_5082_);
v___x_5084_ = v___x_5079_;
goto v_reusejp_5083_;
}
else
{
lean_object* v_reuseFailAlloc_5089_; 
v_reuseFailAlloc_5089_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_5089_, 0, v_visitedNames_5070_);
lean_ctor_set(v_reuseFailAlloc_5089_, 1, v_visitedLevels_5071_);
lean_ctor_set(v_reuseFailAlloc_5089_, 2, v_visitedExprs_5072_);
lean_ctor_set(v_reuseFailAlloc_5089_, 3, v_visitedConstants_5073_);
lean_ctor_set(v_reuseFailAlloc_5089_, 4, v___x_5082_);
lean_ctor_set(v_reuseFailAlloc_5089_, 5, v_recursorMap_5077_);
lean_ctor_set_uint8(v_reuseFailAlloc_5089_, sizeof(void*)*6, v_exportMData_5074_);
lean_ctor_set_uint8(v_reuseFailAlloc_5089_, sizeof(void*)*6 + 1, v_exportUnsafe_5075_);
lean_ctor_set_uint8(v_reuseFailAlloc_5089_, sizeof(void*)*6 + 2, v_ignoreMissing_5076_);
v___x_5084_ = v_reuseFailAlloc_5089_;
goto v_reusejp_5083_;
}
v_reusejp_5083_:
{
lean_object* v___x_5085_; 
lean_inc(v_head_5068_);
v___x_5085_ = l_LeanExport_dumpConstant(v_head_5068_, v___y_5063_, v___x_5084_);
if (lean_ptr_tag(v___x_5085_) == 0)
{
lean_object* v_a_5086_; lean_object* v_snd_5087_; 
v_a_5086_ = lean_ctor_get(v___x_5085_, 0);
lean_inc(v_a_5086_);
lean_dec_ref_known(v___x_5085_, 1);
v_snd_5087_ = lean_ctor_get(v_a_5086_, 1);
lean_inc(v_snd_5087_);
lean_dec(v_a_5086_);
v_as_x27_5061_ = v_tail_5069_;
v_b_5062_ = v___x_5081_;
v___y_5064_ = v_snd_5087_;
goto _start;
}
else
{
return v___x_5085_;
}
}
}
}
else
{
lean_object* v___x_5066_; lean_object* v___x_5067_; 
v___x_5066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5066_, 0, v_b_5062_);
lean_ctor_set(v___x_5066_, 1, v___y_5064_);
v___x_5067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5067_, 0, v___x_5066_);
return v___x_5067_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg___boxed(lean_object* v_as_x27_5092_, lean_object* v_b_5093_, lean_object* v___y_5094_, lean_object* v___y_5095_, lean_object* v___y_5096_){
_start:
{
lean_object* v_res_5097_; 
v_res_5097_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_5092_, v_b_5093_, v___y_5094_, v___y_5095_);
lean_dec_ref(v___y_5094_);
lean_dec(v_as_x27_5092_);
return v_res_5097_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0(lean_object* v_env_5098_, lean_object* v_cliOptions_5099_, lean_object* v___y_5100_, lean_object* v___y_5101_, lean_object* v___y_5102_){
_start:
{
lean_object* v___x_5104_; 
v___x_5104_ = l_LeanExport_initState(v_env_5098_, v_cliOptions_5099_, v___y_5101_, v___y_5102_);
if (lean_ptr_tag(v___x_5104_) == 0)
{
lean_object* v_a_5105_; lean_object* v_snd_5106_; lean_object* v___x_5107_; 
v_a_5105_ = lean_ctor_get(v___x_5104_, 0);
lean_inc(v_a_5105_);
lean_dec_ref_known(v___x_5104_, 1);
v_snd_5106_ = lean_ctor_get(v_a_5105_, 1);
lean_inc(v_snd_5106_);
lean_dec(v_a_5105_);
v___x_5107_ = l_LeanExport_dumpMetadata(v___y_5101_, v_snd_5106_);
if (lean_ptr_tag(v___x_5107_) == 0)
{
lean_object* v_a_5108_; lean_object* v_snd_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; 
v_a_5108_ = lean_ctor_get(v___x_5107_, 0);
lean_inc(v_a_5108_);
lean_dec_ref_known(v___x_5107_, 1);
v_snd_5109_ = lean_ctor_get(v_a_5108_, 1);
lean_inc(v_snd_5109_);
lean_dec(v_a_5108_);
v___x_5110_ = lean_box(0);
v___x_5111_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v___y_5100_, v___x_5110_, v___y_5101_, v_snd_5109_);
if (lean_ptr_tag(v___x_5111_) == 0)
{
lean_object* v_a_5112_; lean_object* v___x_5114_; uint8_t v_isShared_5115_; uint8_t v_isSharedCheck_5128_; 
v_a_5112_ = lean_ctor_get(v___x_5111_, 0);
v_isSharedCheck_5128_ = !lean_is_exclusive(v___x_5111_);
if (v_isSharedCheck_5128_ == 0)
{
v___x_5114_ = v___x_5111_;
v_isShared_5115_ = v_isSharedCheck_5128_;
goto v_resetjp_5113_;
}
else
{
lean_inc(v_a_5112_);
lean_dec(v___x_5111_);
v___x_5114_ = lean_box(0);
v_isShared_5115_ = v_isSharedCheck_5128_;
goto v_resetjp_5113_;
}
v_resetjp_5113_:
{
lean_object* v_snd_5116_; lean_object* v___x_5118_; uint8_t v_isShared_5119_; uint8_t v_isSharedCheck_5126_; 
v_snd_5116_ = lean_ctor_get(v_a_5112_, 1);
v_isSharedCheck_5126_ = !lean_is_exclusive(v_a_5112_);
if (v_isSharedCheck_5126_ == 0)
{
lean_object* v_unused_5127_; 
v_unused_5127_ = lean_ctor_get(v_a_5112_, 0);
lean_dec(v_unused_5127_);
v___x_5118_ = v_a_5112_;
v_isShared_5119_ = v_isSharedCheck_5126_;
goto v_resetjp_5117_;
}
else
{
lean_inc(v_snd_5116_);
lean_dec(v_a_5112_);
v___x_5118_ = lean_box(0);
v_isShared_5119_ = v_isSharedCheck_5126_;
goto v_resetjp_5117_;
}
v_resetjp_5117_:
{
lean_object* v___x_5121_; 
if (v_isShared_5119_ == 0)
{
lean_ctor_set(v___x_5118_, 0, v___x_5110_);
v___x_5121_ = v___x_5118_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5125_; 
v_reuseFailAlloc_5125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5125_, 0, v___x_5110_);
lean_ctor_set(v_reuseFailAlloc_5125_, 1, v_snd_5116_);
v___x_5121_ = v_reuseFailAlloc_5125_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
lean_object* v___x_5123_; 
if (v_isShared_5115_ == 0)
{
lean_ctor_set(v___x_5114_, 0, v___x_5121_);
v___x_5123_ = v___x_5114_;
goto v_reusejp_5122_;
}
else
{
lean_object* v_reuseFailAlloc_5124_; 
v_reuseFailAlloc_5124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5124_, 0, v___x_5121_);
v___x_5123_ = v_reuseFailAlloc_5124_;
goto v_reusejp_5122_;
}
v_reusejp_5122_:
{
return v___x_5123_;
}
}
}
}
}
else
{
return v___x_5111_;
}
}
else
{
return v___x_5107_;
}
}
else
{
return v___x_5104_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0___boxed(lean_object* v_env_5129_, lean_object* v_cliOptions_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_){
_start:
{
lean_object* v_res_5135_; 
v_res_5135_ = l_LeanExport_dumpEnv___lam__0(v_env_5129_, v_cliOptions_5130_, v___y_5131_, v___y_5132_, v___y_5133_);
lean_dec_ref(v___y_5132_);
lean_dec(v___y_5131_);
lean_dec(v_cliOptions_5130_);
lean_dec_ref(v_env_5129_);
return v_res_5135_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(lean_object* v_a_5136_, lean_object* v_a_5137_){
_start:
{
if (!lean_is_scalar(v_a_5136_))
{
lean_object* v_head_5139_; lean_object* v_tail_5140_; lean_object* v___x_5142_; uint8_t v_isShared_5143_; uint8_t v_isSharedCheck_5149_; 
v_head_5139_ = lean_ctor_get(v_a_5136_, 0);
v_tail_5140_ = lean_ctor_get(v_a_5136_, 1);
v_isSharedCheck_5149_ = !lean_is_exclusive(v_a_5136_);
if (v_isSharedCheck_5149_ == 0)
{
v___x_5142_ = v_a_5136_;
v_isShared_5143_ = v_isSharedCheck_5149_;
goto v_resetjp_5141_;
}
else
{
lean_inc(v_tail_5140_);
lean_inc(v_head_5139_);
lean_dec(v_a_5136_);
v___x_5142_ = lean_box(0);
v_isShared_5143_ = v_isSharedCheck_5149_;
goto v_resetjp_5141_;
}
v_resetjp_5141_:
{
lean_object* v_fst_5144_; lean_object* v___x_5146_; 
v_fst_5144_ = lean_ctor_get(v_head_5139_, 0);
lean_inc(v_fst_5144_);
lean_dec(v_head_5139_);
if (v_isShared_5143_ == 0)
{
lean_ctor_set(v___x_5142_, 1, v_a_5137_);
lean_ctor_set(v___x_5142_, 0, v_fst_5144_);
v___x_5146_ = v___x_5142_;
goto v_reusejp_5145_;
}
else
{
lean_object* v_reuseFailAlloc_5148_; 
v_reuseFailAlloc_5148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5148_, 0, v_fst_5144_);
lean_ctor_set(v_reuseFailAlloc_5148_, 1, v_a_5137_);
v___x_5146_ = v_reuseFailAlloc_5148_;
goto v_reusejp_5145_;
}
v_reusejp_5145_:
{
v_a_5136_ = v_tail_5140_;
v_a_5137_ = v___x_5146_;
goto _start;
}
}
}
else
{
lean_object* v___x_5138_; 
v___x_5138_ = l_List_reverse___redArg(v_a_5137_);
return v___x_5138_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv(lean_object* v_env_5150_, lean_object* v_constants_x3f_5151_, lean_object* v_cliOptions_5152_){
_start:
{
lean_object* v___y_5155_; 
if (!lean_is_scalar(v_constants_x3f_5151_))
{
lean_object* v_val_5162_; 
v_val_5162_ = lean_ctor_get(v_constants_x3f_5151_, 0);
lean_inc(v_val_5162_);
lean_dec_ref_known(v_constants_x3f_5151_, 1);
v___y_5155_ = v_val_5162_;
goto v___jp_5154_;
}
else
{
lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; 
v___x_5158_ = l_Lean_Environment_constants(v_env_5150_);
v___x_5159_ = l_Lean_ConstMap_toList(v___x_5158_);
v___x_5160_ = lean_box(0);
v___x_5161_ = l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(v___x_5159_, v___x_5160_);
v___y_5155_ = v___x_5161_;
goto v___jp_5154_;
}
v___jp_5154_:
{
lean_object* v___f_5156_; lean_object* v___x_5157_; 
lean_inc_ref(v_env_5150_);
v___f_5156_ = lean_alloc_closure((void*)(l_LeanExport_dumpEnv___lam__0___boxed), 6, 3);
lean_closure_set(v___f_5156_, 0, v_env_5150_);
lean_closure_set(v___f_5156_, 1, v_cliOptions_5152_);
lean_closure_set(v___f_5156_, 2, v___y_5155_);
v___x_5157_ = l_LeanExport_M_run___redArg(v_env_5150_, v___f_5156_);
return v___x_5157_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___boxed(lean_object* v_env_5163_, lean_object* v_constants_x3f_5164_, lean_object* v_cliOptions_5165_, lean_object* v_a_5166_){
_start:
{
lean_object* v_res_5167_; 
v_res_5167_ = l_LeanExport_dumpEnv(v_env_5163_, v_constants_x3f_5164_, v_cliOptions_5165_);
return v_res_5167_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(lean_object* v_as_5168_, lean_object* v_as_x27_5169_, lean_object* v_b_5170_, lean_object* v_a_5171_, lean_object* v___y_5172_, lean_object* v___y_5173_){
_start:
{
lean_object* v___x_5175_; 
v___x_5175_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_5169_, v_b_5170_, v___y_5172_, v___y_5173_);
return v___x_5175_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___boxed(lean_object* v_as_5176_, lean_object* v_as_x27_5177_, lean_object* v_b_5178_, lean_object* v_a_5179_, lean_object* v___y_5180_, lean_object* v___y_5181_, lean_object* v___y_5182_){
_start:
{
lean_object* v_res_5183_; 
v_res_5183_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(v_as_5176_, v_as_x27_5177_, v_b_5178_, v_a_5179_, v___y_5180_, v___y_5181_);
lean_dec_ref(v___y_5180_);
lean_dec(v_as_x27_5177_);
lean_dec(v_as_5176_);
return v_res_5183_;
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
