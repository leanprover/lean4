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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 132, .m_capacity = 132, .m_length = 131, .m_data = "assertion violation: ((!recVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1800.0 ).exportUnsafe)\n        "};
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
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 135, .m_capacity = 135, .m_length = 134, .m_data = "assertion violation: ((!ctorVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1559.0 ).exportUnsafe)\n          "};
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
static const lean_ctor_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Constant "};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = " not found in environment."};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4_value;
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
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 127, .m_capacity = 127, .m_length = 126, .m_data = "assertion violation: ((!val.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1483.0 ).exportUnsafe)\n      "};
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
default: 
{
uint8_t v___x_14_; 
v___x_14_ = 3;
return v___x_14_;
}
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
switch(lean_obj_tag(v_x_19_))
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
default: 
{
uint32_t v_a_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_a_22_ = lean_ctor_get_uint32(v_x_19_, 0);
v___x_23_ = lean_uint32_to_nat(v_a_22_);
v___x_24_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_24_, 0, v___x_23_);
return v___x_24_;
}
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
default: 
{
lean_object* v___x_35_; 
v___x_35_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_QuotKind_spelling___closed__3));
return v___x_35_;
}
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
default: 
{
lean_object* v___x_45_; 
v___x_45_ = ((lean_object*)(l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling___closed__2));
return v___x_45_;
}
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
if (lean_obj_tag(v_a_49_) == 0)
{
lean_object* v___x_51_; 
v___x_51_ = l_List_reverse___redArg(v_a_50_);
return v___x_51_;
}
else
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
if (lean_obj_tag(v___x_115_) == 0)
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
if (lean_obj_tag(v_x_140_) == 0)
{
lean_dec(v_b_139_);
lean_dec(v_a_138_);
return v_x_140_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_156_, lean_object* v_x_157_){
_start:
{
if (lean_obj_tag(v_x_157_) == 0)
{
return v_x_156_;
}
else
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
lean_object* v_es_192_; lean_object* v___x_193_; lean_object* v_source_194_; lean_object* v_target_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v_es_192_ = lean_array_fget(v_source_188_, v_i_187_);
v___x_193_ = lean_box(0);
v_source_194_ = lean_array_fset(v_source_188_, v_i_187_, v___x_193_);
v_target_195_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_target_189_, v_es_192_);
v___x_196_ = lean_unsigned_to_nat(1u);
v___x_197_ = lean_nat_add(v_i_187_, v___x_196_);
lean_dec(v_i_187_);
v_i_187_ = v___x_197_;
v_source_188_ = v_source_194_;
v_target_189_ = v_target_195_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(lean_object* v_data_199_){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v_nbuckets_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_200_ = lean_array_get_size(v_data_199_);
v___x_201_ = lean_unsigned_to_nat(2u);
v_nbuckets_202_ = lean_nat_mul(v___x_200_, v___x_201_);
v___x_203_ = lean_unsigned_to_nat(0u);
v___x_204_ = lean_box(0);
v___x_205_ = lean_mk_array(v_nbuckets_202_, v___x_204_);
v___x_206_ = lean_array_propagate_mark(v_data_199_, v___x_205_);
v___x_207_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v___x_203_, v_data_199_, v___x_206_);
return v___x_207_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(lean_object* v_a_208_, lean_object* v_x_209_){
_start:
{
if (lean_obj_tag(v_x_209_) == 0)
{
uint8_t v___x_210_; 
v___x_210_ = 0;
return v___x_210_;
}
else
{
lean_object* v_key_211_; lean_object* v_tail_212_; uint8_t v___x_213_; 
v_key_211_ = lean_ctor_get(v_x_209_, 0);
v_tail_212_ = lean_ctor_get(v_x_209_, 2);
v___x_213_ = lean_name_eq(v_key_211_, v_a_208_);
if (v___x_213_ == 0)
{
v_x_209_ = v_tail_212_;
goto _start;
}
else
{
return v___x_213_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg___boxed(lean_object* v_a_215_, lean_object* v_x_216_){
_start:
{
uint8_t v_res_217_; lean_object* v_r_218_; 
v_res_217_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_215_, v_x_216_);
lean_dec(v_x_216_);
lean_dec(v_a_215_);
v_r_218_ = lean_box(v_res_217_);
return v_r_218_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(lean_object* v_m_219_, lean_object* v_a_220_, lean_object* v_b_221_){
_start:
{
lean_object* v_size_222_; lean_object* v_buckets_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_269_; 
v_size_222_ = lean_ctor_get(v_m_219_, 0);
v_buckets_223_ = lean_ctor_get(v_m_219_, 1);
v_isSharedCheck_269_ = !lean_is_exclusive(v_m_219_);
if (v_isSharedCheck_269_ == 0)
{
v___x_225_ = v_m_219_;
v_isShared_226_ = v_isSharedCheck_269_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_buckets_223_);
lean_inc(v_size_222_);
lean_dec(v_m_219_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_269_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v___x_227_; uint64_t v___y_229_; 
v___x_227_ = lean_array_get_size(v_buckets_223_);
if (lean_obj_tag(v_a_220_) == 0)
{
uint64_t v___x_267_; 
v___x_267_ = 1723ULL;
v___y_229_ = v___x_267_;
goto v___jp_228_;
}
else
{
uint64_t v_hash_268_; 
v_hash_268_ = lean_ctor_get_uint64(v_a_220_, sizeof(void*)*2);
v___y_229_ = v_hash_268_;
goto v___jp_228_;
}
v___jp_228_:
{
uint64_t v___x_230_; uint64_t v___x_231_; uint64_t v_fold_232_; uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v___x_235_; size_t v___x_236_; size_t v___x_237_; size_t v___x_238_; size_t v___x_239_; size_t v___x_240_; lean_object* v_bkt_241_; uint8_t v___x_242_; 
v___x_230_ = 32ULL;
v___x_231_ = lean_uint64_shift_right(v___y_229_, v___x_230_);
v_fold_232_ = lean_uint64_xor(v___y_229_, v___x_231_);
v___x_233_ = 16ULL;
v___x_234_ = lean_uint64_shift_right(v_fold_232_, v___x_233_);
v___x_235_ = lean_uint64_xor(v_fold_232_, v___x_234_);
v___x_236_ = lean_uint64_to_usize(v___x_235_);
v___x_237_ = lean_usize_of_nat(v___x_227_);
v___x_238_ = ((size_t)1ULL);
v___x_239_ = lean_usize_sub(v___x_237_, v___x_238_);
v___x_240_ = lean_usize_land(v___x_236_, v___x_239_);
v_bkt_241_ = lean_array_uget_borrowed(v_buckets_223_, v___x_240_);
v___x_242_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_220_, v_bkt_241_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v_size_x27_244_; lean_object* v___x_245_; lean_object* v_buckets_x27_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_243_ = lean_unsigned_to_nat(1u);
v_size_x27_244_ = lean_nat_add(v_size_222_, v___x_243_);
lean_dec(v_size_222_);
lean_inc(v_bkt_241_);
v___x_245_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_245_, 0, v_a_220_);
lean_ctor_set(v___x_245_, 1, v_b_221_);
lean_ctor_set(v___x_245_, 2, v_bkt_241_);
v_buckets_x27_246_ = lean_array_uset(v_buckets_223_, v___x_240_, v___x_245_);
v___x_247_ = lean_unsigned_to_nat(4u);
v___x_248_ = lean_nat_mul(v_size_x27_244_, v___x_247_);
v___x_249_ = lean_unsigned_to_nat(3u);
v___x_250_ = lean_nat_div(v___x_248_, v___x_249_);
lean_dec(v___x_248_);
v___x_251_ = lean_array_get_size(v_buckets_x27_246_);
v___x_252_ = lean_nat_dec_le(v___x_250_, v___x_251_);
lean_dec(v___x_250_);
if (v___x_252_ == 0)
{
lean_object* v_val_253_; lean_object* v___x_255_; 
v_val_253_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_buckets_x27_246_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 1, v_val_253_);
lean_ctor_set(v___x_225_, 0, v_size_x27_244_);
v___x_255_ = v___x_225_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_size_x27_244_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_val_253_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
else
{
lean_object* v___x_258_; 
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 1, v_buckets_x27_246_);
lean_ctor_set(v___x_225_, 0, v_size_x27_244_);
v___x_258_ = v___x_225_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_size_x27_244_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_buckets_x27_246_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
else
{
lean_object* v___x_260_; lean_object* v_buckets_x27_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_265_; 
lean_inc(v_bkt_241_);
v___x_260_ = lean_box(0);
v_buckets_x27_261_ = lean_array_uset(v_buckets_223_, v___x_240_, v___x_260_);
v___x_262_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_220_, v_b_221_, v_bkt_241_);
v___x_263_ = lean_array_uset(v_buckets_x27_261_, v___x_240_, v___x_262_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 1, v___x_263_);
v___x_265_ = v___x_225_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_size_222_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v___x_263_);
v___x_265_ = v_reuseFailAlloc_266_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
return v___x_265_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(lean_object* v_a_270_, lean_object* v_b_271_, lean_object* v_x_272_){
_start:
{
if (lean_obj_tag(v_x_272_) == 0)
{
lean_dec(v_b_271_);
lean_dec(v_a_270_);
return v_x_272_;
}
else
{
lean_object* v_key_273_; lean_object* v_value_274_; lean_object* v_tail_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_287_; 
v_key_273_ = lean_ctor_get(v_x_272_, 0);
v_value_274_ = lean_ctor_get(v_x_272_, 1);
v_tail_275_ = lean_ctor_get(v_x_272_, 2);
v_isSharedCheck_287_ = !lean_is_exclusive(v_x_272_);
if (v_isSharedCheck_287_ == 0)
{
v___x_277_ = v_x_272_;
v_isShared_278_ = v_isSharedCheck_287_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_tail_275_);
lean_inc(v_value_274_);
lean_inc(v_key_273_);
lean_dec(v_x_272_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_287_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
uint8_t v___x_279_; 
v___x_279_ = lean_level_eq(v_key_273_, v_a_270_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_280_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_270_, v_b_271_, v_tail_275_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 2, v___x_280_);
v___x_282_ = v___x_277_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_key_273_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_value_274_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v___x_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
else
{
lean_object* v___x_285_; 
lean_dec(v_value_274_);
lean_dec(v_key_273_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v_b_271_);
lean_ctor_set(v___x_277_, 0, v_a_270_);
v___x_285_ = v___x_277_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_a_270_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_b_271_);
lean_ctor_set(v_reuseFailAlloc_286_, 2, v_tail_275_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(lean_object* v_x_288_, lean_object* v_x_289_){
_start:
{
if (lean_obj_tag(v_x_289_) == 0)
{
return v_x_288_;
}
else
{
lean_object* v_key_290_; lean_object* v_value_291_; lean_object* v_tail_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_315_; 
v_key_290_ = lean_ctor_get(v_x_289_, 0);
v_value_291_ = lean_ctor_get(v_x_289_, 1);
v_tail_292_ = lean_ctor_get(v_x_289_, 2);
v_isSharedCheck_315_ = !lean_is_exclusive(v_x_289_);
if (v_isSharedCheck_315_ == 0)
{
v___x_294_ = v_x_289_;
v_isShared_295_ = v_isSharedCheck_315_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_tail_292_);
lean_inc(v_value_291_);
lean_inc(v_key_290_);
lean_dec(v_x_289_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_315_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v___x_296_; uint64_t v___x_297_; uint64_t v___x_298_; uint64_t v___x_299_; uint64_t v_fold_300_; uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; size_t v___x_304_; size_t v___x_305_; size_t v___x_306_; size_t v___x_307_; size_t v___x_308_; lean_object* v___x_309_; lean_object* v___x_311_; 
v___x_296_ = lean_array_get_size(v_x_288_);
v___x_297_ = l_Lean_Level_hash(v_key_290_);
v___x_298_ = 32ULL;
v___x_299_ = lean_uint64_shift_right(v___x_297_, v___x_298_);
v_fold_300_ = lean_uint64_xor(v___x_297_, v___x_299_);
v___x_301_ = 16ULL;
v___x_302_ = lean_uint64_shift_right(v_fold_300_, v___x_301_);
v___x_303_ = lean_uint64_xor(v_fold_300_, v___x_302_);
v___x_304_ = lean_uint64_to_usize(v___x_303_);
v___x_305_ = lean_usize_of_nat(v___x_296_);
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_sub(v___x_305_, v___x_306_);
v___x_308_ = lean_usize_land(v___x_304_, v___x_307_);
v___x_309_ = lean_array_uget_borrowed(v_x_288_, v___x_308_);
lean_inc(v___x_309_);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 2, v___x_309_);
v___x_311_ = v___x_294_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_key_290_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v_value_291_);
lean_ctor_set(v_reuseFailAlloc_314_, 2, v___x_309_);
v___x_311_ = v_reuseFailAlloc_314_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_312_; 
v___x_312_ = lean_array_uset(v_x_288_, v___x_308_, v___x_311_);
v_x_288_ = v___x_312_;
v_x_289_ = v_tail_292_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(lean_object* v_i_316_, lean_object* v_source_317_, lean_object* v_target_318_){
_start:
{
lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_319_ = lean_array_get_size(v_source_317_);
v___x_320_ = lean_nat_dec_lt(v_i_316_, v___x_319_);
if (v___x_320_ == 0)
{
lean_dec_ref(v_source_317_);
lean_dec(v_i_316_);
return v_target_318_;
}
else
{
lean_object* v_es_321_; lean_object* v___x_322_; lean_object* v_source_323_; lean_object* v_target_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v_es_321_ = lean_array_fget(v_source_317_, v_i_316_);
v___x_322_ = lean_box(0);
v_source_323_ = lean_array_fset(v_source_317_, v_i_316_, v___x_322_);
v_target_324_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_target_318_, v_es_321_);
v___x_325_ = lean_unsigned_to_nat(1u);
v___x_326_ = lean_nat_add(v_i_316_, v___x_325_);
lean_dec(v_i_316_);
v_i_316_ = v___x_326_;
v_source_317_ = v_source_323_;
v_target_318_ = v_target_324_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(lean_object* v_data_328_){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v_nbuckets_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_329_ = lean_array_get_size(v_data_328_);
v___x_330_ = lean_unsigned_to_nat(2u);
v_nbuckets_331_ = lean_nat_mul(v___x_329_, v___x_330_);
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_box(0);
v___x_334_ = lean_mk_array(v_nbuckets_331_, v___x_333_);
v___x_335_ = lean_array_propagate_mark(v_data_328_, v___x_334_);
v___x_336_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v___x_332_, v_data_328_, v___x_335_);
return v___x_336_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(lean_object* v_a_337_, lean_object* v_x_338_){
_start:
{
if (lean_obj_tag(v_x_338_) == 0)
{
uint8_t v___x_339_; 
v___x_339_ = 0;
return v___x_339_;
}
else
{
lean_object* v_key_340_; lean_object* v_tail_341_; uint8_t v___x_342_; 
v_key_340_ = lean_ctor_get(v_x_338_, 0);
v_tail_341_ = lean_ctor_get(v_x_338_, 2);
v___x_342_ = lean_level_eq(v_key_340_, v_a_337_);
if (v___x_342_ == 0)
{
v_x_338_ = v_tail_341_;
goto _start;
}
else
{
return v___x_342_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg___boxed(lean_object* v_a_344_, lean_object* v_x_345_){
_start:
{
uint8_t v_res_346_; lean_object* v_r_347_; 
v_res_346_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_344_, v_x_345_);
lean_dec(v_x_345_);
lean_dec(v_a_344_);
v_r_347_ = lean_box(v_res_346_);
return v_r_347_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(lean_object* v_m_348_, lean_object* v_a_349_, lean_object* v_b_350_){
_start:
{
lean_object* v_size_351_; lean_object* v_buckets_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_395_; 
v_size_351_ = lean_ctor_get(v_m_348_, 0);
v_buckets_352_ = lean_ctor_get(v_m_348_, 1);
v_isSharedCheck_395_ = !lean_is_exclusive(v_m_348_);
if (v_isSharedCheck_395_ == 0)
{
v___x_354_ = v_m_348_;
v_isShared_355_ = v_isSharedCheck_395_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_buckets_352_);
lean_inc(v_size_351_);
lean_dec(v_m_348_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_395_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; uint64_t v___x_357_; uint64_t v___x_358_; uint64_t v___x_359_; uint64_t v_fold_360_; uint64_t v___x_361_; uint64_t v___x_362_; uint64_t v___x_363_; size_t v___x_364_; size_t v___x_365_; size_t v___x_366_; size_t v___x_367_; size_t v___x_368_; lean_object* v_bkt_369_; uint8_t v___x_370_; 
v___x_356_ = lean_array_get_size(v_buckets_352_);
v___x_357_ = l_Lean_Level_hash(v_a_349_);
v___x_358_ = 32ULL;
v___x_359_ = lean_uint64_shift_right(v___x_357_, v___x_358_);
v_fold_360_ = lean_uint64_xor(v___x_357_, v___x_359_);
v___x_361_ = 16ULL;
v___x_362_ = lean_uint64_shift_right(v_fold_360_, v___x_361_);
v___x_363_ = lean_uint64_xor(v_fold_360_, v___x_362_);
v___x_364_ = lean_uint64_to_usize(v___x_363_);
v___x_365_ = lean_usize_of_nat(v___x_356_);
v___x_366_ = ((size_t)1ULL);
v___x_367_ = lean_usize_sub(v___x_365_, v___x_366_);
v___x_368_ = lean_usize_land(v___x_364_, v___x_367_);
v_bkt_369_ = lean_array_uget_borrowed(v_buckets_352_, v___x_368_);
v___x_370_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_349_, v_bkt_369_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; lean_object* v_size_x27_372_; lean_object* v___x_373_; lean_object* v_buckets_x27_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v___x_371_ = lean_unsigned_to_nat(1u);
v_size_x27_372_ = lean_nat_add(v_size_351_, v___x_371_);
lean_dec(v_size_351_);
lean_inc(v_bkt_369_);
v___x_373_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_373_, 0, v_a_349_);
lean_ctor_set(v___x_373_, 1, v_b_350_);
lean_ctor_set(v___x_373_, 2, v_bkt_369_);
v_buckets_x27_374_ = lean_array_uset(v_buckets_352_, v___x_368_, v___x_373_);
v___x_375_ = lean_unsigned_to_nat(4u);
v___x_376_ = lean_nat_mul(v_size_x27_372_, v___x_375_);
v___x_377_ = lean_unsigned_to_nat(3u);
v___x_378_ = lean_nat_div(v___x_376_, v___x_377_);
lean_dec(v___x_376_);
v___x_379_ = lean_array_get_size(v_buckets_x27_374_);
v___x_380_ = lean_nat_dec_le(v___x_378_, v___x_379_);
lean_dec(v___x_378_);
if (v___x_380_ == 0)
{
lean_object* v_val_381_; lean_object* v___x_383_; 
v_val_381_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_buckets_x27_374_);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v_val_381_);
lean_ctor_set(v___x_354_, 0, v_size_x27_372_);
v___x_383_ = v___x_354_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v_size_x27_372_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_val_381_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
else
{
lean_object* v___x_386_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v_buckets_x27_374_);
lean_ctor_set(v___x_354_, 0, v_size_x27_372_);
v___x_386_ = v___x_354_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_size_x27_372_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_buckets_x27_374_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
return v___x_386_;
}
}
}
else
{
lean_object* v___x_388_; lean_object* v_buckets_x27_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_393_; 
lean_inc(v_bkt_369_);
v___x_388_ = lean_box(0);
v_buckets_x27_389_ = lean_array_uset(v_buckets_352_, v___x_368_, v___x_388_);
v___x_390_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_349_, v_b_350_, v_bkt_369_);
v___x_391_ = lean_array_uset(v_buckets_x27_389_, v___x_368_, v___x_390_);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v___x_391_);
v___x_393_ = v___x_354_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v_size_351_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v___x_391_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
}
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_396_ = lean_box(0);
v___x_397_ = lean_unsigned_to_nat(524288u);
v___x_398_ = lean_mk_array(v___x_397_, v___x_396_);
return v___x_398_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_399_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__0, &l_LeanExport_M_run___redArg___closed__0_once, _init_l_LeanExport_M_run___redArg___closed__0);
v___x_400_ = lean_unsigned_to_nat(0u);
v___x_401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
lean_ctor_set(v___x_401_, 1, v___x_399_);
return v___x_401_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_box(0);
v___x_404_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__1, &l_LeanExport_M_run___redArg___closed__1_once, _init_l_LeanExport_M_run___redArg___closed__1);
v___x_405_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v___x_404_, v___x_403_, v___x_402_);
return v___x_405_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_406_ = lean_box(0);
v___x_407_ = lean_unsigned_to_nat(2048u);
v___x_408_ = lean_mk_array(v___x_407_, v___x_406_);
return v___x_408_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__4(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_409_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__3, &l_LeanExport_M_run___redArg___closed__3_once, _init_l_LeanExport_M_run___redArg___closed__3);
v___x_410_ = lean_unsigned_to_nat(0u);
v___x_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_411_, 0, v___x_410_);
lean_ctor_set(v___x_411_, 1, v___x_409_);
return v___x_411_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__5(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_412_ = lean_unsigned_to_nat(0u);
v___x_413_ = lean_box(0);
v___x_414_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__4, &l_LeanExport_M_run___redArg___closed__4_once, _init_l_LeanExport_M_run___redArg___closed__4);
v___x_415_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v___x_414_, v___x_413_, v___x_412_);
return v___x_415_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__6(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_416_ = lean_box(0);
v___x_417_ = lean_unsigned_to_nat(16777216u);
v___x_418_ = lean_mk_array(v___x_417_, v___x_416_);
return v___x_418_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__7(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_419_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__6, &l_LeanExport_M_run___redArg___closed__6_once, _init_l_LeanExport_M_run___redArg___closed__6);
v___x_420_ = lean_unsigned_to_nat(0u);
v___x_421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
lean_ctor_set(v___x_421_, 1, v___x_419_);
return v___x_421_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__8(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_422_ = lean_box(0);
v___x_423_ = lean_unsigned_to_nat(16u);
v___x_424_ = lean_mk_array(v___x_423_, v___x_422_);
return v___x_424_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__9(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_425_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__8, &l_LeanExport_M_run___redArg___closed__8_once, _init_l_LeanExport_M_run___redArg___closed__8);
v___x_426_ = lean_unsigned_to_nat(0u);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v___x_425_);
return v___x_427_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__10(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_box(0);
v___x_429_ = lean_unsigned_to_nat(262144u);
v___x_430_ = lean_mk_array(v___x_429_, v___x_428_);
return v___x_430_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__11(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__10, &l_LeanExport_M_run___redArg___closed__10_once, _init_l_LeanExport_M_run___redArg___closed__10);
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
lean_ctor_set(v___x_433_, 1, v___x_431_);
return v___x_433_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__12(void){
_start:
{
lean_object* v___x_434_; uint8_t v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_434_ = lean_box(1);
v___x_435_ = 0;
v___x_436_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__11, &l_LeanExport_M_run___redArg___closed__11_once, _init_l_LeanExport_M_run___redArg___closed__11);
v___x_437_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__9, &l_LeanExport_M_run___redArg___closed__9_once, _init_l_LeanExport_M_run___redArg___closed__9);
v___x_438_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__7, &l_LeanExport_M_run___redArg___closed__7_once, _init_l_LeanExport_M_run___redArg___closed__7);
v___x_439_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__5, &l_LeanExport_M_run___redArg___closed__5_once, _init_l_LeanExport_M_run___redArg___closed__5);
v___x_440_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__2, &l_LeanExport_M_run___redArg___closed__2_once, _init_l_LeanExport_M_run___redArg___closed__2);
v___x_441_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v___x_439_);
lean_ctor_set(v___x_441_, 2, v___x_438_);
lean_ctor_set(v___x_441_, 3, v___x_437_);
lean_ctor_set(v___x_441_, 4, v___x_436_);
lean_ctor_set(v___x_441_, 5, v___x_434_);
lean_ctor_set_uint8(v___x_441_, sizeof(void*)*6, v___x_435_);
lean_ctor_set_uint8(v___x_441_, sizeof(void*)*6 + 1, v___x_435_);
lean_ctor_set_uint8(v___x_441_, sizeof(void*)*6 + 2, v___x_435_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg(lean_object* v_env_442_, lean_object* v_act_443_){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_445_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0, &l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0_once, _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0);
v___x_446_ = lean_st_mk_ref(v___x_445_);
lean_inc(v___x_446_);
v___x_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_447_, 0, v_env_442_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
v___x_448_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__12, &l_LeanExport_M_run___redArg___closed__12_once, _init_l_LeanExport_M_run___redArg___closed__12);
v___x_449_ = lean_apply_3(v_act_443_, v___x_447_, v___x_448_, lean_box(0));
if (lean_obj_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; lean_object* v_fst_451_; lean_object* v___x_452_; 
v_a_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_449_, 1);
v_fst_451_ = lean_ctor_get(v_a_450_, 0);
lean_inc(v_fst_451_);
lean_dec(v_a_450_);
v___x_452_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v___x_446_);
lean_dec(v___x_446_);
if (lean_obj_tag(v___x_452_) == 0)
{
lean_object* v___x_453_; lean_object* v_flush_454_; lean_object* v___x_455_; 
lean_dec_ref_known(v___x_452_, 1);
v___x_453_ = lean_get_stdout();
v_flush_454_ = lean_ctor_get(v___x_453_, 0);
lean_inc_ref(v_flush_454_);
lean_dec_ref(v___x_453_);
v___x_455_ = lean_apply_1(v_flush_454_, lean_box(0));
if (lean_obj_tag(v___x_455_) == 0)
{
lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_462_; 
v_isSharedCheck_462_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_462_ == 0)
{
lean_object* v_unused_463_; 
v_unused_463_ = lean_ctor_get(v___x_455_, 0);
lean_dec(v_unused_463_);
v___x_457_ = v___x_455_;
v_isShared_458_ = v_isSharedCheck_462_;
goto v_resetjp_456_;
}
else
{
lean_dec(v___x_455_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_462_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_460_; 
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 0, v_fst_451_);
v___x_460_ = v___x_457_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_fst_451_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
}
else
{
lean_object* v_a_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_471_; 
lean_dec(v_fst_451_);
v_a_464_ = lean_ctor_get(v___x_455_, 0);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_471_ == 0)
{
v___x_466_ = v___x_455_;
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_a_464_);
lean_dec(v___x_455_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_a_464_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
else
{
lean_object* v_a_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_479_; 
lean_dec(v_fst_451_);
v_a_472_ = lean_ctor_get(v___x_452_, 0);
v_isSharedCheck_479_ = !lean_is_exclusive(v___x_452_);
if (v_isSharedCheck_479_ == 0)
{
v___x_474_ = v___x_452_;
v_isShared_475_ = v_isSharedCheck_479_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_a_472_);
lean_dec(v___x_452_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_479_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___x_477_; 
if (v_isShared_475_ == 0)
{
v___x_477_ = v___x_474_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_a_472_);
v___x_477_ = v_reuseFailAlloc_478_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
return v___x_477_;
}
}
}
}
else
{
lean_object* v_a_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_487_; 
lean_dec(v___x_446_);
v_a_480_ = lean_ctor_get(v___x_449_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_487_ == 0)
{
v___x_482_ = v___x_449_;
v_isShared_483_ = v_isSharedCheck_487_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_a_480_);
lean_dec(v___x_449_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_487_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_485_; 
if (v_isShared_483_ == 0)
{
v___x_485_ = v___x_482_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v_a_480_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg___boxed(lean_object* v_env_488_, lean_object* v_act_489_, lean_object* v_a_490_){
_start:
{
lean_object* v_res_491_; 
v_res_491_ = l_LeanExport_M_run___redArg(v_env_488_, v_act_489_);
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run(lean_object* v_00_u03b1_492_, lean_object* v_env_493_, lean_object* v_act_494_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l_LeanExport_M_run___redArg(v_env_493_, v_act_494_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___boxed(lean_object* v_00_u03b1_497_, lean_object* v_env_498_, lean_object* v_act_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_LeanExport_M_run(v_00_u03b1_497_, v_env_498_, v_act_499_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0(lean_object* v_00_u03b2_502_, lean_object* v_m_503_, lean_object* v_a_504_, lean_object* v_b_505_){
_start:
{
lean_object* v___x_506_; 
v___x_506_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_m_503_, v_a_504_, v_b_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1(lean_object* v_00_u03b2_507_, lean_object* v_m_508_, lean_object* v_a_509_, lean_object* v_b_510_){
_start:
{
lean_object* v___x_511_; 
v___x_511_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_m_508_, v_a_509_, v_b_510_);
return v___x_511_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(lean_object* v_00_u03b2_512_, lean_object* v_a_513_, lean_object* v_x_514_){
_start:
{
uint8_t v___x_515_; 
v___x_515_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_513_, v_x_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___boxed(lean_object* v_00_u03b2_516_, lean_object* v_a_517_, lean_object* v_x_518_){
_start:
{
uint8_t v_res_519_; lean_object* v_r_520_; 
v_res_519_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(v_00_u03b2_516_, v_a_517_, v_x_518_);
lean_dec(v_x_518_);
lean_dec(v_a_517_);
v_r_520_ = lean_box(v_res_519_);
return v_r_520_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1(lean_object* v_00_u03b2_521_, lean_object* v_data_522_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_data_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2(lean_object* v_00_u03b2_524_, lean_object* v_a_525_, lean_object* v_b_526_, lean_object* v_x_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_525_, v_b_526_, v_x_527_);
return v___x_528_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(lean_object* v_00_u03b2_529_, lean_object* v_a_530_, lean_object* v_x_531_){
_start:
{
uint8_t v___x_532_; 
v___x_532_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_530_, v_x_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___boxed(lean_object* v_00_u03b2_533_, lean_object* v_a_534_, lean_object* v_x_535_){
_start:
{
uint8_t v_res_536_; lean_object* v_r_537_; 
v_res_536_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(v_00_u03b2_533_, v_a_534_, v_x_535_);
lean_dec(v_x_535_);
lean_dec(v_a_534_);
v_r_537_ = lean_box(v_res_536_);
return v_r_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5(lean_object* v_00_u03b2_538_, lean_object* v_data_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_data_539_);
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6(lean_object* v_00_u03b2_541_, lean_object* v_a_542_, lean_object* v_b_543_, lean_object* v_x_544_){
_start:
{
lean_object* v___x_545_; 
v___x_545_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_542_, v_b_543_, v_x_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_546_, lean_object* v_i_547_, lean_object* v_source_548_, lean_object* v_target_549_){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v_i_547_, v_source_548_, v_target_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7(lean_object* v_00_u03b2_551_, lean_object* v_i_552_, lean_object* v_source_553_, lean_object* v_target_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v_i_552_, v_source_553_, v_target_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_556_, lean_object* v_x_557_, lean_object* v_x_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_x_557_, v_x_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_560_, lean_object* v_x_561_, lean_object* v_x_562_){
_start:
{
lean_object* v___x_563_; 
v___x_563_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_x_561_, v_x_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(lean_object* v_val_564_, lean_object* v_x_565_){
_start:
{
if (lean_obj_tag(v_x_565_) == 0)
{
lean_object* v_toConstantVal_566_; lean_object* v_name_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v_toConstantVal_566_ = lean_ctor_get(v_val_564_, 0);
lean_inc_ref(v_toConstantVal_566_);
lean_dec_ref(v_val_564_);
v_name_567_ = lean_ctor_get(v_toConstantVal_566_, 0);
lean_inc(v_name_567_);
lean_dec_ref(v_toConstantVal_566_);
v___x_568_ = l_Lean_NameSet_empty;
v___x_569_ = l_Lean_NameSet_insert(v___x_568_, v_name_567_);
v___x_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
return v___x_570_;
}
else
{
lean_object* v_toConstantVal_571_; lean_object* v_val_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_581_; 
v_toConstantVal_571_ = lean_ctor_get(v_val_564_, 0);
lean_inc_ref(v_toConstantVal_571_);
lean_dec_ref(v_val_564_);
v_val_572_ = lean_ctor_get(v_x_565_, 0);
v_isSharedCheck_581_ = !lean_is_exclusive(v_x_565_);
if (v_isSharedCheck_581_ == 0)
{
v___x_574_ = v_x_565_;
v_isShared_575_ = v_isSharedCheck_581_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_val_572_);
lean_dec(v_x_565_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_581_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v_name_576_; lean_object* v___x_577_; lean_object* v___x_579_; 
v_name_576_ = lean_ctor_get(v_toConstantVal_571_, 0);
lean_inc(v_name_576_);
lean_dec_ref(v_toConstantVal_571_);
v___x_577_ = l_Lean_NameSet_insert(v_val_572_, v_name_576_);
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 0, v___x_577_);
v___x_579_ = v___x_574_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v___x_577_);
v___x_579_ = v_reuseFailAlloc_580_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
return v___x_579_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(lean_object* v_val_582_, lean_object* v_k_583_, lean_object* v_t_584_){
_start:
{
if (lean_obj_tag(v_t_584_) == 0)
{
lean_object* v_size_585_; lean_object* v_k_586_; lean_object* v_v_587_; lean_object* v_l_588_; lean_object* v_r_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_604_; 
v_size_585_ = lean_ctor_get(v_t_584_, 0);
v_k_586_ = lean_ctor_get(v_t_584_, 1);
v_v_587_ = lean_ctor_get(v_t_584_, 2);
v_l_588_ = lean_ctor_get(v_t_584_, 3);
v_r_589_ = lean_ctor_get(v_t_584_, 4);
v_isSharedCheck_604_ = !lean_is_exclusive(v_t_584_);
if (v_isSharedCheck_604_ == 0)
{
v___x_591_ = v_t_584_;
v_isShared_592_ = v_isSharedCheck_604_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_r_589_);
lean_inc(v_l_588_);
lean_inc(v_v_587_);
lean_inc(v_k_586_);
lean_inc(v_size_585_);
lean_dec(v_t_584_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_604_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
uint8_t v___x_593_; 
v___x_593_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_583_, v_k_586_);
switch(v___x_593_)
{
case 0:
{
lean_object* v_impl_594_; lean_object* v___x_595_; 
lean_del_object(v___x_591_);
lean_dec(v_size_585_);
v_impl_594_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_582_, v_k_583_, v_l_588_);
v___x_595_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_586_, v_v_587_, v_impl_594_, v_r_589_);
return v___x_595_;
}
case 1:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v_val_598_; lean_object* v___x_600_; 
lean_dec(v_k_586_);
v___x_596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_596_, 0, v_v_587_);
v___x_597_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_582_, v___x_596_);
v_val_598_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_val_598_);
lean_dec(v___x_597_);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 2, v_val_598_);
lean_ctor_set(v___x_591_, 1, v_k_583_);
v___x_600_ = v___x_591_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_size_585_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v_k_583_);
lean_ctor_set(v_reuseFailAlloc_601_, 2, v_val_598_);
lean_ctor_set(v_reuseFailAlloc_601_, 3, v_l_588_);
lean_ctor_set(v_reuseFailAlloc_601_, 4, v_r_589_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
default: 
{
lean_object* v_impl_602_; lean_object* v___x_603_; 
lean_del_object(v___x_591_);
lean_dec(v_size_585_);
v_impl_602_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_582_, v_k_583_, v_r_589_);
v___x_603_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_586_, v_v_587_, v_l_588_, v_impl_602_);
return v___x_603_;
}
}
}
}
else
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v_val_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_605_ = lean_box(0);
v___x_606_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_582_, v___x_605_);
v_val_607_ = lean_ctor_get(v___x_606_, 0);
lean_inc(v_val_607_);
lean_dec(v___x_606_);
v___x_608_ = lean_unsigned_to_nat(1u);
v___x_609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
lean_ctor_set(v___x_609_, 1, v_k_583_);
lean_ctor_set(v___x_609_, 2, v_val_607_);
lean_ctor_set(v___x_609_, 3, v_t_584_);
lean_ctor_set(v___x_609_, 4, v_t_584_);
return v___x_609_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(lean_object* v_val_610_, lean_object* v_as_x27_611_, lean_object* v_b_612_, lean_object* v___y_613_){
_start:
{
if (lean_obj_tag(v_as_x27_611_) == 0)
{
lean_object* v___x_615_; lean_object* v___x_616_; 
lean_dec_ref(v_val_610_);
v___x_615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_615_, 0, v_b_612_);
lean_ctor_set(v___x_615_, 1, v___y_613_);
v___x_616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_616_, 0, v___x_615_);
return v___x_616_;
}
else
{
lean_object* v_head_617_; lean_object* v_tail_618_; lean_object* v___x_619_; 
v_head_617_ = lean_ctor_get(v_as_x27_611_, 0);
v_tail_618_ = lean_ctor_get(v_as_x27_611_, 1);
lean_inc(v_head_617_);
lean_inc_ref(v_val_610_);
v___x_619_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_610_, v_head_617_, v_b_612_);
v_as_x27_611_ = v_tail_618_;
v_b_612_ = v___x_619_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg___boxed(lean_object* v_val_621_, lean_object* v_as_x27_622_, lean_object* v_b_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_621_, v_as_x27_622_, v_b_623_, v___y_624_);
lean_dec(v_as_x27_622_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0(lean_object* v_n_627_, lean_object* v_v_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v_a_634_; lean_object* v_snd_635_; 
if (lean_obj_tag(v_v_628_) == 7)
{
lean_object* v_val_641_; lean_object* v_all_642_; lean_object* v___x_643_; lean_object* v_a_644_; lean_object* v_fst_645_; lean_object* v_snd_646_; 
v_val_641_ = lean_ctor_get(v_v_628_, 0);
lean_inc_ref(v_val_641_);
lean_dec_ref_known(v_v_628_, 1);
v_all_642_ = lean_ctor_get(v_val_641_, 1);
lean_inc(v_all_642_);
v___x_643_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_641_, v_all_642_, v___y_629_, v___y_631_);
lean_dec(v_all_642_);
v_a_644_ = lean_ctor_get(v___x_643_, 0);
lean_inc(v_a_644_);
lean_dec_ref(v___x_643_);
v_fst_645_ = lean_ctor_get(v_a_644_, 0);
lean_inc(v_fst_645_);
v_snd_646_ = lean_ctor_get(v_a_644_, 1);
lean_inc(v_snd_646_);
lean_dec(v_a_644_);
v_a_634_ = v_fst_645_;
v_snd_635_ = v_snd_646_;
goto v___jp_633_;
}
else
{
lean_dec_ref(v_v_628_);
v_a_634_ = v___y_629_;
v_snd_635_ = v___y_631_;
goto v___jp_633_;
}
v___jp_633_:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_636_ = lean_box(0);
v___x_637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_637_, 0, v___x_636_);
lean_ctor_set(v___x_637_, 1, v_a_634_);
v___x_638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_638_, 0, v___x_637_);
v___x_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_639_, 0, v___x_638_);
lean_ctor_set(v___x_639_, 1, v_snd_635_);
v___x_640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
return v___x_640_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0___boxed(lean_object* v_n_647_, lean_object* v_v_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_LeanExport_initState___lam__0(v_n_647_, v_v_648_, v___y_649_, v___y_650_, v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v_n_647_);
return v_res_653_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__2(lean_object* v_x_655_){
_start:
{
if (lean_obj_tag(v_x_655_) == 0)
{
uint8_t v___x_656_; 
v___x_656_ = 0;
return v___x_656_;
}
else
{
lean_object* v_head_657_; lean_object* v_tail_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
v_head_657_ = lean_ctor_get(v_x_655_, 0);
v_tail_658_ = lean_ctor_get(v_x_655_, 1);
v___x_659_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__2___closed__0));
v___x_660_ = lean_string_dec_eq(v_head_657_, v___x_659_);
if (v___x_660_ == 0)
{
v_x_655_ = v_tail_658_;
goto _start;
}
else
{
return v___x_660_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__2___boxed(lean_object* v_x_662_){
_start:
{
uint8_t v_res_663_; lean_object* v_r_664_; 
v_res_663_ = l_List_any___at___00LeanExport_initState_spec__2(v_x_662_);
lean_dec(v_x_662_);
v_r_664_ = lean_box(v_res_663_);
return v_r_664_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__0(lean_object* v_x_666_){
_start:
{
if (lean_obj_tag(v_x_666_) == 0)
{
uint8_t v___x_667_; 
v___x_667_ = 0;
return v___x_667_;
}
else
{
lean_object* v_head_668_; lean_object* v_tail_669_; lean_object* v___x_670_; uint8_t v___x_671_; 
v_head_668_ = lean_ctor_get(v_x_666_, 0);
v_tail_669_ = lean_ctor_get(v_x_666_, 1);
v___x_670_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__0___closed__0));
v___x_671_ = lean_string_dec_eq(v_head_668_, v___x_670_);
if (v___x_671_ == 0)
{
v_x_666_ = v_tail_669_;
goto _start;
}
else
{
return v___x_671_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__0___boxed(lean_object* v_x_673_){
_start:
{
uint8_t v_res_674_; lean_object* v_r_675_; 
v_res_674_ = l_List_any___at___00LeanExport_initState_spec__0(v_x_673_);
lean_dec(v_x_673_);
v_r_675_ = lean_box(v_res_674_);
return v_r_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(lean_object* v_t_676_, lean_object* v_f_677_, lean_object* v_init_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
switch(lean_obj_tag(v_t_676_))
{
case 0:
{
lean_object* v_key_683_; lean_object* v_val_684_; lean_object* v___x_685_; 
v_key_683_ = lean_ctor_get(v_t_676_, 0);
lean_inc(v_key_683_);
v_val_684_ = lean_ctor_get(v_t_676_, 1);
lean_inc(v_val_684_);
lean_dec_ref_known(v_t_676_, 2);
lean_inc_ref(v___y_680_);
v___x_685_ = lean_apply_7(v_f_677_, v_init_678_, v_key_683_, v_val_684_, v___y_679_, v___y_680_, v___y_681_, lean_box(0));
return v___x_685_;
}
case 1:
{
lean_object* v_children_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_702_; 
v_children_686_ = lean_ctor_get(v_t_676_, 1);
v_isSharedCheck_702_ = !lean_is_exclusive(v_t_676_);
if (v_isSharedCheck_702_ == 0)
{
lean_object* v_unused_703_; 
v_unused_703_ = lean_ctor_get(v_t_676_, 0);
lean_dec(v_unused_703_);
v___x_688_ = v_t_676_;
v_isShared_689_ = v_isSharedCheck_702_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_children_686_);
lean_dec(v_t_676_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_702_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_690_ = lean_unsigned_to_nat(0u);
v___x_691_ = lean_array_get_size(v_children_686_);
v___x_692_ = lean_nat_dec_lt(v___x_690_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_694_; 
lean_dec_ref(v_children_686_);
lean_dec_ref(v_f_677_);
if (v_isShared_689_ == 0)
{
lean_ctor_set_tag(v___x_688_, 0);
lean_ctor_set(v___x_688_, 1, v___y_679_);
lean_ctor_set(v___x_688_, 0, v_init_678_);
v___x_694_ = v___x_688_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_init_678_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v___y_679_);
v___x_694_ = v_reuseFailAlloc_698_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_695_, 0, v___x_694_);
v___x_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v___y_681_);
v___x_697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
return v___x_697_;
}
}
else
{
size_t v___x_699_; size_t v___x_700_; lean_object* v___x_701_; 
lean_del_object(v___x_688_);
v___x_699_ = ((size_t)0ULL);
v___x_700_ = lean_usize_of_nat(v___x_691_);
v___x_701_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_677_, v_children_686_, v___x_699_, v___x_700_, v_init_678_, v___y_679_, v___y_680_, v___y_681_);
lean_dec_ref(v_children_686_);
return v___x_701_;
}
}
}
default: 
{
lean_object* v_key_704_; lean_object* v_val_705_; lean_object* v_children_706_; lean_object* v___x_707_; 
v_key_704_ = lean_ctor_get(v_t_676_, 0);
lean_inc(v_key_704_);
v_val_705_ = lean_ctor_get(v_t_676_, 1);
lean_inc(v_val_705_);
v_children_706_ = lean_ctor_get(v_t_676_, 2);
lean_inc_ref(v_children_706_);
lean_dec_ref_known(v_t_676_, 3);
lean_inc_ref(v_f_677_);
lean_inc_ref(v___y_680_);
v___x_707_ = lean_apply_7(v_f_677_, v_init_678_, v_key_704_, v_val_705_, v___y_679_, v___y_680_, v___y_681_, lean_box(0));
if (lean_obj_tag(v___x_707_) == 0)
{
lean_object* v_a_708_; lean_object* v_fst_709_; 
v_a_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_a_708_);
v_fst_709_ = lean_ctor_get(v_a_708_, 0);
if (lean_obj_tag(v_fst_709_) == 0)
{
lean_dec(v_a_708_);
lean_dec_ref(v_children_706_);
lean_dec_ref(v_f_677_);
return v___x_707_;
}
else
{
lean_object* v_a_710_; lean_object* v_snd_711_; lean_object* v_fst_712_; lean_object* v_snd_713_; lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v___x_716_; 
v_a_710_ = lean_ctor_get(v_fst_709_, 0);
lean_inc(v_a_710_);
v_snd_711_ = lean_ctor_get(v_a_708_, 1);
lean_inc(v_snd_711_);
lean_dec(v_a_708_);
v_fst_712_ = lean_ctor_get(v_a_710_, 0);
lean_inc(v_fst_712_);
v_snd_713_ = lean_ctor_get(v_a_710_, 1);
lean_inc(v_snd_713_);
lean_dec(v_a_710_);
v___x_714_ = lean_unsigned_to_nat(0u);
v___x_715_ = lean_array_get_size(v_children_706_);
v___x_716_ = lean_nat_dec_lt(v___x_714_, v___x_715_);
if (v___x_716_ == 0)
{
lean_dec(v_snd_713_);
lean_dec(v_fst_712_);
lean_dec(v_snd_711_);
lean_dec_ref(v_children_706_);
lean_dec_ref(v_f_677_);
return v___x_707_;
}
else
{
size_t v___x_717_; size_t v___x_718_; lean_object* v___x_719_; 
lean_dec_ref_known(v___x_707_, 1);
v___x_717_ = ((size_t)0ULL);
v___x_718_ = lean_usize_of_nat(v___x_715_);
v___x_719_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_677_, v_children_706_, v___x_717_, v___x_718_, v_fst_712_, v_snd_713_, v___y_680_, v_snd_711_);
lean_dec_ref(v_children_706_);
return v___x_719_;
}
}
}
else
{
lean_dec_ref(v_children_706_);
lean_dec_ref(v_f_677_);
return v___x_707_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(lean_object* v_f_720_, lean_object* v_as_721_, size_t v_i_722_, size_t v_stop_723_, lean_object* v_b_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
uint8_t v___x_729_; 
v___x_729_ = lean_usize_dec_eq(v_i_722_, v_stop_723_);
if (v___x_729_ == 0)
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = lean_array_uget_borrowed(v_as_721_, v_i_722_);
lean_inc_ref(v_f_720_);
lean_inc(v___x_730_);
v___x_731_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v___x_730_, v_f_720_, v_b_724_, v___y_725_, v___y_726_, v___y_727_);
if (lean_obj_tag(v___x_731_) == 0)
{
lean_object* v_a_732_; lean_object* v_fst_733_; 
v_a_732_ = lean_ctor_get(v___x_731_, 0);
v_fst_733_ = lean_ctor_get(v_a_732_, 0);
if (lean_obj_tag(v_fst_733_) == 0)
{
lean_dec_ref(v_f_720_);
return v___x_731_;
}
else
{
lean_object* v_a_734_; lean_object* v_snd_735_; lean_object* v_fst_736_; lean_object* v_snd_737_; size_t v___x_738_; size_t v___x_739_; 
lean_inc(v_a_732_);
lean_dec_ref_known(v___x_731_, 1);
v_a_734_ = lean_ctor_get(v_fst_733_, 0);
lean_inc(v_a_734_);
v_snd_735_ = lean_ctor_get(v_a_732_, 1);
lean_inc(v_snd_735_);
lean_dec(v_a_732_);
v_fst_736_ = lean_ctor_get(v_a_734_, 0);
lean_inc(v_fst_736_);
v_snd_737_ = lean_ctor_get(v_a_734_, 1);
lean_inc(v_snd_737_);
lean_dec(v_a_734_);
v___x_738_ = ((size_t)1ULL);
v___x_739_ = lean_usize_add(v_i_722_, v___x_738_);
v_i_722_ = v___x_739_;
v_b_724_ = v_fst_736_;
v___y_725_ = v_snd_737_;
v___y_727_ = v_snd_735_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_720_);
return v___x_731_;
}
}
else
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
lean_dec_ref(v_f_720_);
v___x_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_741_, 0, v_b_724_);
lean_ctor_set(v___x_741_, 1, v___y_725_);
v___x_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
lean_ctor_set(v___x_743_, 1, v___y_727_);
v___x_744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
return v___x_744_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_f_745_, lean_object* v_as_746_, lean_object* v_i_747_, lean_object* v_stop_748_, lean_object* v_b_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_){
_start:
{
size_t v_i_boxed_754_; size_t v_stop_boxed_755_; lean_object* v_res_756_; 
v_i_boxed_754_ = lean_unbox_usize(v_i_747_);
lean_dec(v_i_747_);
v_stop_boxed_755_ = lean_unbox_usize(v_stop_748_);
lean_dec(v_stop_748_);
v_res_756_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_745_, v_as_746_, v_i_boxed_754_, v_stop_boxed_755_, v_b_749_, v___y_750_, v___y_751_, v___y_752_);
lean_dec_ref(v___y_751_);
lean_dec_ref(v_as_746_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg___boxed(lean_object* v_t_757_, lean_object* v_f_758_, lean_object* v_init_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v_res_764_; 
v_res_764_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_757_, v_f_758_, v_init_759_, v___y_760_, v___y_761_, v___y_762_);
lean_dec_ref(v___y_761_);
return v_res_764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(lean_object* v_t_765_, lean_object* v_f_766_, lean_object* v_init_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
switch(lean_obj_tag(v_t_765_))
{
case 0:
{
lean_object* v_tree_772_; lean_object* v___x_773_; 
v_tree_772_ = lean_ctor_get(v_t_765_, 1);
lean_inc_ref(v_tree_772_);
lean_dec_ref_known(v_t_765_, 2);
v___x_773_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_tree_772_, v_f_766_, v_init_767_, v___y_768_, v___y_769_, v___y_770_);
return v___x_773_;
}
case 1:
{
lean_object* v_key_774_; lean_object* v_entry_x3f_775_; lean_object* v_children_776_; lean_object* v_s_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v___y_781_; 
v_key_774_ = lean_ctor_get(v_t_765_, 0);
lean_inc(v_key_774_);
v_entry_x3f_775_ = lean_ctor_get(v_t_765_, 1);
lean_inc(v_entry_x3f_775_);
v_children_776_ = lean_ctor_get(v_t_765_, 2);
lean_inc_ref(v_children_776_);
lean_dec_ref_known(v_t_765_, 3);
if (lean_obj_tag(v_entry_x3f_775_) == 1)
{
lean_object* v_val_792_; lean_object* v_fst_793_; lean_object* v___x_794_; 
v_val_792_ = lean_ctor_get(v_entry_x3f_775_, 0);
lean_inc(v_val_792_);
lean_dec_ref_known(v_entry_x3f_775_, 1);
v_fst_793_ = lean_ctor_get(v_val_792_, 0);
lean_inc(v_fst_793_);
lean_dec(v_val_792_);
lean_inc_ref(v_f_766_);
lean_inc_ref(v___y_769_);
v___x_794_ = lean_apply_7(v_f_766_, v_init_767_, v_key_774_, v_fst_793_, v___y_768_, v___y_769_, v___y_770_, lean_box(0));
if (lean_obj_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v_fst_796_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_a_795_);
v_fst_796_ = lean_ctor_get(v_a_795_, 0);
if (lean_obj_tag(v_fst_796_) == 0)
{
lean_dec(v_a_795_);
lean_dec_ref(v_children_776_);
lean_dec_ref(v_f_766_);
return v___x_794_;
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
v_s_778_ = v_fst_799_;
v___y_779_ = v_snd_800_;
v___y_780_ = v___y_769_;
v___y_781_ = v_snd_798_;
goto v___jp_777_;
}
}
else
{
lean_dec_ref(v_children_776_);
lean_dec_ref(v_f_766_);
return v___x_794_;
}
}
else
{
lean_dec(v_entry_x3f_775_);
lean_dec(v_key_774_);
v_s_778_ = v_init_767_;
v___y_779_ = v___y_768_;
v___y_780_ = v___y_769_;
v___y_781_ = v___y_770_;
goto v___jp_777_;
}
v___jp_777_:
{
lean_object* v___x_782_; lean_object* v___x_783_; uint8_t v___x_784_; 
v___x_782_ = lean_unsigned_to_nat(0u);
v___x_783_ = lean_array_get_size(v_children_776_);
v___x_784_ = lean_nat_dec_lt(v___x_782_, v___x_783_);
if (v___x_784_ == 0)
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
lean_dec_ref(v_children_776_);
lean_dec_ref(v_f_766_);
v___x_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_785_, 0, v_s_778_);
lean_ctor_set(v___x_785_, 1, v___y_779_);
v___x_786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_786_, 0, v___x_785_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_786_);
lean_ctor_set(v___x_787_, 1, v___y_781_);
v___x_788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
return v___x_788_;
}
else
{
size_t v___x_789_; size_t v___x_790_; lean_object* v___x_791_; 
v___x_789_ = ((size_t)0ULL);
v___x_790_ = lean_usize_of_nat(v___x_783_);
v___x_791_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_766_, v_children_776_, v___x_789_, v___x_790_, v_s_778_, v___y_779_, v___y_780_, v___y_781_);
lean_dec_ref(v_children_776_);
return v___x_791_;
}
}
}
default: 
{
lean_object* v_key_801_; lean_object* v_entry_x3f_802_; lean_object* v_children_803_; lean_object* v_s_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; 
v_key_801_ = lean_ctor_get(v_t_765_, 0);
lean_inc(v_key_801_);
v_entry_x3f_802_ = lean_ctor_get(v_t_765_, 1);
lean_inc(v_entry_x3f_802_);
v_children_803_ = lean_ctor_get(v_t_765_, 2);
lean_inc_ref(v_children_803_);
lean_dec_ref_known(v_t_765_, 3);
if (lean_obj_tag(v_entry_x3f_802_) == 1)
{
lean_object* v_val_820_; lean_object* v_fst_821_; lean_object* v___x_822_; 
v_val_820_ = lean_ctor_get(v_entry_x3f_802_, 0);
lean_inc(v_val_820_);
lean_dec_ref_known(v_entry_x3f_802_, 1);
v_fst_821_ = lean_ctor_get(v_val_820_, 0);
lean_inc(v_fst_821_);
lean_dec(v_val_820_);
lean_inc_ref(v_f_766_);
lean_inc_ref(v___y_769_);
v___x_822_ = lean_apply_7(v_f_766_, v_init_767_, v_key_801_, v_fst_821_, v___y_768_, v___y_769_, v___y_770_, lean_box(0));
if (lean_obj_tag(v___x_822_) == 0)
{
lean_object* v_a_823_; lean_object* v_fst_824_; 
v_a_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_a_823_);
v_fst_824_ = lean_ctor_get(v_a_823_, 0);
if (lean_obj_tag(v_fst_824_) == 0)
{
lean_dec(v_a_823_);
lean_dec_ref(v_children_803_);
lean_dec_ref(v_f_766_);
return v___x_822_;
}
else
{
lean_object* v_a_825_; lean_object* v_snd_826_; lean_object* v_fst_827_; lean_object* v_snd_828_; 
lean_dec_ref_known(v___x_822_, 1);
v_a_825_ = lean_ctor_get(v_fst_824_, 0);
lean_inc(v_a_825_);
v_snd_826_ = lean_ctor_get(v_a_823_, 1);
lean_inc(v_snd_826_);
lean_dec(v_a_823_);
v_fst_827_ = lean_ctor_get(v_a_825_, 0);
lean_inc(v_fst_827_);
v_snd_828_ = lean_ctor_get(v_a_825_, 1);
lean_inc(v_snd_828_);
lean_dec(v_a_825_);
v_s_805_ = v_fst_827_;
v___y_806_ = v_snd_828_;
v___y_807_ = v___y_769_;
v___y_808_ = v_snd_826_;
goto v___jp_804_;
}
}
else
{
lean_dec_ref(v_children_803_);
lean_dec_ref(v_f_766_);
return v___x_822_;
}
}
else
{
lean_dec(v_entry_x3f_802_);
lean_dec(v_key_801_);
v_s_805_ = v_init_767_;
v___y_806_ = v___y_768_;
v___y_807_ = v___y_769_;
v___y_808_ = v___y_770_;
goto v___jp_804_;
}
v___jp_804_:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; uint8_t v___x_812_; 
v___x_809_ = lean_thunk_get_own(v_children_803_);
lean_dec_ref(v_children_803_);
v___x_810_ = lean_unsigned_to_nat(0u);
v___x_811_ = lean_array_get_size(v___x_809_);
v___x_812_ = lean_nat_dec_lt(v___x_810_, v___x_811_);
if (v___x_812_ == 0)
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
lean_dec(v___x_809_);
lean_dec_ref(v_f_766_);
v___x_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_813_, 0, v_s_805_);
lean_ctor_set(v___x_813_, 1, v___y_806_);
v___x_814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
lean_ctor_set(v___x_815_, 1, v___y_808_);
v___x_816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
return v___x_816_;
}
else
{
size_t v___x_817_; size_t v___x_818_; lean_object* v___x_819_; 
v___x_817_ = ((size_t)0ULL);
v___x_818_ = lean_usize_of_nat(v___x_811_);
v___x_819_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_766_, v___x_809_, v___x_817_, v___x_818_, v_s_805_, v___y_806_, v___y_807_, v___y_808_);
lean_dec(v___x_809_);
return v___x_819_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(lean_object* v_f_829_, lean_object* v_as_830_, size_t v_i_831_, size_t v_stop_832_, lean_object* v_b_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
uint8_t v___x_838_; 
v___x_838_ = lean_usize_dec_eq(v_i_831_, v_stop_832_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_839_ = lean_array_uget_borrowed(v_as_830_, v_i_831_);
lean_inc_ref(v_f_829_);
lean_inc(v___x_839_);
v___x_840_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v___x_839_, v_f_829_, v_b_833_, v___y_834_, v___y_835_, v___y_836_);
if (lean_obj_tag(v___x_840_) == 0)
{
lean_object* v_a_841_; lean_object* v_fst_842_; 
v_a_841_ = lean_ctor_get(v___x_840_, 0);
v_fst_842_ = lean_ctor_get(v_a_841_, 0);
if (lean_obj_tag(v_fst_842_) == 0)
{
lean_dec_ref(v_f_829_);
return v___x_840_;
}
else
{
lean_object* v_a_843_; lean_object* v_snd_844_; lean_object* v_fst_845_; lean_object* v_snd_846_; size_t v___x_847_; size_t v___x_848_; 
lean_inc(v_a_841_);
lean_dec_ref_known(v___x_840_, 1);
v_a_843_ = lean_ctor_get(v_fst_842_, 0);
lean_inc(v_a_843_);
v_snd_844_ = lean_ctor_get(v_a_841_, 1);
lean_inc(v_snd_844_);
lean_dec(v_a_841_);
v_fst_845_ = lean_ctor_get(v_a_843_, 0);
lean_inc(v_fst_845_);
v_snd_846_ = lean_ctor_get(v_a_843_, 1);
lean_inc(v_snd_846_);
lean_dec(v_a_843_);
v___x_847_ = ((size_t)1ULL);
v___x_848_ = lean_usize_add(v_i_831_, v___x_847_);
v_i_831_ = v___x_848_;
v_b_833_ = v_fst_845_;
v___y_834_ = v_snd_846_;
v___y_836_ = v_snd_844_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_829_);
return v___x_840_;
}
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
lean_dec_ref(v_f_829_);
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v_b_833_);
lean_ctor_set(v___x_850_, 1, v___y_834_);
v___x_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
v___x_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
lean_ctor_set(v___x_852_, 1, v___y_836_);
v___x_853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
return v___x_853_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_f_854_, lean_object* v_as_855_, lean_object* v_i_856_, lean_object* v_stop_857_, lean_object* v_b_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
size_t v_i_boxed_863_; size_t v_stop_boxed_864_; lean_object* v_res_865_; 
v_i_boxed_863_ = lean_unbox_usize(v_i_856_);
lean_dec(v_i_856_);
v_stop_boxed_864_ = lean_unbox_usize(v_stop_857_);
lean_dec(v_stop_857_);
v_res_865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_854_, v_as_855_, v_i_boxed_863_, v_stop_boxed_864_, v_b_858_, v___y_859_, v___y_860_, v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec_ref(v_as_855_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_t_866_, lean_object* v_f_867_, lean_object* v_init_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_866_, v_f_867_, v_init_868_, v___y_869_, v___y_870_, v___y_871_);
lean_dec_ref(v___y_870_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(lean_object* v_t_874_, lean_object* v_f_875_, lean_object* v_init_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
lean_object* v_tree_881_; lean_object* v___x_882_; 
v_tree_881_ = lean_ctor_get(v_t_874_, 1);
lean_inc_ref(v_tree_881_);
lean_dec_ref(v_t_874_);
v___x_882_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_tree_881_, v_f_875_, v_init_876_, v___y_877_, v___y_878_, v___y_879_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg___boxed(lean_object* v_t_883_, lean_object* v_f_884_, lean_object* v_init_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_883_, v_f_884_, v_init_885_, v___y_886_, v___y_887_, v___y_888_);
lean_dec_ref(v___y_887_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(lean_object* v_f_891_, lean_object* v_x_892_, lean_object* v_n_893_, lean_object* v_v_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_){
_start:
{
lean_object* v___x_899_; 
lean_inc_ref(v___y_896_);
v___x_899_ = lean_apply_6(v_f_891_, v_n_893_, v_v_894_, v___y_895_, v___y_896_, v___y_897_, lean_box(0));
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed(lean_object* v_f_900_, lean_object* v_x_901_, lean_object* v_n_902_, lean_object* v_v_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(v_f_900_, v_x_901_, v_n_902_, v_v_903_, v___y_904_, v___y_905_, v___y_906_);
lean_dec_ref(v___y_905_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(lean_object* v_t_909_, lean_object* v_f_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
lean_object* v___f_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v___f_915_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_915_, 0, v_f_910_);
v___x_916_ = lean_box(0);
v___x_917_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_909_, v___f_915_, v___x_916_, v___y_911_, v___y_912_, v___y_913_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___boxed(lean_object* v_t_918_, lean_object* v_f_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
lean_object* v_res_924_; 
v_res_924_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_918_, v_f_919_, v___y_920_, v___y_921_, v___y_922_);
lean_dec_ref(v___y_921_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(lean_object* v_f_925_, lean_object* v_keys_926_, lean_object* v_vals_927_, lean_object* v_i_928_, lean_object* v_acc_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v___x_934_; uint8_t v___x_935_; 
v___x_934_ = lean_array_get_size(v_keys_926_);
v___x_935_ = lean_nat_dec_lt(v_i_928_, v___x_934_);
if (v___x_935_ == 0)
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; 
lean_dec(v_i_928_);
lean_dec_ref(v_f_925_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v_acc_929_);
lean_ctor_set(v___x_936_, 1, v___y_930_);
v___x_937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_937_, 0, v___x_936_);
v___x_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
lean_ctor_set(v___x_938_, 1, v___y_932_);
v___x_939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
return v___x_939_;
}
else
{
lean_object* v_k_940_; lean_object* v_v_941_; lean_object* v___x_942_; 
v_k_940_ = lean_array_fget_borrowed(v_keys_926_, v_i_928_);
v_v_941_ = lean_array_fget_borrowed(v_vals_927_, v_i_928_);
lean_inc_ref(v_f_925_);
lean_inc_ref(v___y_931_);
lean_inc(v_v_941_);
lean_inc(v_k_940_);
v___x_942_ = lean_apply_7(v_f_925_, v_acc_929_, v_k_940_, v_v_941_, v___y_930_, v___y_931_, v___y_932_, lean_box(0));
if (lean_obj_tag(v___x_942_) == 0)
{
lean_object* v_a_943_; lean_object* v_fst_944_; 
v_a_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc(v_a_943_);
v_fst_944_ = lean_ctor_get(v_a_943_, 0);
if (lean_obj_tag(v_fst_944_) == 0)
{
lean_dec(v_a_943_);
lean_dec(v_i_928_);
lean_dec_ref(v_f_925_);
return v___x_942_;
}
else
{
lean_object* v_a_945_; lean_object* v_snd_946_; lean_object* v_fst_947_; lean_object* v_snd_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
lean_dec_ref_known(v___x_942_, 1);
v_a_945_ = lean_ctor_get(v_fst_944_, 0);
lean_inc(v_a_945_);
v_snd_946_ = lean_ctor_get(v_a_943_, 1);
lean_inc(v_snd_946_);
lean_dec(v_a_943_);
v_fst_947_ = lean_ctor_get(v_a_945_, 0);
lean_inc(v_fst_947_);
v_snd_948_ = lean_ctor_get(v_a_945_, 1);
lean_inc(v_snd_948_);
lean_dec(v_a_945_);
v___x_949_ = lean_unsigned_to_nat(1u);
v___x_950_ = lean_nat_add(v_i_928_, v___x_949_);
lean_dec(v_i_928_);
v_i_928_ = v___x_950_;
v_acc_929_ = v_fst_947_;
v___y_930_ = v_snd_948_;
v___y_932_ = v_snd_946_;
goto _start;
}
}
else
{
lean_dec(v_i_928_);
lean_dec_ref(v_f_925_);
return v___x_942_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg___boxed(lean_object* v_f_952_, lean_object* v_keys_953_, lean_object* v_vals_954_, lean_object* v_i_955_, lean_object* v_acc_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_952_, v_keys_953_, v_vals_954_, v_i_955_, v_acc_956_, v___y_957_, v___y_958_, v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec_ref(v_vals_954_);
lean_dec_ref(v_keys_953_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(lean_object* v_f_962_, lean_object* v_as_963_, size_t v_i_964_, size_t v_stop_965_, lean_object* v_b_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_){
_start:
{
lean_object* v_fst_972_; lean_object* v_snd_973_; lean_object* v_snd_974_; lean_object* v___y_979_; uint8_t v___x_986_; 
v___x_986_ = lean_usize_dec_eq(v_i_964_, v_stop_965_);
if (v___x_986_ == 0)
{
lean_object* v___x_987_; 
v___x_987_ = lean_array_uget_borrowed(v_as_963_, v_i_964_);
switch(lean_obj_tag(v___x_987_))
{
case 0:
{
lean_object* v_key_988_; lean_object* v_val_989_; lean_object* v___x_990_; 
v_key_988_ = lean_ctor_get(v___x_987_, 0);
v_val_989_ = lean_ctor_get(v___x_987_, 1);
lean_inc_ref(v_f_962_);
lean_inc_ref(v___y_968_);
lean_inc(v_val_989_);
lean_inc(v_key_988_);
v___x_990_ = lean_apply_7(v_f_962_, v_b_966_, v_key_988_, v_val_989_, v___y_967_, v___y_968_, v___y_969_, lean_box(0));
v___y_979_ = v___x_990_;
goto v___jp_978_;
}
case 1:
{
lean_object* v_node_991_; lean_object* v___x_992_; 
v_node_991_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_node_991_);
lean_inc_ref(v_f_962_);
v___x_992_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_962_, v_node_991_, v_b_966_, v___y_967_, v___y_968_, v___y_969_);
v___y_979_ = v___x_992_;
goto v___jp_978_;
}
default: 
{
v_fst_972_ = v_b_966_;
v_snd_973_ = v___y_967_;
v_snd_974_ = v___y_969_;
goto v___jp_971_;
}
}
}
else
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
lean_dec_ref(v_f_962_);
v___x_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_993_, 0, v_b_966_);
lean_ctor_set(v___x_993_, 1, v___y_967_);
v___x_994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_994_, 0, v___x_993_);
v___x_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
lean_ctor_set(v___x_995_, 1, v___y_969_);
v___x_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
return v___x_996_;
}
v___jp_971_:
{
size_t v___x_975_; size_t v___x_976_; 
v___x_975_ = ((size_t)1ULL);
v___x_976_ = lean_usize_add(v_i_964_, v___x_975_);
v_i_964_ = v___x_976_;
v_b_966_ = v_fst_972_;
v___y_967_ = v_snd_973_;
v___y_969_ = v_snd_974_;
goto _start;
}
v___jp_978_:
{
if (lean_obj_tag(v___y_979_) == 0)
{
lean_object* v_a_980_; lean_object* v_fst_981_; 
v_a_980_ = lean_ctor_get(v___y_979_, 0);
v_fst_981_ = lean_ctor_get(v_a_980_, 0);
if (lean_obj_tag(v_fst_981_) == 0)
{
lean_dec_ref(v_f_962_);
return v___y_979_;
}
else
{
lean_object* v_a_982_; lean_object* v_snd_983_; lean_object* v_fst_984_; lean_object* v_snd_985_; 
lean_inc(v_a_980_);
lean_dec_ref_known(v___y_979_, 1);
v_a_982_ = lean_ctor_get(v_fst_981_, 0);
lean_inc(v_a_982_);
v_snd_983_ = lean_ctor_get(v_a_980_, 1);
lean_inc(v_snd_983_);
lean_dec(v_a_980_);
v_fst_984_ = lean_ctor_get(v_a_982_, 0);
lean_inc(v_fst_984_);
v_snd_985_ = lean_ctor_get(v_a_982_, 1);
lean_inc(v_snd_985_);
lean_dec(v_a_982_);
v_fst_972_ = v_fst_984_;
v_snd_973_ = v_snd_985_;
v_snd_974_ = v_snd_983_;
goto v___jp_971_;
}
}
else
{
lean_dec_ref(v_f_962_);
return v___y_979_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(lean_object* v_f_997_, lean_object* v_x_998_, lean_object* v_x_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_){
_start:
{
if (lean_obj_tag(v_x_998_) == 0)
{
lean_object* v_es_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1020_; 
v_es_1004_ = lean_ctor_get(v_x_998_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v_x_998_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1006_ = v_x_998_;
v_isShared_1007_ = v_isSharedCheck_1020_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_es_1004_);
lean_dec(v_x_998_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1020_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = lean_unsigned_to_nat(0u);
v___x_1009_ = lean_array_get_size(v_es_1004_);
v___x_1010_ = lean_nat_dec_lt(v___x_1008_, v___x_1009_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v___x_1013_; 
lean_dec_ref(v_es_1004_);
lean_dec_ref(v_f_997_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v_x_999_);
lean_ctor_set(v___x_1011_, 1, v___y_1000_);
if (v_isShared_1007_ == 0)
{
lean_ctor_set_tag(v___x_1006_, 1);
lean_ctor_set(v___x_1006_, 0, v___x_1011_);
v___x_1013_ = v___x_1006_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1013_);
lean_ctor_set(v___x_1014_, 1, v___y_1002_);
v___x_1015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1014_);
return v___x_1015_;
}
}
else
{
size_t v___x_1017_; size_t v___x_1018_; lean_object* v___x_1019_; 
lean_del_object(v___x_1006_);
v___x_1017_ = ((size_t)0ULL);
v___x_1018_ = lean_usize_of_nat(v___x_1009_);
v___x_1019_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_997_, v_es_1004_, v___x_1017_, v___x_1018_, v_x_999_, v___y_1000_, v___y_1001_, v___y_1002_);
lean_dec_ref(v_es_1004_);
return v___x_1019_;
}
}
}
else
{
lean_object* v_ks_1021_; lean_object* v_vs_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v_ks_1021_ = lean_ctor_get(v_x_998_, 0);
lean_inc_ref(v_ks_1021_);
v_vs_1022_ = lean_ctor_get(v_x_998_, 1);
lean_inc_ref(v_vs_1022_);
lean_dec_ref_known(v_x_998_, 2);
v___x_1023_ = lean_unsigned_to_nat(0u);
v___x_1024_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_997_, v_ks_1021_, v_vs_1022_, v___x_1023_, v_x_999_, v___y_1000_, v___y_1001_, v___y_1002_);
lean_dec_ref(v_vs_1022_);
lean_dec_ref(v_ks_1021_);
return v___x_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v_f_1025_, lean_object* v_x_1026_, lean_object* v_x_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1025_, v_x_1026_, v_x_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
lean_dec_ref(v___y_1029_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg___boxed(lean_object* v_f_1033_, lean_object* v_as_1034_, lean_object* v_i_1035_, lean_object* v_stop_1036_, lean_object* v_b_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
size_t v_i_boxed_1042_; size_t v_stop_boxed_1043_; lean_object* v_res_1044_; 
v_i_boxed_1042_ = lean_unbox_usize(v_i_1035_);
lean_dec(v_i_1035_);
v_stop_boxed_1043_ = lean_unbox_usize(v_stop_1036_);
lean_dec(v_stop_1036_);
v_res_1044_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1033_, v_as_1034_, v_i_boxed_1042_, v_stop_boxed_1043_, v_b_1037_, v___y_1038_, v___y_1039_, v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec_ref(v_as_1034_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(lean_object* v_f_1045_, lean_object* v_x_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v___x_1053_; 
lean_inc_ref(v___y_1050_);
v___x_1053_ = lean_apply_6(v_f_1045_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, lean_box(0));
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed(lean_object* v_f_1054_, lean_object* v_x_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(v_f_1054_, v_x_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
lean_dec_ref(v___y_1059_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(lean_object* v_map_1063_, lean_object* v_f_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v___f_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___f_1069_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1069_, 0, v_f_1064_);
v___x_1070_ = lean_box(0);
v___x_1071_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v___f_1069_, v_map_1063_, v___x_1070_, v___y_1065_, v___y_1066_, v___y_1067_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___boxed(lean_object* v_map_1072_, lean_object* v_f_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1072_, v_f_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
lean_dec_ref(v___y_1075_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(lean_object* v_map_1079_, lean_object* v_f_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
lean_object* v_map_u2081_1085_; lean_object* v_map_u2082_1086_; lean_object* v___x_1087_; 
v_map_u2081_1085_ = lean_ctor_get(v_map_1079_, 0);
lean_inc_ref(v_map_u2081_1085_);
v_map_u2082_1086_ = lean_ctor_get(v_map_1079_, 1);
lean_inc_ref(v_map_u2082_1086_);
lean_dec_ref(v_map_1079_);
lean_inc_ref(v_f_1080_);
v___x_1087_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_map_u2081_1085_, v_f_1080_, v___y_1081_, v___y_1082_, v___y_1083_);
if (lean_obj_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v_fst_1089_; 
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
v_fst_1089_ = lean_ctor_get(v_a_1088_, 0);
if (lean_obj_tag(v_fst_1089_) == 0)
{
lean_dec_ref(v_map_u2082_1086_);
lean_dec_ref(v_f_1080_);
return v___x_1087_;
}
else
{
lean_object* v_a_1090_; lean_object* v_snd_1091_; lean_object* v_snd_1092_; lean_object* v___x_1093_; 
lean_inc(v_a_1088_);
lean_dec_ref_known(v___x_1087_, 1);
v_a_1090_ = lean_ctor_get(v_fst_1089_, 0);
lean_inc(v_a_1090_);
v_snd_1091_ = lean_ctor_get(v_a_1088_, 1);
lean_inc(v_snd_1091_);
lean_dec(v_a_1088_);
v_snd_1092_ = lean_ctor_get(v_a_1090_, 1);
lean_inc(v_snd_1092_);
lean_dec(v_a_1090_);
v___x_1093_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_u2082_1086_, v_f_1080_, v_snd_1092_, v___y_1082_, v_snd_1091_);
return v___x_1093_;
}
}
else
{
lean_dec_ref(v_map_u2082_1086_);
lean_dec_ref(v_f_1080_);
return v___x_1087_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5___boxed(lean_object* v_map_1094_, lean_object* v_f_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
lean_object* v_res_1100_; 
v_res_1100_ = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v_map_1094_, v_f_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
lean_dec_ref(v___y_1097_);
return v_res_1100_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__1(lean_object* v_x_1102_){
_start:
{
if (lean_obj_tag(v_x_1102_) == 0)
{
uint8_t v___x_1103_; 
v___x_1103_ = 0;
return v___x_1103_;
}
else
{
lean_object* v_head_1104_; lean_object* v_tail_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; 
v_head_1104_ = lean_ctor_get(v_x_1102_, 0);
v_tail_1105_ = lean_ctor_get(v_x_1102_, 1);
v___x_1106_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__1___closed__0));
v___x_1107_ = lean_string_dec_eq(v_head_1104_, v___x_1106_);
if (v___x_1107_ == 0)
{
v_x_1102_ = v_tail_1105_;
goto _start;
}
else
{
return v___x_1107_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__1___boxed(lean_object* v_x_1109_){
_start:
{
uint8_t v_res_1110_; lean_object* v_r_1111_; 
v_res_1110_ = l_List_any___at___00LeanExport_initState_spec__1(v_x_1109_);
lean_dec(v_x_1109_);
v_r_1111_ = lean_box(v_res_1110_);
return v_r_1111_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState(lean_object* v_env_1113_, lean_object* v_cliOptions_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_){
_start:
{
lean_object* v_fst_1119_; lean_object* v_snd_1120_; lean_object* v___f_1140_; lean_object* v_recursorMap_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___f_1140_ = ((lean_object*)(l_LeanExport_initState___closed__0));
v_recursorMap_1141_ = lean_box(1);
v___x_1142_ = l_Lean_Environment_constants(v_env_1113_);
v___x_1143_ = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v___x_1142_, v___f_1140_, v_recursorMap_1141_, v_a_1115_, v_a_1116_);
if (lean_obj_tag(v___x_1143_) == 0)
{
lean_object* v_a_1144_; lean_object* v_fst_1145_; 
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
lean_inc(v_a_1144_);
lean_dec_ref_known(v___x_1143_, 1);
v_fst_1145_ = lean_ctor_get(v_a_1144_, 0);
if (lean_obj_tag(v_fst_1145_) == 0)
{
lean_object* v_snd_1146_; lean_object* v_a_1147_; 
lean_inc_ref(v_fst_1145_);
v_snd_1146_ = lean_ctor_get(v_a_1144_, 1);
lean_inc(v_snd_1146_);
lean_dec(v_a_1144_);
v_a_1147_ = lean_ctor_get(v_fst_1145_, 0);
lean_inc(v_a_1147_);
lean_dec_ref_known(v_fst_1145_, 1);
v_fst_1119_ = v_a_1147_;
v_snd_1120_ = v_snd_1146_;
goto v___jp_1118_;
}
else
{
lean_object* v_a_1148_; lean_object* v_snd_1149_; lean_object* v_snd_1150_; 
v_a_1148_ = lean_ctor_get(v_fst_1145_, 0);
lean_inc(v_a_1148_);
v_snd_1149_ = lean_ctor_get(v_a_1144_, 1);
lean_inc(v_snd_1149_);
lean_dec(v_a_1144_);
v_snd_1150_ = lean_ctor_get(v_a_1148_, 1);
lean_inc(v_snd_1150_);
lean_dec(v_a_1148_);
v_fst_1119_ = v_snd_1150_;
v_snd_1120_ = v_snd_1149_;
goto v___jp_1118_;
}
}
else
{
lean_object* v_a_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1158_; 
v_a_1151_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1153_ = v___x_1143_;
v_isShared_1154_ = v_isSharedCheck_1158_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_a_1151_);
lean_dec(v___x_1143_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1158_;
goto v_resetjp_1152_;
}
v_resetjp_1152_:
{
lean_object* v___x_1156_; 
if (v_isShared_1154_ == 0)
{
v___x_1156_ = v___x_1153_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v_a_1151_);
v___x_1156_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
return v___x_1156_;
}
}
}
v___jp_1118_:
{
lean_object* v_visitedNames_1121_; lean_object* v_visitedLevels_1122_; lean_object* v_visitedExprs_1123_; lean_object* v_visitedConstants_1124_; lean_object* v_noMDataExprs_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1138_; 
v_visitedNames_1121_ = lean_ctor_get(v_snd_1120_, 0);
v_visitedLevels_1122_ = lean_ctor_get(v_snd_1120_, 1);
v_visitedExprs_1123_ = lean_ctor_get(v_snd_1120_, 2);
v_visitedConstants_1124_ = lean_ctor_get(v_snd_1120_, 3);
v_noMDataExprs_1125_ = lean_ctor_get(v_snd_1120_, 4);
v_isSharedCheck_1138_ = !lean_is_exclusive(v_snd_1120_);
if (v_isSharedCheck_1138_ == 0)
{
lean_object* v_unused_1139_; 
v_unused_1139_ = lean_ctor_get(v_snd_1120_, 5);
lean_dec(v_unused_1139_);
v___x_1127_ = v_snd_1120_;
v_isShared_1128_ = v_isSharedCheck_1138_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_noMDataExprs_1125_);
lean_inc(v_visitedConstants_1124_);
lean_inc(v_visitedExprs_1123_);
lean_inc(v_visitedLevels_1122_);
lean_inc(v_visitedNames_1121_);
lean_dec(v_snd_1120_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1138_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___x_1129_; uint8_t v___x_1130_; uint8_t v___x_1131_; uint8_t v___x_1132_; lean_object* v___x_1134_; 
v___x_1129_ = lean_box(0);
v___x_1130_ = l_List_any___at___00LeanExport_initState_spec__0(v_cliOptions_1114_);
v___x_1131_ = l_List_any___at___00LeanExport_initState_spec__1(v_cliOptions_1114_);
v___x_1132_ = l_List_any___at___00LeanExport_initState_spec__2(v_cliOptions_1114_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 5, v_fst_1119_);
v___x_1134_ = v___x_1127_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v_visitedNames_1121_);
lean_ctor_set(v_reuseFailAlloc_1137_, 1, v_visitedLevels_1122_);
lean_ctor_set(v_reuseFailAlloc_1137_, 2, v_visitedExprs_1123_);
lean_ctor_set(v_reuseFailAlloc_1137_, 3, v_visitedConstants_1124_);
lean_ctor_set(v_reuseFailAlloc_1137_, 4, v_noMDataExprs_1125_);
lean_ctor_set(v_reuseFailAlloc_1137_, 5, v_fst_1119_);
v___x_1134_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
lean_ctor_set_uint8(v___x_1134_, sizeof(void*)*6, v___x_1130_);
lean_ctor_set_uint8(v___x_1134_, sizeof(void*)*6 + 1, v___x_1131_);
lean_ctor_set_uint8(v___x_1134_, sizeof(void*)*6 + 2, v___x_1132_);
v___x_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1129_);
lean_ctor_set(v___x_1135_, 1, v___x_1134_);
v___x_1136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
return v___x_1136_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___boxed(lean_object* v_env_1159_, lean_object* v_cliOptions_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l_LeanExport_initState(v_env_1159_, v_cliOptions_1160_, v_a_1161_, v_a_1162_);
lean_dec_ref(v_a_1161_);
lean_dec(v_cliOptions_1160_);
lean_dec_ref(v_env_1159_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3(lean_object* v_val_1165_, lean_object* v_k_1166_, lean_object* v_t_1167_, lean_object* v_hl_1168_){
_start:
{
lean_object* v___x_1169_; 
v___x_1169_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_1165_, v_k_1166_, v_t_1167_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(lean_object* v_val_1170_, lean_object* v_as_1171_, lean_object* v_as_x27_1172_, lean_object* v_b_1173_, lean_object* v_a_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_1170_, v_as_x27_1172_, v_b_1173_, v___y_1176_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___boxed(lean_object* v_val_1179_, lean_object* v_as_1180_, lean_object* v_as_x27_1181_, lean_object* v_b_1182_, lean_object* v_a_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(v_val_1179_, v_as_1180_, v_as_x27_1181_, v_b_1182_, v_a_1183_, v___y_1184_, v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v_as_x27_1181_);
lean_dec(v_as_1180_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(lean_object* v_00_u03b1_1188_, lean_object* v_t_1189_, lean_object* v_f_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v___x_1195_; 
v___x_1195_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_1189_, v_f_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___boxed(lean_object* v_00_u03b1_1196_, lean_object* v_t_1197_, lean_object* v_f_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(v_00_u03b1_1196_, v_t_1197_, v_f_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
lean_dec_ref(v___y_1200_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(lean_object* v_00_u03b2_1204_, lean_object* v_map_1205_, lean_object* v_f_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1205_, v_f_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1212_, lean_object* v_map_1213_, lean_object* v_f_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
lean_object* v_res_1219_; 
v_res_1219_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(v_00_u03b2_1212_, v_map_1213_, v_f_1214_, v___y_1215_, v___y_1216_, v___y_1217_);
lean_dec_ref(v___y_1216_);
return v_res_1219_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(lean_object* v_00_u03b1_1220_, lean_object* v_00_u03c3_1221_, lean_object* v_t_1222_, lean_object* v_f_1223_, lean_object* v_init_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_1222_, v_f_1223_, v_init_1224_, v___y_1225_, v___y_1226_, v___y_1227_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___boxed(lean_object* v_00_u03b1_1230_, lean_object* v_00_u03c3_1231_, lean_object* v_t_1232_, lean_object* v_f_1233_, lean_object* v_init_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(v_00_u03b1_1230_, v_00_u03c3_1231_, v_t_1232_, v_f_1233_, v_init_1234_, v___y_1235_, v___y_1236_, v___y_1237_);
lean_dec_ref(v___y_1236_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(lean_object* v_map_1240_, lean_object* v_f_1241_, lean_object* v_init_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v___x_1247_; 
v___x_1247_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1241_, v_map_1240_, v_init_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg___boxed(lean_object* v_map_1248_, lean_object* v_f_1249_, lean_object* v_init_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v_res_1255_; 
v_res_1255_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(v_map_1248_, v_f_1249_, v_init_1250_, v___y_1251_, v___y_1252_, v___y_1253_);
lean_dec_ref(v___y_1252_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(lean_object* v_00_u03c3_1256_, lean_object* v_00_u03b2_1257_, lean_object* v_map_1258_, lean_object* v_f_1259_, lean_object* v_init_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
lean_object* v___x_1265_; 
v___x_1265_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1259_, v_map_1258_, v_init_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
return v___x_1265_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___boxed(lean_object* v_00_u03c3_1266_, lean_object* v_00_u03b2_1267_, lean_object* v_map_1268_, lean_object* v_f_1269_, lean_object* v_init_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(v_00_u03c3_1266_, v_00_u03b2_1267_, v_map_1268_, v_f_1269_, v_init_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
lean_dec_ref(v___y_1272_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(lean_object* v_00_u03b1_1276_, lean_object* v_00_u03c3_1277_, lean_object* v_t_1278_, lean_object* v_f_1279_, lean_object* v_init_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_1278_, v_f_1279_, v_init_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___boxed(lean_object* v_00_u03b1_1286_, lean_object* v_00_u03c3_1287_, lean_object* v_t_1288_, lean_object* v_f_1289_, lean_object* v_init_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(v_00_u03b1_1286_, v_00_u03c3_1287_, v_t_1288_, v_f_1289_, v_init_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
lean_dec_ref(v___y_1292_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(lean_object* v_00_u03c3_1296_, lean_object* v_00_u03b1_1297_, lean_object* v_00_u03b2_1298_, lean_object* v_f_1299_, lean_object* v_x_1300_, lean_object* v_x_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1299_, v_x_1300_, v_x_1301_, v___y_1302_, v___y_1303_, v___y_1304_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___boxed(lean_object* v_00_u03c3_1307_, lean_object* v_00_u03b1_1308_, lean_object* v_00_u03b2_1309_, lean_object* v_f_1310_, lean_object* v_x_1311_, lean_object* v_x_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_){
_start:
{
lean_object* v_res_1317_; 
v_res_1317_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(v_00_u03c3_1307_, v_00_u03b1_1308_, v_00_u03b2_1309_, v_f_1310_, v_x_1311_, v_x_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
lean_dec_ref(v___y_1314_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(lean_object* v_00_u03b1_1318_, lean_object* v_00_u03c3_1319_, lean_object* v_t_1320_, lean_object* v_f_1321_, lean_object* v_init_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v___x_1327_; 
v___x_1327_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_1320_, v_f_1321_, v_init_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1328_, lean_object* v_00_u03c3_1329_, lean_object* v_t_1330_, lean_object* v_f_1331_, lean_object* v_init_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(v_00_u03b1_1328_, v_00_u03c3_1329_, v_t_1330_, v_f_1331_, v_init_1332_, v___y_1333_, v___y_1334_, v___y_1335_);
lean_dec_ref(v___y_1334_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(lean_object* v_00_u03b1_1338_, lean_object* v_00_u03c3_1339_, lean_object* v_f_1340_, lean_object* v_as_1341_, size_t v_i_1342_, size_t v_stop_1343_, lean_object* v_b_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_1340_, v_as_1341_, v_i_1342_, v_stop_1343_, v_b_1344_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1350_, lean_object* v_00_u03c3_1351_, lean_object* v_f_1352_, lean_object* v_as_1353_, lean_object* v_i_1354_, lean_object* v_stop_1355_, lean_object* v_b_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
size_t v_i_boxed_1361_; size_t v_stop_boxed_1362_; lean_object* v_res_1363_; 
v_i_boxed_1361_ = lean_unbox_usize(v_i_1354_);
lean_dec(v_i_1354_);
v_stop_boxed_1362_ = lean_unbox_usize(v_stop_1355_);
lean_dec(v_stop_1355_);
v_res_1363_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(v_00_u03b1_1350_, v_00_u03c3_1351_, v_f_1352_, v_as_1353_, v_i_boxed_1361_, v_stop_boxed_1362_, v_b_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec_ref(v_as_1353_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(lean_object* v_00_u03b1_1364_, lean_object* v_00_u03b2_1365_, lean_object* v_00_u03c3_1366_, lean_object* v_f_1367_, lean_object* v_as_1368_, size_t v_i_1369_, size_t v_stop_1370_, lean_object* v_b_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1367_, v_as_1368_, v_i_1369_, v_stop_1370_, v_b_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___boxed(lean_object* v_00_u03b1_1377_, lean_object* v_00_u03b2_1378_, lean_object* v_00_u03c3_1379_, lean_object* v_f_1380_, lean_object* v_as_1381_, lean_object* v_i_1382_, lean_object* v_stop_1383_, lean_object* v_b_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
size_t v_i_boxed_1389_; size_t v_stop_boxed_1390_; lean_object* v_res_1391_; 
v_i_boxed_1389_ = lean_unbox_usize(v_i_1382_);
lean_dec(v_i_1382_);
v_stop_boxed_1390_ = lean_unbox_usize(v_stop_1383_);
lean_dec(v_stop_1383_);
v_res_1391_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(v_00_u03b1_1377_, v_00_u03b2_1378_, v_00_u03c3_1379_, v_f_1380_, v_as_1381_, v_i_boxed_1389_, v_stop_boxed_1390_, v_b_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
lean_dec_ref(v___y_1386_);
lean_dec_ref(v_as_1381_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(lean_object* v_00_u03c3_1392_, lean_object* v_00_u03b1_1393_, lean_object* v_00_u03b2_1394_, lean_object* v_f_1395_, lean_object* v_keys_1396_, lean_object* v_vals_1397_, lean_object* v_heq_1398_, lean_object* v_i_1399_, lean_object* v_acc_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_){
_start:
{
lean_object* v___x_1405_; 
v___x_1405_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_1395_, v_keys_1396_, v_vals_1397_, v_i_1399_, v_acc_1400_, v___y_1401_, v___y_1402_, v___y_1403_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___boxed(lean_object* v_00_u03c3_1406_, lean_object* v_00_u03b1_1407_, lean_object* v_00_u03b2_1408_, lean_object* v_f_1409_, lean_object* v_keys_1410_, lean_object* v_vals_1411_, lean_object* v_heq_1412_, lean_object* v_i_1413_, lean_object* v_acc_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(v_00_u03c3_1406_, v_00_u03b1_1407_, v_00_u03b2_1408_, v_f_1409_, v_keys_1410_, v_vals_1411_, v_heq_1412_, v_i_1413_, v_acc_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec_ref(v_vals_1411_);
lean_dec_ref(v_keys_1410_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_1420_, lean_object* v_00_u03c3_1421_, lean_object* v_f_1422_, lean_object* v_as_1423_, size_t v_i_1424_, size_t v_stop_1425_, lean_object* v_b_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
lean_object* v___x_1431_; 
v___x_1431_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_1422_, v_as_1423_, v_i_1424_, v_stop_1425_, v_b_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_1432_, lean_object* v_00_u03c3_1433_, lean_object* v_f_1434_, lean_object* v_as_1435_, lean_object* v_i_1436_, lean_object* v_stop_1437_, lean_object* v_b_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
size_t v_i_boxed_1443_; size_t v_stop_boxed_1444_; lean_object* v_res_1445_; 
v_i_boxed_1443_ = lean_unbox_usize(v_i_1436_);
lean_dec(v_i_1436_);
v_stop_boxed_1444_ = lean_unbox_usize(v_stop_1437_);
lean_dec(v_stop_1437_);
v_res_1445_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(v_00_u03b1_1432_, v_00_u03c3_1433_, v_f_1434_, v_as_1435_, v_i_boxed_1443_, v_stop_boxed_1444_, v_b_1438_, v___y_1439_, v___y_1440_, v___y_1441_);
lean_dec_ref(v___y_1440_);
lean_dec_ref(v_as_1435_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(lean_object* v_inst_1446_, lean_object* v_inst_1447_, lean_object* v_x_1448_, lean_object* v_getM_1449_, lean_object* v_setM_1450_, lean_object* v_rec_1451_, lean_object* v_write_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_){
_start:
{
lean_object* v___x_1456_; lean_object* v___x_1457_; 
lean_inc_ref(v_getM_1449_);
lean_inc_ref(v_a_1454_);
v___x_1456_ = lean_apply_1(v_getM_1449_, v_a_1454_);
lean_inc(v_x_1448_);
lean_inc_ref(v_inst_1446_);
lean_inc_ref(v_inst_1447_);
v___x_1457_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1447_, v_inst_1446_, v___x_1456_, v_x_1448_);
lean_dec_ref(v___x_1456_);
if (lean_obj_tag(v___x_1457_) == 1)
{
lean_object* v_val_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1466_; 
lean_dec_ref(v_write_1452_);
lean_dec_ref(v_rec_1451_);
lean_dec_ref(v_setM_1450_);
lean_dec_ref(v_getM_1449_);
lean_dec(v_x_1448_);
lean_dec_ref(v_inst_1447_);
lean_dec_ref(v_inst_1446_);
v_val_1458_ = lean_ctor_get(v___x_1457_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1457_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1460_ = v___x_1457_;
v_isShared_1461_ = v_isSharedCheck_1466_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_val_1458_);
lean_dec(v___x_1457_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1466_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1462_; lean_object* v___x_1464_; 
v___x_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1462_, 0, v_val_1458_);
lean_ctor_set(v___x_1462_, 1, v_a_1454_);
if (v_isShared_1461_ == 0)
{
lean_ctor_set_tag(v___x_1460_, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1462_);
v___x_1464_ = v___x_1460_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v___x_1462_);
v___x_1464_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
return v___x_1464_;
}
}
}
else
{
lean_object* v___x_1467_; 
lean_dec(v___x_1457_);
lean_inc_ref(v_a_1453_);
v___x_1467_ = lean_apply_3(v_rec_1451_, v_a_1453_, v_a_1454_, lean_box(0));
if (lean_obj_tag(v___x_1467_) == 0)
{
lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1508_; 
v_a_1468_ = lean_ctor_get(v___x_1467_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v___x_1467_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1470_ = v___x_1467_;
v_isShared_1471_ = v_isSharedCheck_1508_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_dec(v___x_1467_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1508_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v_fst_1472_; lean_object* v_snd_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1507_; 
v_fst_1472_ = lean_ctor_get(v_a_1468_, 0);
v_snd_1473_ = lean_ctor_get(v_a_1468_, 1);
v_isSharedCheck_1507_ = !lean_is_exclusive(v_a_1468_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1475_ = v_a_1468_;
v_isShared_1476_ = v_isSharedCheck_1507_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_snd_1473_);
lean_inc(v_fst_1472_);
lean_dec(v_a_1468_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1507_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v___x_1477_; lean_object* v_size_1478_; lean_object* v_snd_1480_; lean_object* v_out_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; uint8_t v___x_1497_; 
lean_inc_ref(v_getM_1449_);
lean_inc(v_snd_1473_);
v___x_1477_ = lean_apply_1(v_getM_1449_, v_snd_1473_);
v_size_1478_ = lean_ctor_get(v___x_1477_, 0);
lean_inc_n(v_size_1478_, 2);
lean_dec_ref(v___x_1477_);
v_out_1490_ = lean_ctor_get(v_a_1453_, 1);
v___x_1491_ = lean_st_ref_take(v_out_1490_);
v___x_1492_ = lean_apply_3(v_write_1452_, v_size_1478_, v_fst_1472_, v___x_1491_);
v___x_1493_ = lean_st_ref_put(v_out_1490_, v___x_1492_);
v___x_1494_ = lean_st_ref_get(v_out_1490_);
v___x_1495_ = lean_unsigned_to_nat(1048576u);
v___x_1496_ = lean_byte_array_size(v___x_1494_);
lean_dec(v___x_1494_);
v___x_1497_ = lean_nat_dec_le(v___x_1495_, v___x_1496_);
if (v___x_1497_ == 0)
{
v_snd_1480_ = v_snd_1473_;
goto v___jp_1479_;
}
else
{
lean_object* v___x_1498_; 
v___x_1498_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1490_);
if (lean_obj_tag(v___x_1498_) == 0)
{
lean_dec_ref_known(v___x_1498_, 1);
v_snd_1480_ = v_snd_1473_;
goto v___jp_1479_;
}
else
{
lean_object* v_a_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1506_; 
lean_dec(v_size_1478_);
lean_del_object(v___x_1475_);
lean_dec(v_snd_1473_);
lean_del_object(v___x_1470_);
lean_dec_ref(v_setM_1450_);
lean_dec_ref(v_getM_1449_);
lean_dec(v_x_1448_);
lean_dec_ref(v_inst_1447_);
lean_dec_ref(v_inst_1446_);
v_a_1499_ = lean_ctor_get(v___x_1498_, 0);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1498_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1501_ = v___x_1498_;
v_isShared_1502_ = v_isSharedCheck_1506_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_a_1499_);
lean_dec(v___x_1498_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1506_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1504_; 
if (v_isShared_1502_ == 0)
{
v___x_1504_ = v___x_1501_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_a_1499_);
v___x_1504_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
return v___x_1504_;
}
}
}
}
v___jp_1479_:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1485_; 
lean_inc_ref(v_snd_1480_);
v___x_1481_ = lean_apply_1(v_getM_1449_, v_snd_1480_);
lean_inc(v_size_1478_);
v___x_1482_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1447_, v_inst_1446_, v___x_1481_, v_x_1448_, v_size_1478_);
v___x_1483_ = lean_apply_2(v_setM_1450_, v_snd_1480_, v___x_1482_);
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 1, v___x_1483_);
lean_ctor_set(v___x_1475_, 0, v_size_1478_);
v___x_1485_ = v___x_1475_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v_size_1478_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v___x_1483_);
v___x_1485_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
lean_object* v___x_1487_; 
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 0, v___x_1485_);
v___x_1487_ = v___x_1470_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
}
}
else
{
lean_object* v_a_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1516_; 
lean_dec_ref(v_write_1452_);
lean_dec_ref(v_setM_1450_);
lean_dec_ref(v_getM_1449_);
lean_dec(v_x_1448_);
lean_dec_ref(v_inst_1447_);
lean_dec_ref(v_inst_1446_);
v_a_1509_ = lean_ctor_get(v___x_1467_, 0);
v_isSharedCheck_1516_ = !lean_is_exclusive(v___x_1467_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1511_ = v___x_1467_;
v_isShared_1512_ = v_isSharedCheck_1516_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_a_1509_);
lean_dec(v___x_1467_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1516_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1514_; 
if (v_isShared_1512_ == 0)
{
v___x_1514_ = v___x_1511_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v_a_1509_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg___boxed(lean_object* v_inst_1517_, lean_object* v_inst_1518_, lean_object* v_x_1519_, lean_object* v_getM_1520_, lean_object* v_setM_1521_, lean_object* v_rec_1522_, lean_object* v_write_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_){
_start:
{
lean_object* v_res_1527_; 
v_res_1527_ = l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(v_inst_1517_, v_inst_1518_, v_x_1519_, v_getM_1520_, v_setM_1521_, v_rec_1522_, v_write_1523_, v_a_1524_, v_a_1525_);
lean_dec_ref(v_a_1524_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx(lean_object* v_00_u03b1_1528_, lean_object* v_00_u03c3_1529_, lean_object* v_inst_1530_, lean_object* v_inst_1531_, lean_object* v_x_1532_, lean_object* v_getM_1533_, lean_object* v_setM_1534_, lean_object* v_rec_1535_, lean_object* v_write_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_){
_start:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; 
lean_inc_ref(v_getM_1533_);
lean_inc_ref(v_a_1538_);
v___x_1540_ = lean_apply_1(v_getM_1533_, v_a_1538_);
lean_inc(v_x_1532_);
lean_inc_ref(v_inst_1530_);
lean_inc_ref(v_inst_1531_);
v___x_1541_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1531_, v_inst_1530_, v___x_1540_, v_x_1532_);
lean_dec_ref(v___x_1540_);
if (lean_obj_tag(v___x_1541_) == 1)
{
lean_object* v_val_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1550_; 
lean_dec_ref(v_write_1536_);
lean_dec_ref(v_rec_1535_);
lean_dec_ref(v_setM_1534_);
lean_dec_ref(v_getM_1533_);
lean_dec(v_x_1532_);
lean_dec_ref(v_inst_1531_);
lean_dec_ref(v_inst_1530_);
v_val_1542_ = lean_ctor_get(v___x_1541_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v___x_1541_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1544_ = v___x_1541_;
v_isShared_1545_ = v_isSharedCheck_1550_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_val_1542_);
lean_dec(v___x_1541_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1550_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1546_; lean_object* v___x_1548_; 
v___x_1546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1546_, 0, v_val_1542_);
lean_ctor_set(v___x_1546_, 1, v_a_1538_);
if (v_isShared_1545_ == 0)
{
lean_ctor_set_tag(v___x_1544_, 0);
lean_ctor_set(v___x_1544_, 0, v___x_1546_);
v___x_1548_ = v___x_1544_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1546_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
}
else
{
lean_object* v___x_1551_; 
lean_dec(v___x_1541_);
lean_inc_ref(v_a_1537_);
v___x_1551_ = lean_apply_3(v_rec_1535_, v_a_1537_, v_a_1538_, lean_box(0));
if (lean_obj_tag(v___x_1551_) == 0)
{
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1592_; 
v_a_1552_ = lean_ctor_get(v___x_1551_, 0);
v_isSharedCheck_1592_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1554_ = v___x_1551_;
v_isShared_1555_ = v_isSharedCheck_1592_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v___x_1551_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1592_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v_fst_1556_; lean_object* v_snd_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1591_; 
v_fst_1556_ = lean_ctor_get(v_a_1552_, 0);
v_snd_1557_ = lean_ctor_get(v_a_1552_, 1);
v_isSharedCheck_1591_ = !lean_is_exclusive(v_a_1552_);
if (v_isSharedCheck_1591_ == 0)
{
v___x_1559_ = v_a_1552_;
v_isShared_1560_ = v_isSharedCheck_1591_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_snd_1557_);
lean_inc(v_fst_1556_);
lean_dec(v_a_1552_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1591_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1561_; lean_object* v_size_1562_; lean_object* v_snd_1564_; lean_object* v_out_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
lean_inc_ref(v_getM_1533_);
lean_inc(v_snd_1557_);
v___x_1561_ = lean_apply_1(v_getM_1533_, v_snd_1557_);
v_size_1562_ = lean_ctor_get(v___x_1561_, 0);
lean_inc_n(v_size_1562_, 2);
lean_dec_ref(v___x_1561_);
v_out_1574_ = lean_ctor_get(v_a_1537_, 1);
v___x_1575_ = lean_st_ref_take(v_out_1574_);
v___x_1576_ = lean_apply_3(v_write_1536_, v_size_1562_, v_fst_1556_, v___x_1575_);
v___x_1577_ = lean_st_ref_put(v_out_1574_, v___x_1576_);
v___x_1578_ = lean_st_ref_get(v_out_1574_);
v___x_1579_ = lean_unsigned_to_nat(1048576u);
v___x_1580_ = lean_byte_array_size(v___x_1578_);
lean_dec(v___x_1578_);
v___x_1581_ = lean_nat_dec_le(v___x_1579_, v___x_1580_);
if (v___x_1581_ == 0)
{
v_snd_1564_ = v_snd_1557_;
goto v___jp_1563_;
}
else
{
lean_object* v___x_1582_; 
v___x_1582_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1574_);
if (lean_obj_tag(v___x_1582_) == 0)
{
lean_dec_ref_known(v___x_1582_, 1);
v_snd_1564_ = v_snd_1557_;
goto v___jp_1563_;
}
else
{
lean_object* v_a_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1590_; 
lean_dec(v_size_1562_);
lean_del_object(v___x_1559_);
lean_dec(v_snd_1557_);
lean_del_object(v___x_1554_);
lean_dec_ref(v_setM_1534_);
lean_dec_ref(v_getM_1533_);
lean_dec(v_x_1532_);
lean_dec_ref(v_inst_1531_);
lean_dec_ref(v_inst_1530_);
v_a_1583_ = lean_ctor_get(v___x_1582_, 0);
v_isSharedCheck_1590_ = !lean_is_exclusive(v___x_1582_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1585_ = v___x_1582_;
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_a_1583_);
lean_dec(v___x_1582_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1588_; 
if (v_isShared_1586_ == 0)
{
v___x_1588_ = v___x_1585_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_a_1583_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
}
v___jp_1563_:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1569_; 
lean_inc_ref(v_snd_1564_);
v___x_1565_ = lean_apply_1(v_getM_1533_, v_snd_1564_);
lean_inc(v_size_1562_);
v___x_1566_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1531_, v_inst_1530_, v___x_1565_, v_x_1532_, v_size_1562_);
v___x_1567_ = lean_apply_2(v_setM_1534_, v_snd_1564_, v___x_1566_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 1, v___x_1567_);
lean_ctor_set(v___x_1559_, 0, v_size_1562_);
v___x_1569_ = v___x_1559_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v_size_1562_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v___x_1567_);
v___x_1569_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
lean_object* v___x_1571_; 
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 0, v___x_1569_);
v___x_1571_ = v___x_1554_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v___x_1569_);
v___x_1571_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
return v___x_1571_;
}
}
}
}
}
}
else
{
lean_object* v_a_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1600_; 
lean_dec_ref(v_write_1536_);
lean_dec_ref(v_setM_1534_);
lean_dec_ref(v_getM_1533_);
lean_dec(v_x_1532_);
lean_dec_ref(v_inst_1531_);
lean_dec_ref(v_inst_1530_);
v_a_1593_ = lean_ctor_get(v___x_1551_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1595_ = v___x_1551_;
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_a_1593_);
lean_dec(v___x_1551_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1598_; 
if (v_isShared_1596_ == 0)
{
v___x_1598_ = v___x_1595_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v_a_1593_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___boxed(lean_object* v_00_u03b1_1601_, lean_object* v_00_u03c3_1602_, lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_x_1605_, lean_object* v_getM_1606_, lean_object* v_setM_1607_, lean_object* v_rec_1608_, lean_object* v_write_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l___private_LeanExport_Basic_0__LeanExport_getIdx(v_00_u03b1_1601_, v_00_u03c3_1602_, v_inst_1603_, v_inst_1604_, v_x_1605_, v_getM_1606_, v_setM_1607_, v_rec_1608_, v_write_1609_, v_a_1610_, v_a_1611_);
lean_dec_ref(v_a_1610_);
return v_res_1613_;
}
}
static lean_object* _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l_instMonadEIO___redArg();
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(lean_object* v_msg_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
lean_object* v___x_1619_; lean_object* v___f_1620_; lean_object* v___f_1621_; lean_object* v___f_1622_; lean_object* v___f_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___f_1632_; lean_object* v___x_1169__overap_1633_; lean_object* v___x_1634_; 
v___x_1619_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1620_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1620_, 0, v___x_1619_);
v___f_1621_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1621_, 0, v___x_1619_);
v___f_1622_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1622_, 0, v___x_1619_);
v___f_1623_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1623_, 0, v___x_1619_);
v___x_1624_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1624_, 0, lean_box(0));
lean_closure_set(v___x_1624_, 1, lean_box(0));
lean_closure_set(v___x_1624_, 2, v___x_1619_);
v___x_1625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1624_);
lean_ctor_set(v___x_1625_, 1, v___f_1620_);
v___x_1626_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1626_, 0, lean_box(0));
lean_closure_set(v___x_1626_, 1, lean_box(0));
lean_closure_set(v___x_1626_, 2, v___x_1619_);
v___x_1627_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1625_);
lean_ctor_set(v___x_1627_, 1, v___x_1626_);
lean_ctor_set(v___x_1627_, 2, v___f_1621_);
lean_ctor_set(v___x_1627_, 3, v___f_1622_);
lean_ctor_set(v___x_1627_, 4, v___f_1623_);
v___x_1628_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1628_, 0, lean_box(0));
lean_closure_set(v___x_1628_, 1, lean_box(0));
lean_closure_set(v___x_1628_, 2, v___x_1619_);
v___x_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1627_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
v___x_1630_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedNameRec));
v___x_1631_ = l_instInhabitedOfMonad___redArg(v___x_1629_, v___x_1630_);
v___f_1632_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1632_, 0, v___x_1631_);
v___x_1169__overap_1633_ = lean_panic_fn_borrowed(v___f_1632_, v_msg_1615_);
lean_dec_ref(v___f_1632_);
lean_inc_ref(v___y_1616_);
v___x_1634_ = lean_apply_3(v___x_1169__overap_1633_, v___y_1616_, v___y_1617_, lean_box(0));
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___boxed(lean_object* v_msg_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_){
_start:
{
lean_object* v_res_1639_; 
v_res_1639_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v_msg_1635_, v___y_1636_, v___y_1637_);
lean_dec_ref(v___y_1636_);
return v_res_1639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(lean_object* v_a_1640_, lean_object* v_x_1641_){
_start:
{
if (lean_obj_tag(v_x_1641_) == 0)
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_box(0);
return v___x_1642_;
}
else
{
lean_object* v_key_1643_; lean_object* v_value_1644_; lean_object* v_tail_1645_; uint8_t v___x_1646_; 
v_key_1643_ = lean_ctor_get(v_x_1641_, 0);
v_value_1644_ = lean_ctor_get(v_x_1641_, 1);
v_tail_1645_ = lean_ctor_get(v_x_1641_, 2);
v___x_1646_ = lean_name_eq(v_key_1643_, v_a_1640_);
if (v___x_1646_ == 0)
{
v_x_1641_ = v_tail_1645_;
goto _start;
}
else
{
lean_object* v___x_1648_; 
lean_inc(v_value_1644_);
v___x_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1648_, 0, v_value_1644_);
return v___x_1648_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg___boxed(lean_object* v_a_1649_, lean_object* v_x_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1649_, v_x_1650_);
lean_dec(v_x_1650_);
lean_dec(v_a_1649_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(lean_object* v_m_1652_, lean_object* v_a_1653_){
_start:
{
lean_object* v_buckets_1654_; lean_object* v___x_1655_; uint64_t v___y_1657_; 
v_buckets_1654_ = lean_ctor_get(v_m_1652_, 1);
v___x_1655_ = lean_array_get_size(v_buckets_1654_);
if (lean_obj_tag(v_a_1653_) == 0)
{
uint64_t v___x_1671_; 
v___x_1671_ = 1723ULL;
v___y_1657_ = v___x_1671_;
goto v___jp_1656_;
}
else
{
uint64_t v_hash_1672_; 
v_hash_1672_ = lean_ctor_get_uint64(v_a_1653_, sizeof(void*)*2);
v___y_1657_ = v_hash_1672_;
goto v___jp_1656_;
}
v___jp_1656_:
{
uint64_t v___x_1658_; uint64_t v___x_1659_; uint64_t v_fold_1660_; uint64_t v___x_1661_; uint64_t v___x_1662_; uint64_t v___x_1663_; size_t v___x_1664_; size_t v___x_1665_; size_t v___x_1666_; size_t v___x_1667_; size_t v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1658_ = 32ULL;
v___x_1659_ = lean_uint64_shift_right(v___y_1657_, v___x_1658_);
v_fold_1660_ = lean_uint64_xor(v___y_1657_, v___x_1659_);
v___x_1661_ = 16ULL;
v___x_1662_ = lean_uint64_shift_right(v_fold_1660_, v___x_1661_);
v___x_1663_ = lean_uint64_xor(v_fold_1660_, v___x_1662_);
v___x_1664_ = lean_uint64_to_usize(v___x_1663_);
v___x_1665_ = lean_usize_of_nat(v___x_1655_);
v___x_1666_ = ((size_t)1ULL);
v___x_1667_ = lean_usize_sub(v___x_1665_, v___x_1666_);
v___x_1668_ = lean_usize_land(v___x_1664_, v___x_1667_);
v___x_1669_ = lean_array_uget_borrowed(v_buckets_1654_, v___x_1668_);
v___x_1670_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1653_, v___x_1669_);
return v___x_1670_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg___boxed(lean_object* v_m_1673_, lean_object* v_a_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1673_, v_a_1674_);
lean_dec(v_a_1674_);
lean_dec_ref(v_m_1673_);
return v_res_1675_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3(void){
_start:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1679_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1680_ = lean_unsigned_to_nat(18u);
v___x_1681_ = lean_unsigned_to_nat(154u);
v___x_1682_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__1));
v___x_1683_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1684_ = l_mkPanicMessageWithDecl(v___x_1683_, v___x_1682_, v___x_1681_, v___x_1680_, v___x_1679_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName(lean_object* v_n_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_){
_start:
{
lean_object* v___y_1690_; lean_object* v_visitedNames_1691_; lean_object* v_visitedLevels_1692_; lean_object* v_visitedExprs_1693_; lean_object* v_visitedConstants_1694_; lean_object* v_noMDataExprs_1695_; uint8_t v_exportMData_1696_; uint8_t v_exportUnsafe_1697_; uint8_t v_ignoreMissing_1698_; lean_object* v_recursorMap_1699_; lean_object* v_fst_1705_; lean_object* v_snd_1706_; lean_object* v_visitedNames_1734_; lean_object* v___x_1735_; 
v_visitedNames_1734_ = lean_ctor_get(v_a_1687_, 0);
v___x_1735_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_visitedNames_1734_, v_n_1685_);
if (lean_obj_tag(v___x_1735_) == 1)
{
lean_object* v_val_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1744_; 
lean_dec(v_n_1685_);
v_val_1736_ = lean_ctor_get(v___x_1735_, 0);
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1735_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1738_ = v___x_1735_;
v_isShared_1739_ = v_isSharedCheck_1744_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_val_1736_);
lean_dec(v___x_1735_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1744_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
lean_object* v___x_1740_; lean_object* v___x_1742_; 
v___x_1740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1740_, 0, v_val_1736_);
lean_ctor_set(v___x_1740_, 1, v_a_1687_);
if (v_isShared_1739_ == 0)
{
lean_ctor_set_tag(v___x_1738_, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1740_);
v___x_1742_ = v___x_1738_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v___x_1740_);
v___x_1742_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
return v___x_1742_;
}
}
}
else
{
lean_dec(v___x_1735_);
switch(lean_obj_tag(v_n_1685_))
{
case 0:
{
lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1745_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3, &l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3);
v___x_1746_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v___x_1745_, v_a_1686_, v_a_1687_);
if (lean_obj_tag(v___x_1746_) == 0)
{
lean_object* v_a_1747_; lean_object* v_fst_1748_; lean_object* v_snd_1749_; 
v_a_1747_ = lean_ctor_get(v___x_1746_, 0);
lean_inc(v_a_1747_);
lean_dec_ref_known(v___x_1746_, 1);
v_fst_1748_ = lean_ctor_get(v_a_1747_, 0);
lean_inc(v_fst_1748_);
v_snd_1749_ = lean_ctor_get(v_a_1747_, 1);
lean_inc(v_snd_1749_);
lean_dec(v_a_1747_);
v_fst_1705_ = v_fst_1748_;
v_snd_1706_ = v_snd_1749_;
goto v___jp_1704_;
}
else
{
lean_object* v_a_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1757_; 
v_a_1750_ = lean_ctor_get(v___x_1746_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1746_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1752_ = v___x_1746_;
v_isShared_1753_ = v_isSharedCheck_1757_;
goto v_resetjp_1751_;
}
else
{
lean_inc(v_a_1750_);
lean_dec(v___x_1746_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1757_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
lean_object* v___x_1755_; 
if (v_isShared_1753_ == 0)
{
v___x_1755_ = v___x_1752_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v_a_1750_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
}
}
case 1:
{
lean_object* v_pre_1758_; lean_object* v_str_1759_; lean_object* v___x_1760_; 
v_pre_1758_ = lean_ctor_get(v_n_1685_, 0);
v_str_1759_ = lean_ctor_get(v_n_1685_, 1);
lean_inc(v_pre_1758_);
v___x_1760_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1758_, v_a_1686_, v_a_1687_);
if (lean_obj_tag(v___x_1760_) == 0)
{
lean_object* v_a_1761_; lean_object* v_fst_1762_; lean_object* v_snd_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1770_; 
v_a_1761_ = lean_ctor_get(v___x_1760_, 0);
lean_inc(v_a_1761_);
lean_dec_ref_known(v___x_1760_, 1);
v_fst_1762_ = lean_ctor_get(v_a_1761_, 0);
v_snd_1763_ = lean_ctor_get(v_a_1761_, 1);
v_isSharedCheck_1770_ = !lean_is_exclusive(v_a_1761_);
if (v_isSharedCheck_1770_ == 0)
{
v___x_1765_ = v_a_1761_;
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_snd_1763_);
lean_inc(v_fst_1762_);
lean_dec(v_a_1761_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1768_; 
lean_inc_ref(v_str_1759_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 1, v_str_1759_);
v___x_1768_ = v___x_1765_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v_fst_1762_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_str_1759_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
v_fst_1705_ = v___x_1768_;
v_snd_1706_ = v_snd_1763_;
goto v___jp_1704_;
}
}
}
else
{
lean_dec_ref_known(v_n_1685_, 2);
return v___x_1760_;
}
}
default: 
{
lean_object* v_pre_1771_; lean_object* v_i_1772_; lean_object* v___x_1773_; 
v_pre_1771_ = lean_ctor_get(v_n_1685_, 0);
v_i_1772_ = lean_ctor_get(v_n_1685_, 1);
lean_inc(v_pre_1771_);
v___x_1773_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1771_, v_a_1686_, v_a_1687_);
if (lean_obj_tag(v___x_1773_) == 0)
{
lean_object* v_a_1774_; lean_object* v_fst_1775_; lean_object* v_snd_1776_; lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1783_; 
v_a_1774_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_a_1774_);
lean_dec_ref_known(v___x_1773_, 1);
v_fst_1775_ = lean_ctor_get(v_a_1774_, 0);
v_snd_1776_ = lean_ctor_get(v_a_1774_, 1);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_a_1774_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1778_ = v_a_1774_;
v_isShared_1779_ = v_isSharedCheck_1783_;
goto v_resetjp_1777_;
}
else
{
lean_inc(v_snd_1776_);
lean_inc(v_fst_1775_);
lean_dec(v_a_1774_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1783_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
lean_object* v___x_1781_; 
lean_inc(v_i_1772_);
if (v_isShared_1779_ == 0)
{
lean_ctor_set_tag(v___x_1778_, 1);
lean_ctor_set(v___x_1778_, 1, v_i_1772_);
v___x_1781_ = v___x_1778_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v_fst_1775_);
lean_ctor_set(v_reuseFailAlloc_1782_, 1, v_i_1772_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
v_fst_1705_ = v___x_1781_;
v_snd_1706_ = v_snd_1776_;
goto v___jp_1704_;
}
}
}
else
{
lean_dec_ref_known(v_n_1685_, 2);
return v___x_1773_;
}
}
}
}
v___jp_1689_:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
lean_inc(v___y_1690_);
v___x_1700_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_visitedNames_1691_, v_n_1685_, v___y_1690_);
v___x_1701_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1701_, 0, v___x_1700_);
lean_ctor_set(v___x_1701_, 1, v_visitedLevels_1692_);
lean_ctor_set(v___x_1701_, 2, v_visitedExprs_1693_);
lean_ctor_set(v___x_1701_, 3, v_visitedConstants_1694_);
lean_ctor_set(v___x_1701_, 4, v_noMDataExprs_1695_);
lean_ctor_set(v___x_1701_, 5, v_recursorMap_1699_);
lean_ctor_set_uint8(v___x_1701_, sizeof(void*)*6, v_exportMData_1696_);
lean_ctor_set_uint8(v___x_1701_, sizeof(void*)*6 + 1, v_exportUnsafe_1697_);
lean_ctor_set_uint8(v___x_1701_, sizeof(void*)*6 + 2, v_ignoreMissing_1698_);
v___x_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1702_, 0, v___y_1690_);
lean_ctor_set(v___x_1702_, 1, v___x_1701_);
v___x_1703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1702_);
return v___x_1703_;
}
v___jp_1704_:
{
lean_object* v_visitedNames_1707_; lean_object* v_visitedLevels_1708_; lean_object* v_visitedExprs_1709_; lean_object* v_visitedConstants_1710_; lean_object* v_noMDataExprs_1711_; uint8_t v_exportMData_1712_; uint8_t v_exportUnsafe_1713_; uint8_t v_ignoreMissing_1714_; lean_object* v_recursorMap_1715_; lean_object* v_size_1716_; lean_object* v_out_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; uint8_t v___x_1724_; 
v_visitedNames_1707_ = lean_ctor_get(v_snd_1706_, 0);
lean_inc_ref(v_visitedNames_1707_);
v_visitedLevels_1708_ = lean_ctor_get(v_snd_1706_, 1);
lean_inc_ref(v_visitedLevels_1708_);
v_visitedExprs_1709_ = lean_ctor_get(v_snd_1706_, 2);
lean_inc_ref(v_visitedExprs_1709_);
v_visitedConstants_1710_ = lean_ctor_get(v_snd_1706_, 3);
lean_inc_ref(v_visitedConstants_1710_);
v_noMDataExprs_1711_ = lean_ctor_get(v_snd_1706_, 4);
lean_inc_ref(v_noMDataExprs_1711_);
v_exportMData_1712_ = lean_ctor_get_uint8(v_snd_1706_, sizeof(void*)*6);
v_exportUnsafe_1713_ = lean_ctor_get_uint8(v_snd_1706_, sizeof(void*)*6 + 1);
v_ignoreMissing_1714_ = lean_ctor_get_uint8(v_snd_1706_, sizeof(void*)*6 + 2);
v_recursorMap_1715_ = lean_ctor_get(v_snd_1706_, 5);
lean_inc(v_recursorMap_1715_);
lean_dec_ref(v_snd_1706_);
v_size_1716_ = lean_ctor_get(v_visitedNames_1707_, 0);
lean_inc(v_size_1716_);
v_out_1717_ = lean_ctor_get(v_a_1686_, 1);
v___x_1718_ = lean_st_ref_take(v_out_1717_);
v___x_1719_ = l_LeanExport_Scan_writeNameLine(v_size_1716_, v_fst_1705_, v___x_1718_);
lean_dec_ref(v_fst_1705_);
v___x_1720_ = lean_st_ref_put(v_out_1717_, v___x_1719_);
v___x_1721_ = lean_st_ref_get(v_out_1717_);
v___x_1722_ = lean_unsigned_to_nat(1048576u);
v___x_1723_ = lean_byte_array_size(v___x_1721_);
lean_dec(v___x_1721_);
v___x_1724_ = lean_nat_dec_le(v___x_1722_, v___x_1723_);
if (v___x_1724_ == 0)
{
v___y_1690_ = v_size_1716_;
v_visitedNames_1691_ = v_visitedNames_1707_;
v_visitedLevels_1692_ = v_visitedLevels_1708_;
v_visitedExprs_1693_ = v_visitedExprs_1709_;
v_visitedConstants_1694_ = v_visitedConstants_1710_;
v_noMDataExprs_1695_ = v_noMDataExprs_1711_;
v_exportMData_1696_ = v_exportMData_1712_;
v_exportUnsafe_1697_ = v_exportUnsafe_1713_;
v_ignoreMissing_1698_ = v_ignoreMissing_1714_;
v_recursorMap_1699_ = v_recursorMap_1715_;
goto v___jp_1689_;
}
else
{
lean_object* v___x_1725_; 
v___x_1725_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1717_);
if (lean_obj_tag(v___x_1725_) == 0)
{
lean_dec_ref_known(v___x_1725_, 1);
v___y_1690_ = v_size_1716_;
v_visitedNames_1691_ = v_visitedNames_1707_;
v_visitedLevels_1692_ = v_visitedLevels_1708_;
v_visitedExprs_1693_ = v_visitedExprs_1709_;
v_visitedConstants_1694_ = v_visitedConstants_1710_;
v_noMDataExprs_1695_ = v_noMDataExprs_1711_;
v_exportMData_1696_ = v_exportMData_1712_;
v_exportUnsafe_1697_ = v_exportUnsafe_1713_;
v_ignoreMissing_1698_ = v_ignoreMissing_1714_;
v_recursorMap_1699_ = v_recursorMap_1715_;
goto v___jp_1689_;
}
else
{
lean_object* v_a_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1733_; 
lean_dec(v_size_1716_);
lean_dec(v_recursorMap_1715_);
lean_dec_ref(v_noMDataExprs_1711_);
lean_dec_ref(v_visitedConstants_1710_);
lean_dec_ref(v_visitedExprs_1709_);
lean_dec_ref(v_visitedLevels_1708_);
lean_dec_ref(v_visitedNames_1707_);
lean_dec(v_n_1685_);
v_a_1726_ = lean_ctor_get(v___x_1725_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v___x_1725_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1728_ = v___x_1725_;
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_a_1726_);
lean_dec(v___x_1725_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v___x_1731_; 
if (v_isShared_1729_ == 0)
{
v___x_1731_ = v___x_1728_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v_a_1726_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___boxed(lean_object* v_n_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v_res_1788_; 
v_res_1788_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_n_1784_, v_a_1785_, v_a_1786_);
lean_dec_ref(v_a_1785_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(lean_object* v_00_u03b2_1789_, lean_object* v_m_1790_, lean_object* v_a_1791_){
_start:
{
lean_object* v___x_1792_; 
v___x_1792_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1790_, v_a_1791_);
return v___x_1792_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___boxed(lean_object* v_00_u03b2_1793_, lean_object* v_m_1794_, lean_object* v_a_1795_){
_start:
{
lean_object* v_res_1796_; 
v_res_1796_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(v_00_u03b2_1793_, v_m_1794_, v_a_1795_);
lean_dec(v_a_1795_);
lean_dec_ref(v_m_1794_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(lean_object* v_00_u03b2_1797_, lean_object* v_a_1798_, lean_object* v_x_1799_){
_start:
{
lean_object* v___x_1800_; 
v___x_1800_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1798_, v_x_1799_);
return v___x_1800_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1801_, lean_object* v_a_1802_, lean_object* v_x_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(v_00_u03b2_1801_, v_a_1802_, v_x_1803_);
lean_dec(v_x_1803_);
lean_dec(v_a_1802_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(lean_object* v_msg_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_){
_start:
{
lean_object* v___x_1809_; lean_object* v___f_1810_; lean_object* v___f_1811_; lean_object* v___f_1812_; lean_object* v___f_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___f_1822_; lean_object* v___x_2634__overap_1823_; lean_object* v___x_1824_; 
v___x_1809_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1810_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1810_, 0, v___x_1809_);
v___f_1811_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1811_, 0, v___x_1809_);
v___f_1812_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1812_, 0, v___x_1809_);
v___f_1813_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1813_, 0, v___x_1809_);
v___x_1814_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1814_, 0, lean_box(0));
lean_closure_set(v___x_1814_, 1, lean_box(0));
lean_closure_set(v___x_1814_, 2, v___x_1809_);
v___x_1815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1814_);
lean_ctor_set(v___x_1815_, 1, v___f_1810_);
v___x_1816_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1816_, 0, lean_box(0));
lean_closure_set(v___x_1816_, 1, lean_box(0));
lean_closure_set(v___x_1816_, 2, v___x_1809_);
v___x_1817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1815_);
lean_ctor_set(v___x_1817_, 1, v___x_1816_);
lean_ctor_set(v___x_1817_, 2, v___f_1811_);
lean_ctor_set(v___x_1817_, 3, v___f_1812_);
lean_ctor_set(v___x_1817_, 4, v___f_1813_);
v___x_1818_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1818_, 0, lean_box(0));
lean_closure_set(v___x_1818_, 1, lean_box(0));
lean_closure_set(v___x_1818_, 2, v___x_1809_);
v___x_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1817_);
lean_ctor_set(v___x_1819_, 1, v___x_1818_);
v___x_1820_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedLevelRec));
v___x_1821_ = l_instInhabitedOfMonad___redArg(v___x_1819_, v___x_1820_);
v___f_1822_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1822_, 0, v___x_1821_);
v___x_2634__overap_1823_ = lean_panic_fn_borrowed(v___f_1822_, v_msg_1805_);
lean_dec_ref(v___f_1822_);
lean_inc_ref(v___y_1806_);
v___x_1824_ = lean_apply_3(v___x_2634__overap_1823_, v___y_1806_, v___y_1807_, lean_box(0));
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1___boxed(lean_object* v_msg_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v_msg_1825_, v___y_1826_, v___y_1827_);
lean_dec_ref(v___y_1826_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(lean_object* v_a_1830_, lean_object* v_x_1831_){
_start:
{
if (lean_obj_tag(v_x_1831_) == 0)
{
lean_object* v___x_1832_; 
v___x_1832_ = lean_box(0);
return v___x_1832_;
}
else
{
lean_object* v_key_1833_; lean_object* v_value_1834_; lean_object* v_tail_1835_; uint8_t v___x_1836_; 
v_key_1833_ = lean_ctor_get(v_x_1831_, 0);
v_value_1834_ = lean_ctor_get(v_x_1831_, 1);
v_tail_1835_ = lean_ctor_get(v_x_1831_, 2);
v___x_1836_ = lean_level_eq(v_key_1833_, v_a_1830_);
if (v___x_1836_ == 0)
{
v_x_1831_ = v_tail_1835_;
goto _start;
}
else
{
lean_object* v___x_1838_; 
lean_inc(v_value_1834_);
v___x_1838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1838_, 0, v_value_1834_);
return v___x_1838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg___boxed(lean_object* v_a_1839_, lean_object* v_x_1840_){
_start:
{
lean_object* v_res_1841_; 
v_res_1841_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1839_, v_x_1840_);
lean_dec(v_x_1840_);
lean_dec(v_a_1839_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(lean_object* v_m_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v_buckets_1844_; lean_object* v___x_1845_; uint64_t v___x_1846_; uint64_t v___x_1847_; uint64_t v___x_1848_; uint64_t v_fold_1849_; uint64_t v___x_1850_; uint64_t v___x_1851_; uint64_t v___x_1852_; size_t v___x_1853_; size_t v___x_1854_; size_t v___x_1855_; size_t v___x_1856_; size_t v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; 
v_buckets_1844_ = lean_ctor_get(v_m_1842_, 1);
v___x_1845_ = lean_array_get_size(v_buckets_1844_);
v___x_1846_ = l_Lean_Level_hash(v_a_1843_);
v___x_1847_ = 32ULL;
v___x_1848_ = lean_uint64_shift_right(v___x_1846_, v___x_1847_);
v_fold_1849_ = lean_uint64_xor(v___x_1846_, v___x_1848_);
v___x_1850_ = 16ULL;
v___x_1851_ = lean_uint64_shift_right(v_fold_1849_, v___x_1850_);
v___x_1852_ = lean_uint64_xor(v_fold_1849_, v___x_1851_);
v___x_1853_ = lean_uint64_to_usize(v___x_1852_);
v___x_1854_ = lean_usize_of_nat(v___x_1845_);
v___x_1855_ = ((size_t)1ULL);
v___x_1856_ = lean_usize_sub(v___x_1854_, v___x_1855_);
v___x_1857_ = lean_usize_land(v___x_1853_, v___x_1856_);
v___x_1858_ = lean_array_uget_borrowed(v_buckets_1844_, v___x_1857_);
v___x_1859_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1843_, v___x_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg___boxed(lean_object* v_m_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_1860_, v_a_1861_);
lean_dec(v_a_1861_);
lean_dec_ref(v_m_1860_);
return v_res_1862_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1(void){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
v___x_1864_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1865_ = lean_unsigned_to_nat(23u);
v___x_1866_ = lean_unsigned_to_nat(162u);
v___x_1867_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0));
v___x_1868_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1869_ = l_mkPanicMessageWithDecl(v___x_1868_, v___x_1867_, v___x_1866_, v___x_1865_, v___x_1864_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel(lean_object* v_l_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_){
_start:
{
lean_object* v___y_1875_; lean_object* v_visitedNames_1876_; lean_object* v_visitedLevels_1877_; lean_object* v_visitedExprs_1878_; lean_object* v_visitedConstants_1879_; lean_object* v_noMDataExprs_1880_; uint8_t v_exportMData_1881_; uint8_t v_exportUnsafe_1882_; uint8_t v_ignoreMissing_1883_; lean_object* v_recursorMap_1884_; lean_object* v_fst_1890_; lean_object* v_snd_1891_; lean_object* v_visitedLevels_1919_; lean_object* v___x_1920_; 
v_visitedLevels_1919_ = lean_ctor_get(v_a_1872_, 1);
v___x_1920_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_visitedLevels_1919_, v_l_1870_);
if (lean_obj_tag(v___x_1920_) == 1)
{
lean_object* v_val_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1929_; 
lean_dec(v_l_1870_);
v_val_1921_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1929_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1923_ = v___x_1920_;
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_val_1921_);
lean_dec(v___x_1920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1925_; lean_object* v___x_1927_; 
v___x_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1925_, 0, v_val_1921_);
lean_ctor_set(v___x_1925_, 1, v_a_1872_);
if (v_isShared_1924_ == 0)
{
lean_ctor_set_tag(v___x_1923_, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1925_);
v___x_1927_ = v___x_1923_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
else
{
lean_dec(v___x_1920_);
switch(lean_obj_tag(v_l_1870_))
{
case 1:
{
lean_object* v_a_1930_; lean_object* v___x_1931_; 
v_a_1930_ = lean_ctor_get(v_l_1870_, 0);
lean_inc(v_a_1930_);
v___x_1931_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1930_, v_a_1871_, v_a_1872_);
if (lean_obj_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1941_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1934_ = v___x_1931_;
v_isShared_1935_ = v_isSharedCheck_1941_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1941_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v_fst_1936_; lean_object* v_snd_1937_; lean_object* v___x_1939_; 
v_fst_1936_ = lean_ctor_get(v_a_1932_, 0);
lean_inc(v_fst_1936_);
v_snd_1937_ = lean_ctor_get(v_a_1932_, 1);
lean_inc(v_snd_1937_);
lean_dec(v_a_1932_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 0, v_fst_1936_);
v___x_1939_ = v___x_1934_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_fst_1936_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
v_fst_1890_ = v___x_1939_;
v_snd_1891_ = v_snd_1937_;
goto v___jp_1889_;
}
}
}
else
{
lean_dec_ref_known(v_l_1870_, 1);
return v___x_1931_;
}
}
case 2:
{
lean_object* v_a_1942_; lean_object* v_a_1943_; lean_object* v___x_1944_; 
v_a_1942_ = lean_ctor_get(v_l_1870_, 0);
v_a_1943_ = lean_ctor_get(v_l_1870_, 1);
lean_inc(v_a_1942_);
v___x_1944_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1942_, v_a_1871_, v_a_1872_);
if (lean_obj_tag(v___x_1944_) == 0)
{
lean_object* v_a_1945_; lean_object* v_fst_1946_; lean_object* v_snd_1947_; lean_object* v___x_1948_; 
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v___x_1944_, 1);
v_fst_1946_ = lean_ctor_get(v_a_1945_, 0);
lean_inc(v_fst_1946_);
v_snd_1947_ = lean_ctor_get(v_a_1945_, 1);
lean_inc(v_snd_1947_);
lean_dec(v_a_1945_);
lean_inc(v_a_1943_);
v___x_1948_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1943_, v_a_1871_, v_snd_1947_);
if (lean_obj_tag(v___x_1948_) == 0)
{
lean_object* v_a_1949_; lean_object* v_fst_1950_; lean_object* v_snd_1951_; lean_object* v___x_1953_; uint8_t v_isShared_1954_; uint8_t v_isSharedCheck_1958_; 
v_a_1949_ = lean_ctor_get(v___x_1948_, 0);
lean_inc(v_a_1949_);
lean_dec_ref_known(v___x_1948_, 1);
v_fst_1950_ = lean_ctor_get(v_a_1949_, 0);
v_snd_1951_ = lean_ctor_get(v_a_1949_, 1);
v_isSharedCheck_1958_ = !lean_is_exclusive(v_a_1949_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1953_ = v_a_1949_;
v_isShared_1954_ = v_isSharedCheck_1958_;
goto v_resetjp_1952_;
}
else
{
lean_inc(v_snd_1951_);
lean_inc(v_fst_1950_);
lean_dec(v_a_1949_);
v___x_1953_ = lean_box(0);
v_isShared_1954_ = v_isSharedCheck_1958_;
goto v_resetjp_1952_;
}
v_resetjp_1952_:
{
lean_object* v___x_1956_; 
if (v_isShared_1954_ == 0)
{
lean_ctor_set_tag(v___x_1953_, 1);
lean_ctor_set(v___x_1953_, 1, v_fst_1950_);
lean_ctor_set(v___x_1953_, 0, v_fst_1946_);
v___x_1956_ = v___x_1953_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v_fst_1946_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v_fst_1950_);
v___x_1956_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
v_fst_1890_ = v___x_1956_;
v_snd_1891_ = v_snd_1951_;
goto v___jp_1889_;
}
}
}
else
{
lean_dec(v_fst_1946_);
lean_dec_ref_known(v_l_1870_, 2);
return v___x_1948_;
}
}
else
{
lean_dec_ref_known(v_l_1870_, 2);
return v___x_1944_;
}
}
case 3:
{
lean_object* v_a_1959_; lean_object* v_a_1960_; lean_object* v___x_1961_; 
v_a_1959_ = lean_ctor_get(v_l_1870_, 0);
v_a_1960_ = lean_ctor_get(v_l_1870_, 1);
lean_inc(v_a_1959_);
v___x_1961_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1959_, v_a_1871_, v_a_1872_);
if (lean_obj_tag(v___x_1961_) == 0)
{
lean_object* v_a_1962_; lean_object* v_fst_1963_; lean_object* v_snd_1964_; lean_object* v___x_1965_; 
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
lean_inc(v_a_1962_);
lean_dec_ref_known(v___x_1961_, 1);
v_fst_1963_ = lean_ctor_get(v_a_1962_, 0);
lean_inc(v_fst_1963_);
v_snd_1964_ = lean_ctor_get(v_a_1962_, 1);
lean_inc(v_snd_1964_);
lean_dec(v_a_1962_);
lean_inc(v_a_1960_);
v___x_1965_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1960_, v_a_1871_, v_snd_1964_);
if (lean_obj_tag(v___x_1965_) == 0)
{
lean_object* v_a_1966_; lean_object* v_fst_1967_; lean_object* v_snd_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1975_; 
v_a_1966_ = lean_ctor_get(v___x_1965_, 0);
lean_inc(v_a_1966_);
lean_dec_ref_known(v___x_1965_, 1);
v_fst_1967_ = lean_ctor_get(v_a_1966_, 0);
v_snd_1968_ = lean_ctor_get(v_a_1966_, 1);
v_isSharedCheck_1975_ = !lean_is_exclusive(v_a_1966_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1970_ = v_a_1966_;
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_snd_1968_);
lean_inc(v_fst_1967_);
lean_dec(v_a_1966_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1973_; 
if (v_isShared_1971_ == 0)
{
lean_ctor_set_tag(v___x_1970_, 2);
lean_ctor_set(v___x_1970_, 1, v_fst_1967_);
lean_ctor_set(v___x_1970_, 0, v_fst_1963_);
v___x_1973_ = v___x_1970_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_fst_1963_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_fst_1967_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
v_fst_1890_ = v___x_1973_;
v_snd_1891_ = v_snd_1968_;
goto v___jp_1889_;
}
}
}
else
{
lean_dec(v_fst_1963_);
lean_dec_ref_known(v_l_1870_, 2);
return v___x_1965_;
}
}
else
{
lean_dec_ref_known(v_l_1870_, 2);
return v___x_1961_;
}
}
case 4:
{
lean_object* v_a_1976_; lean_object* v___x_1977_; 
v_a_1976_ = lean_ctor_get(v_l_1870_, 0);
lean_inc(v_a_1976_);
v___x_1977_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_a_1976_, v_a_1871_, v_a_1872_);
if (lean_obj_tag(v___x_1977_) == 0)
{
lean_object* v_a_1978_; lean_object* v___x_1980_; uint8_t v_isShared_1981_; uint8_t v_isSharedCheck_1987_; 
v_a_1978_ = lean_ctor_get(v___x_1977_, 0);
v_isSharedCheck_1987_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_1987_ == 0)
{
v___x_1980_ = v___x_1977_;
v_isShared_1981_ = v_isSharedCheck_1987_;
goto v_resetjp_1979_;
}
else
{
lean_inc(v_a_1978_);
lean_dec(v___x_1977_);
v___x_1980_ = lean_box(0);
v_isShared_1981_ = v_isSharedCheck_1987_;
goto v_resetjp_1979_;
}
v_resetjp_1979_:
{
lean_object* v_fst_1982_; lean_object* v_snd_1983_; lean_object* v___x_1985_; 
v_fst_1982_ = lean_ctor_get(v_a_1978_, 0);
lean_inc(v_fst_1982_);
v_snd_1983_ = lean_ctor_get(v_a_1978_, 1);
lean_inc(v_snd_1983_);
lean_dec(v_a_1978_);
if (v_isShared_1981_ == 0)
{
lean_ctor_set_tag(v___x_1980_, 3);
lean_ctor_set(v___x_1980_, 0, v_fst_1982_);
v___x_1985_ = v___x_1980_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1986_; 
v_reuseFailAlloc_1986_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1986_, 0, v_fst_1982_);
v___x_1985_ = v_reuseFailAlloc_1986_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
v_fst_1890_ = v___x_1985_;
v_snd_1891_ = v_snd_1983_;
goto v___jp_1889_;
}
}
}
else
{
lean_dec_ref_known(v_l_1870_, 1);
return v___x_1977_;
}
}
default: 
{
lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1988_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1, &l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1);
v___x_1989_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v___x_1988_, v_a_1871_, v_a_1872_);
if (lean_obj_tag(v___x_1989_) == 0)
{
lean_object* v_a_1990_; lean_object* v_fst_1991_; lean_object* v_snd_1992_; 
v_a_1990_ = lean_ctor_get(v___x_1989_, 0);
lean_inc(v_a_1990_);
lean_dec_ref_known(v___x_1989_, 1);
v_fst_1991_ = lean_ctor_get(v_a_1990_, 0);
lean_inc(v_fst_1991_);
v_snd_1992_ = lean_ctor_get(v_a_1990_, 1);
lean_inc(v_snd_1992_);
lean_dec(v_a_1990_);
v_fst_1890_ = v_fst_1991_;
v_snd_1891_ = v_snd_1992_;
goto v___jp_1889_;
}
else
{
lean_object* v_a_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2000_; 
lean_dec(v_l_1870_);
v_a_1993_ = lean_ctor_get(v___x_1989_, 0);
v_isSharedCheck_2000_ = !lean_is_exclusive(v___x_1989_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1995_ = v___x_1989_;
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_a_1993_);
lean_dec(v___x_1989_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1998_; 
if (v_isShared_1996_ == 0)
{
v___x_1998_ = v___x_1995_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_a_1993_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
}
}
}
}
v___jp_1874_:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
lean_inc(v___y_1875_);
v___x_1885_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_visitedLevels_1877_, v_l_1870_, v___y_1875_);
v___x_1886_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1886_, 0, v_visitedNames_1876_);
lean_ctor_set(v___x_1886_, 1, v___x_1885_);
lean_ctor_set(v___x_1886_, 2, v_visitedExprs_1878_);
lean_ctor_set(v___x_1886_, 3, v_visitedConstants_1879_);
lean_ctor_set(v___x_1886_, 4, v_noMDataExprs_1880_);
lean_ctor_set(v___x_1886_, 5, v_recursorMap_1884_);
lean_ctor_set_uint8(v___x_1886_, sizeof(void*)*6, v_exportMData_1881_);
lean_ctor_set_uint8(v___x_1886_, sizeof(void*)*6 + 1, v_exportUnsafe_1882_);
lean_ctor_set_uint8(v___x_1886_, sizeof(void*)*6 + 2, v_ignoreMissing_1883_);
v___x_1887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1887_, 0, v___y_1875_);
lean_ctor_set(v___x_1887_, 1, v___x_1886_);
v___x_1888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
return v___x_1888_;
}
v___jp_1889_:
{
lean_object* v_visitedLevels_1892_; lean_object* v_visitedNames_1893_; lean_object* v_visitedExprs_1894_; lean_object* v_visitedConstants_1895_; lean_object* v_noMDataExprs_1896_; uint8_t v_exportMData_1897_; uint8_t v_exportUnsafe_1898_; uint8_t v_ignoreMissing_1899_; lean_object* v_recursorMap_1900_; lean_object* v_size_1901_; lean_object* v_out_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; uint8_t v___x_1909_; 
v_visitedLevels_1892_ = lean_ctor_get(v_snd_1891_, 1);
lean_inc_ref(v_visitedLevels_1892_);
v_visitedNames_1893_ = lean_ctor_get(v_snd_1891_, 0);
lean_inc_ref(v_visitedNames_1893_);
v_visitedExprs_1894_ = lean_ctor_get(v_snd_1891_, 2);
lean_inc_ref(v_visitedExprs_1894_);
v_visitedConstants_1895_ = lean_ctor_get(v_snd_1891_, 3);
lean_inc_ref(v_visitedConstants_1895_);
v_noMDataExprs_1896_ = lean_ctor_get(v_snd_1891_, 4);
lean_inc_ref(v_noMDataExprs_1896_);
v_exportMData_1897_ = lean_ctor_get_uint8(v_snd_1891_, sizeof(void*)*6);
v_exportUnsafe_1898_ = lean_ctor_get_uint8(v_snd_1891_, sizeof(void*)*6 + 1);
v_ignoreMissing_1899_ = lean_ctor_get_uint8(v_snd_1891_, sizeof(void*)*6 + 2);
v_recursorMap_1900_ = lean_ctor_get(v_snd_1891_, 5);
lean_inc(v_recursorMap_1900_);
lean_dec_ref(v_snd_1891_);
v_size_1901_ = lean_ctor_get(v_visitedLevels_1892_, 0);
lean_inc(v_size_1901_);
v_out_1902_ = lean_ctor_get(v_a_1871_, 1);
v___x_1903_ = lean_st_ref_take(v_out_1902_);
v___x_1904_ = l_LeanExport_Scan_writeLevelLine(v_size_1901_, v_fst_1890_, v___x_1903_);
v___x_1905_ = lean_st_ref_put(v_out_1902_, v___x_1904_);
v___x_1906_ = lean_st_ref_get(v_out_1902_);
v___x_1907_ = lean_unsigned_to_nat(1048576u);
v___x_1908_ = lean_byte_array_size(v___x_1906_);
lean_dec(v___x_1906_);
v___x_1909_ = lean_nat_dec_le(v___x_1907_, v___x_1908_);
if (v___x_1909_ == 0)
{
v___y_1875_ = v_size_1901_;
v_visitedNames_1876_ = v_visitedNames_1893_;
v_visitedLevels_1877_ = v_visitedLevels_1892_;
v_visitedExprs_1878_ = v_visitedExprs_1894_;
v_visitedConstants_1879_ = v_visitedConstants_1895_;
v_noMDataExprs_1880_ = v_noMDataExprs_1896_;
v_exportMData_1881_ = v_exportMData_1897_;
v_exportUnsafe_1882_ = v_exportUnsafe_1898_;
v_ignoreMissing_1883_ = v_ignoreMissing_1899_;
v_recursorMap_1884_ = v_recursorMap_1900_;
goto v___jp_1874_;
}
else
{
lean_object* v___x_1910_; 
v___x_1910_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1902_);
if (lean_obj_tag(v___x_1910_) == 0)
{
lean_dec_ref_known(v___x_1910_, 1);
v___y_1875_ = v_size_1901_;
v_visitedNames_1876_ = v_visitedNames_1893_;
v_visitedLevels_1877_ = v_visitedLevels_1892_;
v_visitedExprs_1878_ = v_visitedExprs_1894_;
v_visitedConstants_1879_ = v_visitedConstants_1895_;
v_noMDataExprs_1880_ = v_noMDataExprs_1896_;
v_exportMData_1881_ = v_exportMData_1897_;
v_exportUnsafe_1882_ = v_exportUnsafe_1898_;
v_ignoreMissing_1883_ = v_ignoreMissing_1899_;
v_recursorMap_1884_ = v_recursorMap_1900_;
goto v___jp_1874_;
}
else
{
lean_object* v_a_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1918_; 
lean_dec(v_size_1901_);
lean_dec(v_recursorMap_1900_);
lean_dec_ref(v_noMDataExprs_1896_);
lean_dec_ref(v_visitedConstants_1895_);
lean_dec_ref(v_visitedExprs_1894_);
lean_dec_ref(v_visitedNames_1893_);
lean_dec_ref(v_visitedLevels_1892_);
lean_dec(v_l_1870_);
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
v_isSharedCheck_1918_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1918_ == 0)
{
v___x_1913_ = v___x_1910_;
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_a_1911_);
lean_dec(v___x_1910_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1916_; 
if (v_isShared_1914_ == 0)
{
v___x_1916_ = v___x_1913_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_a_1911_);
v___x_1916_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
return v___x_1916_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___boxed(lean_object* v_l_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_){
_start:
{
lean_object* v_res_2005_; 
v_res_2005_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_l_2001_, v_a_2002_, v_a_2003_);
lean_dec_ref(v_a_2002_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(lean_object* v_00_u03b2_2006_, lean_object* v_m_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v___x_2009_; 
v___x_2009_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_2007_, v_a_2008_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___boxed(lean_object* v_00_u03b2_2010_, lean_object* v_m_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(v_00_u03b2_2010_, v_m_2011_, v_a_2012_);
lean_dec(v_a_2012_);
lean_dec_ref(v_m_2011_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(lean_object* v_00_u03b2_2014_, lean_object* v_a_2015_, lean_object* v_x_2016_){
_start:
{
lean_object* v___x_2017_; 
v___x_2017_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_2015_, v_x_2016_);
return v___x_2017_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2018_, lean_object* v_a_2019_, lean_object* v_x_2020_){
_start:
{
lean_object* v_res_2021_; 
v_res_2021_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(v_00_u03b2_2018_, v_a_2019_, v_x_2020_);
lean_dec(v_x_2020_);
lean_dec(v_a_2019_);
return v_res_2021_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(lean_object* v_a_2022_, lean_object* v_a_2023_){
_start:
{
if (lean_obj_tag(v_a_2022_) == 0)
{
lean_object* v___x_2024_; 
v___x_2024_ = l_List_reverse___redArg(v_a_2023_);
return v___x_2024_;
}
else
{
lean_object* v_head_2025_; lean_object* v_tail_2026_; lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2035_; 
v_head_2025_ = lean_ctor_get(v_a_2022_, 0);
v_tail_2026_ = lean_ctor_get(v_a_2022_, 1);
v_isSharedCheck_2035_ = !lean_is_exclusive(v_a_2022_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_2028_ = v_a_2022_;
v_isShared_2029_ = v_isSharedCheck_2035_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_tail_2026_);
lean_inc(v_head_2025_);
lean_dec(v_a_2022_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2035_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v___x_2030_; lean_object* v___x_2032_; 
v___x_2030_ = l_Lean_Level_param___override(v_head_2025_);
if (v_isShared_2029_ == 0)
{
lean_ctor_set(v___x_2028_, 1, v_a_2023_);
lean_ctor_set(v___x_2028_, 0, v___x_2030_);
v___x_2032_ = v___x_2028_;
goto v_reusejp_2031_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v___x_2030_);
lean_ctor_set(v_reuseFailAlloc_2034_, 1, v_a_2023_);
v___x_2032_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2031_;
}
v_reusejp_2031_:
{
v_a_2022_ = v_tail_2026_;
v_a_2023_ = v___x_2032_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(lean_object* v_x_2036_, lean_object* v_x_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
if (lean_obj_tag(v_x_2036_) == 0)
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2041_ = l_List_reverse___redArg(v_x_2037_);
v___x_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2041_);
lean_ctor_set(v___x_2042_, 1, v___y_2039_);
v___x_2043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2042_);
return v___x_2043_;
}
else
{
lean_object* v_head_2044_; lean_object* v_tail_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2065_; 
v_head_2044_ = lean_ctor_get(v_x_2036_, 0);
v_tail_2045_ = lean_ctor_get(v_x_2036_, 1);
v_isSharedCheck_2065_ = !lean_is_exclusive(v_x_2036_);
if (v_isSharedCheck_2065_ == 0)
{
v___x_2047_ = v_x_2036_;
v_isShared_2048_ = v_isSharedCheck_2065_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_tail_2045_);
lean_inc(v_head_2044_);
lean_dec(v_x_2036_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2065_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___x_2049_; 
v___x_2049_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_head_2044_, v___y_2038_, v___y_2039_);
if (lean_obj_tag(v___x_2049_) == 0)
{
lean_object* v_a_2050_; lean_object* v_fst_2051_; lean_object* v_snd_2052_; lean_object* v___x_2054_; 
v_a_2050_ = lean_ctor_get(v___x_2049_, 0);
lean_inc(v_a_2050_);
lean_dec_ref_known(v___x_2049_, 1);
v_fst_2051_ = lean_ctor_get(v_a_2050_, 0);
lean_inc(v_fst_2051_);
v_snd_2052_ = lean_ctor_get(v_a_2050_, 1);
lean_inc(v_snd_2052_);
lean_dec(v_a_2050_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 1, v_x_2037_);
lean_ctor_set(v___x_2047_, 0, v_fst_2051_);
v___x_2054_ = v___x_2047_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_fst_2051_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v_x_2037_);
v___x_2054_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
v_x_2036_ = v_tail_2045_;
v_x_2037_ = v___x_2054_;
v___y_2039_ = v_snd_2052_;
goto _start;
}
}
else
{
lean_object* v_a_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2064_; 
lean_del_object(v___x_2047_);
lean_dec(v_tail_2045_);
lean_dec(v_x_2037_);
v_a_2057_ = lean_ctor_get(v___x_2049_, 0);
v_isSharedCheck_2064_ = !lean_is_exclusive(v___x_2049_);
if (v_isSharedCheck_2064_ == 0)
{
v___x_2059_ = v___x_2049_;
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_a_2057_);
lean_dec(v___x_2049_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2062_; 
if (v_isShared_2060_ == 0)
{
v___x_2062_ = v___x_2059_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_a_2057_);
v___x_2062_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
return v___x_2062_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2___boxed(lean_object* v_x_2066_, lean_object* v_x_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_){
_start:
{
lean_object* v_res_2071_; 
v_res_2071_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_x_2066_, v_x_2067_, v___y_2068_, v___y_2069_);
lean_dec_ref(v___y_2068_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(lean_object* v_x_2072_, lean_object* v_x_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
if (lean_obj_tag(v_x_2072_) == 0)
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2077_ = l_List_reverse___redArg(v_x_2073_);
v___x_2078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2077_);
lean_ctor_set(v___x_2078_, 1, v___y_2075_);
v___x_2079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2079_, 0, v___x_2078_);
return v___x_2079_;
}
else
{
lean_object* v_head_2080_; lean_object* v_tail_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2101_; 
v_head_2080_ = lean_ctor_get(v_x_2072_, 0);
v_tail_2081_ = lean_ctor_get(v_x_2072_, 1);
v_isSharedCheck_2101_ = !lean_is_exclusive(v_x_2072_);
if (v_isSharedCheck_2101_ == 0)
{
v___x_2083_ = v_x_2072_;
v_isShared_2084_ = v_isSharedCheck_2101_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_tail_2081_);
lean_inc(v_head_2080_);
lean_dec(v_x_2072_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2101_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v___x_2085_; 
v___x_2085_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_head_2080_, v___y_2074_, v___y_2075_);
if (lean_obj_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; lean_object* v_fst_2087_; lean_object* v_snd_2088_; lean_object* v___x_2090_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_a_2086_);
lean_dec_ref_known(v___x_2085_, 1);
v_fst_2087_ = lean_ctor_get(v_a_2086_, 0);
lean_inc(v_fst_2087_);
v_snd_2088_ = lean_ctor_get(v_a_2086_, 1);
lean_inc(v_snd_2088_);
lean_dec(v_a_2086_);
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 1, v_x_2073_);
lean_ctor_set(v___x_2083_, 0, v_fst_2087_);
v___x_2090_ = v___x_2083_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_fst_2087_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_x_2073_);
v___x_2090_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
v_x_2072_ = v_tail_2081_;
v_x_2073_ = v___x_2090_;
v___y_2075_ = v_snd_2088_;
goto _start;
}
}
else
{
lean_object* v_a_2093_; lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2100_; 
lean_del_object(v___x_2083_);
lean_dec(v_tail_2081_);
lean_dec(v_x_2073_);
v_a_2093_ = lean_ctor_get(v___x_2085_, 0);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2085_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2095_ = v___x_2085_;
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
else
{
lean_inc(v_a_2093_);
lean_dec(v___x_2085_);
v___x_2095_ = lean_box(0);
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
v_resetjp_2094_:
{
lean_object* v___x_2098_; 
if (v_isShared_2096_ == 0)
{
v___x_2098_ = v___x_2095_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v_a_2093_);
v___x_2098_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
return v___x_2098_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0___boxed(lean_object* v_x_2102_, lean_object* v_x_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_x_2102_, v_x_2103_, v___y_2104_, v___y_2105_);
lean_dec_ref(v___y_2104_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams(lean_object* v_uparams_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_){
_start:
{
lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2112_ = lean_box(0);
lean_inc(v_uparams_2108_);
v___x_2113_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_2108_, v___x_2112_, v_a_2109_, v_a_2110_);
if (lean_obj_tag(v___x_2113_) == 0)
{
lean_object* v_a_2114_; lean_object* v_fst_2115_; lean_object* v_snd_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
v_a_2114_ = lean_ctor_get(v___x_2113_, 0);
lean_inc(v_a_2114_);
lean_dec_ref_known(v___x_2113_, 1);
v_fst_2115_ = lean_ctor_get(v_a_2114_, 0);
lean_inc(v_fst_2115_);
v_snd_2116_ = lean_ctor_get(v_a_2114_, 1);
lean_inc(v_snd_2116_);
lean_dec(v_a_2114_);
v___x_2117_ = l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(v_uparams_2108_, v___x_2112_);
v___x_2118_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v___x_2117_, v___x_2112_, v_a_2109_, v_snd_2116_);
if (lean_obj_tag(v___x_2118_) == 0)
{
lean_object* v_a_2119_; lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2135_; 
v_a_2119_ = lean_ctor_get(v___x_2118_, 0);
v_isSharedCheck_2135_ = !lean_is_exclusive(v___x_2118_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2121_ = v___x_2118_;
v_isShared_2122_ = v_isSharedCheck_2135_;
goto v_resetjp_2120_;
}
else
{
lean_inc(v_a_2119_);
lean_dec(v___x_2118_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2135_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v_snd_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2133_; 
v_snd_2123_ = lean_ctor_get(v_a_2119_, 1);
v_isSharedCheck_2133_ = !lean_is_exclusive(v_a_2119_);
if (v_isSharedCheck_2133_ == 0)
{
lean_object* v_unused_2134_; 
v_unused_2134_ = lean_ctor_get(v_a_2119_, 0);
lean_dec(v_unused_2134_);
v___x_2125_ = v_a_2119_;
v_isShared_2126_ = v_isSharedCheck_2133_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_snd_2123_);
lean_dec(v_a_2119_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2133_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2128_; 
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v_fst_2115_);
v___x_2128_ = v___x_2125_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v_fst_2115_);
lean_ctor_set(v_reuseFailAlloc_2132_, 1, v_snd_2123_);
v___x_2128_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
lean_object* v___x_2130_; 
if (v_isShared_2122_ == 0)
{
lean_ctor_set(v___x_2121_, 0, v___x_2128_);
v___x_2130_ = v___x_2121_;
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
}
}
else
{
lean_dec(v_fst_2115_);
return v___x_2118_;
}
}
else
{
lean_dec(v_uparams_2108_);
return v___x_2113_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams___boxed(lean_object* v_uparams_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_uparams_2136_, v_a_2137_, v_a_2138_);
lean_dec_ref(v_a_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames(lean_object* v_uparams_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_){
_start:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2145_ = lean_box(0);
v___x_2146_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_2141_, v___x_2145_, v_a_2142_, v_a_2143_);
return v___x_2146_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames___boxed(lean_object* v_uparams_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_){
_start:
{
lean_object* v_res_2151_; 
v_res_2151_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_uparams_2147_, v_a_2148_, v_a_2149_);
lean_dec_ref(v_a_2148_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(lean_object* v_msg_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v___x_2156_; lean_object* v___f_2157_; lean_object* v___f_2158_; lean_object* v___f_2159_; lean_object* v___f_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___f_2169_; lean_object* v___x_11470__overap_2170_; lean_object* v___x_2171_; 
v___x_2156_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2157_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2157_, 0, v___x_2156_);
v___f_2158_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2158_, 0, v___x_2156_);
v___f_2159_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2159_, 0, v___x_2156_);
v___f_2160_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2160_, 0, v___x_2156_);
v___x_2161_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2161_, 0, lean_box(0));
lean_closure_set(v___x_2161_, 1, lean_box(0));
lean_closure_set(v___x_2161_, 2, v___x_2156_);
v___x_2162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2162_, 0, v___x_2161_);
lean_ctor_set(v___x_2162_, 1, v___f_2157_);
v___x_2163_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2163_, 0, lean_box(0));
lean_closure_set(v___x_2163_, 1, lean_box(0));
lean_closure_set(v___x_2163_, 2, v___x_2156_);
v___x_2164_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2164_, 0, v___x_2162_);
lean_ctor_set(v___x_2164_, 1, v___x_2163_);
lean_ctor_set(v___x_2164_, 2, v___f_2158_);
lean_ctor_set(v___x_2164_, 3, v___f_2159_);
lean_ctor_set(v___x_2164_, 4, v___f_2160_);
v___x_2165_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2165_, 0, lean_box(0));
lean_closure_set(v___x_2165_, 1, lean_box(0));
lean_closure_set(v___x_2165_, 2, v___x_2156_);
v___x_2166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2166_, 0, v___x_2164_);
lean_ctor_set(v___x_2166_, 1, v___x_2165_);
v___x_2167_ = l_Lean_instInhabitedExpr;
v___x_2168_ = l_instInhabitedOfMonad___redArg(v___x_2166_, v___x_2167_);
v___f_2169_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2169_, 0, v___x_2168_);
v___x_11470__overap_2170_ = lean_panic_fn_borrowed(v___f_2169_, v_msg_2152_);
lean_dec_ref(v___f_2169_);
lean_inc_ref(v___y_2153_);
v___x_2171_ = lean_apply_3(v___x_11470__overap_2170_, v___y_2153_, v___y_2154_, lean_box(0));
return v___x_2171_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2___boxed(lean_object* v_msg_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
lean_object* v_res_2176_; 
v_res_2176_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v_msg_2172_, v___y_2173_, v___y_2174_);
lean_dec_ref(v___y_2173_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(lean_object* v_a_2177_, lean_object* v_b_2178_, lean_object* v_x_2179_){
_start:
{
if (lean_obj_tag(v_x_2179_) == 0)
{
lean_dec(v_b_2178_);
lean_dec_ref(v_a_2177_);
return v_x_2179_;
}
else
{
lean_object* v_key_2180_; lean_object* v_value_2181_; lean_object* v_tail_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2194_; 
v_key_2180_ = lean_ctor_get(v_x_2179_, 0);
v_value_2181_ = lean_ctor_get(v_x_2179_, 1);
v_tail_2182_ = lean_ctor_get(v_x_2179_, 2);
v_isSharedCheck_2194_ = !lean_is_exclusive(v_x_2179_);
if (v_isSharedCheck_2194_ == 0)
{
v___x_2184_ = v_x_2179_;
v_isShared_2185_ = v_isSharedCheck_2194_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_tail_2182_);
lean_inc(v_value_2181_);
lean_inc(v_key_2180_);
lean_dec(v_x_2179_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2194_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
uint8_t v___x_2186_; 
v___x_2186_ = lean_expr_equal(v_key_2180_, v_a_2177_);
if (v___x_2186_ == 0)
{
lean_object* v___x_2187_; lean_object* v___x_2189_; 
v___x_2187_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2177_, v_b_2178_, v_tail_2182_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 2, v___x_2187_);
v___x_2189_ = v___x_2184_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v_key_2180_);
lean_ctor_set(v_reuseFailAlloc_2190_, 1, v_value_2181_);
lean_ctor_set(v_reuseFailAlloc_2190_, 2, v___x_2187_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
return v___x_2189_;
}
}
else
{
lean_object* v___x_2192_; 
lean_dec(v_value_2181_);
lean_dec(v_key_2180_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 1, v_b_2178_);
lean_ctor_set(v___x_2184_, 0, v_a_2177_);
v___x_2192_ = v___x_2184_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v_a_2177_);
lean_ctor_set(v_reuseFailAlloc_2193_, 1, v_b_2178_);
lean_ctor_set(v_reuseFailAlloc_2193_, 2, v_tail_2182_);
v___x_2192_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
return v___x_2192_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_2195_, lean_object* v_x_2196_){
_start:
{
if (lean_obj_tag(v_x_2196_) == 0)
{
return v_x_2195_;
}
else
{
lean_object* v_key_2197_; lean_object* v_value_2198_; lean_object* v_tail_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2222_; 
v_key_2197_ = lean_ctor_get(v_x_2196_, 0);
v_value_2198_ = lean_ctor_get(v_x_2196_, 1);
v_tail_2199_ = lean_ctor_get(v_x_2196_, 2);
v_isSharedCheck_2222_ = !lean_is_exclusive(v_x_2196_);
if (v_isSharedCheck_2222_ == 0)
{
v___x_2201_ = v_x_2196_;
v_isShared_2202_ = v_isSharedCheck_2222_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_tail_2199_);
lean_inc(v_value_2198_);
lean_inc(v_key_2197_);
lean_dec(v_x_2196_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2222_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
lean_object* v___x_2203_; uint64_t v___x_2204_; uint64_t v___x_2205_; uint64_t v___x_2206_; uint64_t v_fold_2207_; uint64_t v___x_2208_; uint64_t v___x_2209_; uint64_t v___x_2210_; size_t v___x_2211_; size_t v___x_2212_; size_t v___x_2213_; size_t v___x_2214_; size_t v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2218_; 
v___x_2203_ = lean_array_get_size(v_x_2195_);
v___x_2204_ = l_Lean_Expr_hash(v_key_2197_);
v___x_2205_ = 32ULL;
v___x_2206_ = lean_uint64_shift_right(v___x_2204_, v___x_2205_);
v_fold_2207_ = lean_uint64_xor(v___x_2204_, v___x_2206_);
v___x_2208_ = 16ULL;
v___x_2209_ = lean_uint64_shift_right(v_fold_2207_, v___x_2208_);
v___x_2210_ = lean_uint64_xor(v_fold_2207_, v___x_2209_);
v___x_2211_ = lean_uint64_to_usize(v___x_2210_);
v___x_2212_ = lean_usize_of_nat(v___x_2203_);
v___x_2213_ = ((size_t)1ULL);
v___x_2214_ = lean_usize_sub(v___x_2212_, v___x_2213_);
v___x_2215_ = lean_usize_land(v___x_2211_, v___x_2214_);
v___x_2216_ = lean_array_uget_borrowed(v_x_2195_, v___x_2215_);
lean_inc(v___x_2216_);
if (v_isShared_2202_ == 0)
{
lean_ctor_set(v___x_2201_, 2, v___x_2216_);
v___x_2218_ = v___x_2201_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2221_; 
v_reuseFailAlloc_2221_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2221_, 0, v_key_2197_);
lean_ctor_set(v_reuseFailAlloc_2221_, 1, v_value_2198_);
lean_ctor_set(v_reuseFailAlloc_2221_, 2, v___x_2216_);
v___x_2218_ = v_reuseFailAlloc_2221_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_array_uset(v_x_2195_, v___x_2215_, v___x_2218_);
v_x_2195_ = v___x_2219_;
v_x_2196_ = v_tail_2199_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(lean_object* v_i_2223_, lean_object* v_source_2224_, lean_object* v_target_2225_){
_start:
{
lean_object* v___x_2226_; uint8_t v___x_2227_; 
v___x_2226_ = lean_array_get_size(v_source_2224_);
v___x_2227_ = lean_nat_dec_lt(v_i_2223_, v___x_2226_);
if (v___x_2227_ == 0)
{
lean_dec_ref(v_source_2224_);
lean_dec(v_i_2223_);
return v_target_2225_;
}
else
{
lean_object* v_es_2228_; lean_object* v___x_2229_; lean_object* v_source_2230_; lean_object* v_target_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; 
v_es_2228_ = lean_array_fget(v_source_2224_, v_i_2223_);
v___x_2229_ = lean_box(0);
v_source_2230_ = lean_array_fset(v_source_2224_, v_i_2223_, v___x_2229_);
v_target_2231_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_target_2225_, v_es_2228_);
v___x_2232_ = lean_unsigned_to_nat(1u);
v___x_2233_ = lean_nat_add(v_i_2223_, v___x_2232_);
lean_dec(v_i_2223_);
v_i_2223_ = v___x_2233_;
v_source_2224_ = v_source_2230_;
v_target_2225_ = v_target_2231_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(lean_object* v_data_2235_){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v_nbuckets_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2236_ = lean_array_get_size(v_data_2235_);
v___x_2237_ = lean_unsigned_to_nat(2u);
v_nbuckets_2238_ = lean_nat_mul(v___x_2236_, v___x_2237_);
v___x_2239_ = lean_unsigned_to_nat(0u);
v___x_2240_ = lean_box(0);
v___x_2241_ = lean_mk_array(v_nbuckets_2238_, v___x_2240_);
v___x_2242_ = lean_array_propagate_mark(v_data_2235_, v___x_2241_);
v___x_2243_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v___x_2239_, v_data_2235_, v___x_2242_);
return v___x_2243_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(lean_object* v_a_2244_, lean_object* v_x_2245_){
_start:
{
if (lean_obj_tag(v_x_2245_) == 0)
{
uint8_t v___x_2246_; 
v___x_2246_ = 0;
return v___x_2246_;
}
else
{
lean_object* v_key_2247_; lean_object* v_tail_2248_; uint8_t v___x_2249_; 
v_key_2247_ = lean_ctor_get(v_x_2245_, 0);
v_tail_2248_ = lean_ctor_get(v_x_2245_, 2);
v___x_2249_ = lean_expr_equal(v_key_2247_, v_a_2244_);
if (v___x_2249_ == 0)
{
v_x_2245_ = v_tail_2248_;
goto _start;
}
else
{
return v___x_2249_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg___boxed(lean_object* v_a_2251_, lean_object* v_x_2252_){
_start:
{
uint8_t v_res_2253_; lean_object* v_r_2254_; 
v_res_2253_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2251_, v_x_2252_);
lean_dec(v_x_2252_);
lean_dec_ref(v_a_2251_);
v_r_2254_ = lean_box(v_res_2253_);
return v_r_2254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(lean_object* v_m_2255_, lean_object* v_a_2256_, lean_object* v_b_2257_){
_start:
{
lean_object* v_size_2258_; lean_object* v_buckets_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2302_; 
v_size_2258_ = lean_ctor_get(v_m_2255_, 0);
v_buckets_2259_ = lean_ctor_get(v_m_2255_, 1);
v_isSharedCheck_2302_ = !lean_is_exclusive(v_m_2255_);
if (v_isSharedCheck_2302_ == 0)
{
v___x_2261_ = v_m_2255_;
v_isShared_2262_ = v_isSharedCheck_2302_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_buckets_2259_);
lean_inc(v_size_2258_);
lean_dec(v_m_2255_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2302_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v___x_2263_; uint64_t v___x_2264_; uint64_t v___x_2265_; uint64_t v___x_2266_; uint64_t v_fold_2267_; uint64_t v___x_2268_; uint64_t v___x_2269_; uint64_t v___x_2270_; size_t v___x_2271_; size_t v___x_2272_; size_t v___x_2273_; size_t v___x_2274_; size_t v___x_2275_; lean_object* v_bkt_2276_; uint8_t v___x_2277_; 
v___x_2263_ = lean_array_get_size(v_buckets_2259_);
v___x_2264_ = l_Lean_Expr_hash(v_a_2256_);
v___x_2265_ = 32ULL;
v___x_2266_ = lean_uint64_shift_right(v___x_2264_, v___x_2265_);
v_fold_2267_ = lean_uint64_xor(v___x_2264_, v___x_2266_);
v___x_2268_ = 16ULL;
v___x_2269_ = lean_uint64_shift_right(v_fold_2267_, v___x_2268_);
v___x_2270_ = lean_uint64_xor(v_fold_2267_, v___x_2269_);
v___x_2271_ = lean_uint64_to_usize(v___x_2270_);
v___x_2272_ = lean_usize_of_nat(v___x_2263_);
v___x_2273_ = ((size_t)1ULL);
v___x_2274_ = lean_usize_sub(v___x_2272_, v___x_2273_);
v___x_2275_ = lean_usize_land(v___x_2271_, v___x_2274_);
v_bkt_2276_ = lean_array_uget_borrowed(v_buckets_2259_, v___x_2275_);
v___x_2277_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2256_, v_bkt_2276_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; lean_object* v_size_x27_2279_; lean_object* v___x_2280_; lean_object* v_buckets_x27_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
v___x_2278_ = lean_unsigned_to_nat(1u);
v_size_x27_2279_ = lean_nat_add(v_size_2258_, v___x_2278_);
lean_dec(v_size_2258_);
lean_inc(v_bkt_2276_);
v___x_2280_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2280_, 0, v_a_2256_);
lean_ctor_set(v___x_2280_, 1, v_b_2257_);
lean_ctor_set(v___x_2280_, 2, v_bkt_2276_);
v_buckets_x27_2281_ = lean_array_uset(v_buckets_2259_, v___x_2275_, v___x_2280_);
v___x_2282_ = lean_unsigned_to_nat(4u);
v___x_2283_ = lean_nat_mul(v_size_x27_2279_, v___x_2282_);
v___x_2284_ = lean_unsigned_to_nat(3u);
v___x_2285_ = lean_nat_div(v___x_2283_, v___x_2284_);
lean_dec(v___x_2283_);
v___x_2286_ = lean_array_get_size(v_buckets_x27_2281_);
v___x_2287_ = lean_nat_dec_le(v___x_2285_, v___x_2286_);
lean_dec(v___x_2285_);
if (v___x_2287_ == 0)
{
lean_object* v_val_2288_; lean_object* v___x_2290_; 
v_val_2288_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_buckets_x27_2281_);
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 1, v_val_2288_);
lean_ctor_set(v___x_2261_, 0, v_size_x27_2279_);
v___x_2290_ = v___x_2261_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_size_x27_2279_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v_val_2288_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
else
{
lean_object* v___x_2293_; 
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 1, v_buckets_x27_2281_);
lean_ctor_set(v___x_2261_, 0, v_size_x27_2279_);
v___x_2293_ = v___x_2261_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2294_; 
v_reuseFailAlloc_2294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2294_, 0, v_size_x27_2279_);
lean_ctor_set(v_reuseFailAlloc_2294_, 1, v_buckets_x27_2281_);
v___x_2293_ = v_reuseFailAlloc_2294_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
return v___x_2293_;
}
}
}
else
{
lean_object* v___x_2295_; lean_object* v_buckets_x27_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2300_; 
lean_inc(v_bkt_2276_);
v___x_2295_ = lean_box(0);
v_buckets_x27_2296_ = lean_array_uset(v_buckets_2259_, v___x_2275_, v___x_2295_);
v___x_2297_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2256_, v_b_2257_, v_bkt_2276_);
v___x_2298_ = lean_array_uset(v_buckets_x27_2296_, v___x_2275_, v___x_2297_);
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 1, v___x_2298_);
v___x_2300_ = v___x_2261_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v_size_2258_);
lean_ctor_set(v_reuseFailAlloc_2301_, 1, v___x_2298_);
v___x_2300_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
return v___x_2300_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(lean_object* v_a_2303_, lean_object* v_x_2304_){
_start:
{
if (lean_obj_tag(v_x_2304_) == 0)
{
lean_object* v___x_2305_; 
v___x_2305_ = lean_box(0);
return v___x_2305_;
}
else
{
lean_object* v_key_2306_; lean_object* v_value_2307_; lean_object* v_tail_2308_; uint8_t v___x_2309_; 
v_key_2306_ = lean_ctor_get(v_x_2304_, 0);
v_value_2307_ = lean_ctor_get(v_x_2304_, 1);
v_tail_2308_ = lean_ctor_get(v_x_2304_, 2);
v___x_2309_ = lean_expr_equal(v_key_2306_, v_a_2303_);
if (v___x_2309_ == 0)
{
v_x_2304_ = v_tail_2308_;
goto _start;
}
else
{
lean_object* v___x_2311_; 
lean_inc(v_value_2307_);
v___x_2311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2311_, 0, v_value_2307_);
return v___x_2311_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg___boxed(lean_object* v_a_2312_, lean_object* v_x_2313_){
_start:
{
lean_object* v_res_2314_; 
v_res_2314_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2312_, v_x_2313_);
lean_dec(v_x_2313_);
lean_dec_ref(v_a_2312_);
return v_res_2314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(lean_object* v_m_2315_, lean_object* v_a_2316_){
_start:
{
lean_object* v_buckets_2317_; lean_object* v___x_2318_; uint64_t v___x_2319_; uint64_t v___x_2320_; uint64_t v___x_2321_; uint64_t v_fold_2322_; uint64_t v___x_2323_; uint64_t v___x_2324_; uint64_t v___x_2325_; size_t v___x_2326_; size_t v___x_2327_; size_t v___x_2328_; size_t v___x_2329_; size_t v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v_buckets_2317_ = lean_ctor_get(v_m_2315_, 1);
v___x_2318_ = lean_array_get_size(v_buckets_2317_);
v___x_2319_ = l_Lean_Expr_hash(v_a_2316_);
v___x_2320_ = 32ULL;
v___x_2321_ = lean_uint64_shift_right(v___x_2319_, v___x_2320_);
v_fold_2322_ = lean_uint64_xor(v___x_2319_, v___x_2321_);
v___x_2323_ = 16ULL;
v___x_2324_ = lean_uint64_shift_right(v_fold_2322_, v___x_2323_);
v___x_2325_ = lean_uint64_xor(v_fold_2322_, v___x_2324_);
v___x_2326_ = lean_uint64_to_usize(v___x_2325_);
v___x_2327_ = lean_usize_of_nat(v___x_2318_);
v___x_2328_ = ((size_t)1ULL);
v___x_2329_ = lean_usize_sub(v___x_2327_, v___x_2328_);
v___x_2330_ = lean_usize_land(v___x_2326_, v___x_2329_);
v___x_2331_ = lean_array_uget_borrowed(v_buckets_2317_, v___x_2330_);
v___x_2332_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2316_, v___x_2331_);
return v___x_2332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg___boxed(lean_object* v_m_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2333_, v_a_2334_);
lean_dec_ref(v_a_2334_);
lean_dec_ref(v_m_2333_);
return v_res_2335_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1(void){
_start:
{
lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; 
v___x_2337_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_2338_ = lean_unsigned_to_nat(26u);
v___x_2339_ = lean_unsigned_to_nat(181u);
v___x_2340_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__0));
v___x_2341_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2342_ = l_mkPanicMessageWithDecl(v___x_2341_, v___x_2340_, v___x_2339_, v___x_2338_, v___x_2337_);
return v___x_2342_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData(lean_object* v_e_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_){
_start:
{
lean_object* v_e_x27_2348_; lean_object* v_visitedNames_2349_; lean_object* v_visitedLevels_2350_; lean_object* v_visitedExprs_2351_; lean_object* v_visitedConstants_2352_; lean_object* v_noMDataExprs_2353_; uint8_t v_exportMData_2354_; uint8_t v_exportUnsafe_2355_; uint8_t v_ignoreMissing_2356_; lean_object* v_recursorMap_2357_; lean_object* v_e_x27_2363_; lean_object* v___y_2364_; lean_object* v_visitedNames_2374_; lean_object* v_visitedLevels_2375_; lean_object* v_visitedExprs_2376_; lean_object* v_visitedConstants_2377_; lean_object* v_noMDataExprs_2378_; uint8_t v_exportMData_2379_; uint8_t v_exportUnsafe_2380_; uint8_t v_ignoreMissing_2381_; lean_object* v_recursorMap_2382_; lean_object* v___x_2383_; 
v_visitedNames_2374_ = lean_ctor_get(v_a_2345_, 0);
v_visitedLevels_2375_ = lean_ctor_get(v_a_2345_, 1);
v_visitedExprs_2376_ = lean_ctor_get(v_a_2345_, 2);
v_visitedConstants_2377_ = lean_ctor_get(v_a_2345_, 3);
v_noMDataExprs_2378_ = lean_ctor_get(v_a_2345_, 4);
v_exportMData_2379_ = lean_ctor_get_uint8(v_a_2345_, sizeof(void*)*6);
v_exportUnsafe_2380_ = lean_ctor_get_uint8(v_a_2345_, sizeof(void*)*6 + 1);
v_ignoreMissing_2381_ = lean_ctor_get_uint8(v_a_2345_, sizeof(void*)*6 + 2);
v_recursorMap_2382_ = lean_ctor_get(v_a_2345_, 5);
v___x_2383_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_noMDataExprs_2378_, v_e_2343_);
if (lean_obj_tag(v___x_2383_) == 1)
{
lean_object* v_val_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2392_; 
lean_dec_ref(v_e_2343_);
v_val_2384_ = lean_ctor_get(v___x_2383_, 0);
v_isSharedCheck_2392_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2392_ == 0)
{
v___x_2386_ = v___x_2383_;
v_isShared_2387_ = v_isSharedCheck_2392_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_val_2384_);
lean_dec(v___x_2383_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2392_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2388_; lean_object* v___x_2390_; 
v___x_2388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2388_, 0, v_val_2384_);
lean_ctor_set(v___x_2388_, 1, v_a_2345_);
if (v_isShared_2387_ == 0)
{
lean_ctor_set_tag(v___x_2386_, 0);
lean_ctor_set(v___x_2386_, 0, v___x_2388_);
v___x_2390_ = v___x_2386_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2388_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
return v___x_2390_;
}
}
}
else
{
lean_dec(v___x_2383_);
switch(lean_obj_tag(v_e_2343_))
{
case 1:
{
lean_object* v___x_2393_; lean_object* v___x_2394_; 
v___x_2393_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
v___x_2394_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2393_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2394_) == 0)
{
lean_object* v_a_2395_; lean_object* v_fst_2396_; lean_object* v_snd_2397_; 
v_a_2395_ = lean_ctor_get(v___x_2394_, 0);
lean_inc(v_a_2395_);
lean_dec_ref_known(v___x_2394_, 1);
v_fst_2396_ = lean_ctor_get(v_a_2395_, 0);
lean_inc(v_fst_2396_);
v_snd_2397_ = lean_ctor_get(v_a_2395_, 1);
lean_inc(v_snd_2397_);
lean_dec(v_a_2395_);
v_e_x27_2363_ = v_fst_2396_;
v___y_2364_ = v_snd_2397_;
goto v___jp_2362_;
}
else
{
lean_dec_ref_known(v_e_2343_, 1);
return v___x_2394_;
}
}
case 2:
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2398_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
v___x_2399_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2398_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2399_) == 0)
{
lean_object* v_a_2400_; lean_object* v_fst_2401_; lean_object* v_snd_2402_; 
v_a_2400_ = lean_ctor_get(v___x_2399_, 0);
lean_inc(v_a_2400_);
lean_dec_ref_known(v___x_2399_, 1);
v_fst_2401_ = lean_ctor_get(v_a_2400_, 0);
lean_inc(v_fst_2401_);
v_snd_2402_ = lean_ctor_get(v_a_2400_, 1);
lean_inc(v_snd_2402_);
lean_dec(v_a_2400_);
v_e_x27_2363_ = v_fst_2401_;
v___y_2364_ = v_snd_2402_;
goto v___jp_2362_;
}
else
{
lean_dec_ref_known(v_e_2343_, 1);
return v___x_2399_;
}
}
case 5:
{
lean_object* v_fn_2403_; lean_object* v_arg_2404_; lean_object* v___x_2405_; 
v_fn_2403_ = lean_ctor_get(v_e_2343_, 0);
v_arg_2404_ = lean_ctor_get(v_e_2343_, 1);
lean_inc_ref(v_fn_2403_);
v___x_2405_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_fn_2403_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2405_) == 0)
{
lean_object* v_a_2406_; lean_object* v_fst_2407_; lean_object* v_snd_2408_; lean_object* v___x_2409_; 
v_a_2406_ = lean_ctor_get(v___x_2405_, 0);
lean_inc(v_a_2406_);
lean_dec_ref_known(v___x_2405_, 1);
v_fst_2407_ = lean_ctor_get(v_a_2406_, 0);
lean_inc(v_fst_2407_);
v_snd_2408_ = lean_ctor_get(v_a_2406_, 1);
lean_inc(v_snd_2408_);
lean_dec(v_a_2406_);
lean_inc_ref(v_arg_2404_);
v___x_2409_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_arg_2404_, v_a_2344_, v_snd_2408_);
if (lean_obj_tag(v___x_2409_) == 0)
{
lean_object* v_a_2410_; lean_object* v_fst_2411_; lean_object* v_snd_2412_; size_t v___x_2413_; size_t v___x_2414_; uint8_t v___x_2415_; 
v_a_2410_ = lean_ctor_get(v___x_2409_, 0);
lean_inc(v_a_2410_);
lean_dec_ref_known(v___x_2409_, 1);
v_fst_2411_ = lean_ctor_get(v_a_2410_, 0);
lean_inc(v_fst_2411_);
v_snd_2412_ = lean_ctor_get(v_a_2410_, 1);
lean_inc(v_snd_2412_);
lean_dec(v_a_2410_);
v___x_2413_ = lean_ptr_addr(v_fn_2403_);
v___x_2414_ = lean_ptr_addr(v_fst_2407_);
v___x_2415_ = lean_usize_dec_eq(v___x_2413_, v___x_2414_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; 
v___x_2416_ = l_Lean_Expr_app___override(v_fst_2407_, v_fst_2411_);
v_e_x27_2363_ = v___x_2416_;
v___y_2364_ = v_snd_2412_;
goto v___jp_2362_;
}
else
{
size_t v___x_2417_; size_t v___x_2418_; uint8_t v___x_2419_; 
v___x_2417_ = lean_ptr_addr(v_arg_2404_);
v___x_2418_ = lean_ptr_addr(v_fst_2411_);
v___x_2419_ = lean_usize_dec_eq(v___x_2417_, v___x_2418_);
if (v___x_2419_ == 0)
{
lean_object* v___x_2420_; 
v___x_2420_ = l_Lean_Expr_app___override(v_fst_2407_, v_fst_2411_);
v_e_x27_2363_ = v___x_2420_;
v___y_2364_ = v_snd_2412_;
goto v___jp_2362_;
}
else
{
lean_dec(v_fst_2411_);
lean_dec(v_fst_2407_);
lean_inc_ref(v_e_2343_);
v_e_x27_2363_ = v_e_2343_;
v___y_2364_ = v_snd_2412_;
goto v___jp_2362_;
}
}
}
else
{
lean_dec(v_fst_2407_);
lean_dec_ref_known(v_e_2343_, 2);
return v___x_2409_;
}
}
else
{
lean_dec_ref_known(v_e_2343_, 2);
return v___x_2405_;
}
}
case 6:
{
lean_object* v_binderName_2421_; lean_object* v_binderType_2422_; lean_object* v_body_2423_; uint8_t v_binderInfo_2424_; lean_object* v___x_2425_; 
v_binderName_2421_ = lean_ctor_get(v_e_2343_, 0);
v_binderType_2422_ = lean_ctor_get(v_e_2343_, 1);
v_body_2423_ = lean_ctor_get(v_e_2343_, 2);
v_binderInfo_2424_ = lean_ctor_get_uint8(v_e_2343_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2422_);
v___x_2425_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2422_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2425_) == 0)
{
lean_object* v_a_2426_; lean_object* v_fst_2427_; lean_object* v_snd_2428_; lean_object* v___x_2429_; 
v_a_2426_ = lean_ctor_get(v___x_2425_, 0);
lean_inc(v_a_2426_);
lean_dec_ref_known(v___x_2425_, 1);
v_fst_2427_ = lean_ctor_get(v_a_2426_, 0);
lean_inc(v_fst_2427_);
v_snd_2428_ = lean_ctor_get(v_a_2426_, 1);
lean_inc(v_snd_2428_);
lean_dec(v_a_2426_);
lean_inc_ref(v_body_2423_);
v___x_2429_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2423_, v_a_2344_, v_snd_2428_);
if (lean_obj_tag(v___x_2429_) == 0)
{
lean_object* v_a_2430_; lean_object* v_fst_2431_; lean_object* v_snd_2432_; size_t v___x_2433_; size_t v___x_2434_; uint8_t v___x_2435_; 
v_a_2430_ = lean_ctor_get(v___x_2429_, 0);
lean_inc(v_a_2430_);
lean_dec_ref_known(v___x_2429_, 1);
v_fst_2431_ = lean_ctor_get(v_a_2430_, 0);
lean_inc(v_fst_2431_);
v_snd_2432_ = lean_ctor_get(v_a_2430_, 1);
lean_inc(v_snd_2432_);
lean_dec(v_a_2430_);
v___x_2433_ = lean_ptr_addr(v_binderType_2422_);
v___x_2434_ = lean_ptr_addr(v_fst_2427_);
v___x_2435_ = lean_usize_dec_eq(v___x_2433_, v___x_2434_);
if (v___x_2435_ == 0)
{
lean_object* v___x_2436_; 
lean_inc(v_binderName_2421_);
v___x_2436_ = l_Lean_Expr_lam___override(v_binderName_2421_, v_fst_2427_, v_fst_2431_, v_binderInfo_2424_);
v_e_x27_2363_ = v___x_2436_;
v___y_2364_ = v_snd_2432_;
goto v___jp_2362_;
}
else
{
size_t v___x_2437_; size_t v___x_2438_; uint8_t v___x_2439_; 
v___x_2437_ = lean_ptr_addr(v_body_2423_);
v___x_2438_ = lean_ptr_addr(v_fst_2431_);
v___x_2439_ = lean_usize_dec_eq(v___x_2437_, v___x_2438_);
if (v___x_2439_ == 0)
{
lean_object* v___x_2440_; 
lean_inc(v_binderName_2421_);
v___x_2440_ = l_Lean_Expr_lam___override(v_binderName_2421_, v_fst_2427_, v_fst_2431_, v_binderInfo_2424_);
v_e_x27_2363_ = v___x_2440_;
v___y_2364_ = v_snd_2432_;
goto v___jp_2362_;
}
else
{
uint8_t v___x_2441_; 
v___x_2441_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2424_, v_binderInfo_2424_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; 
lean_inc(v_binderName_2421_);
v___x_2442_ = l_Lean_Expr_lam___override(v_binderName_2421_, v_fst_2427_, v_fst_2431_, v_binderInfo_2424_);
v_e_x27_2363_ = v___x_2442_;
v___y_2364_ = v_snd_2432_;
goto v___jp_2362_;
}
else
{
lean_dec(v_fst_2431_);
lean_dec(v_fst_2427_);
lean_inc_ref(v_e_2343_);
v_e_x27_2363_ = v_e_2343_;
v___y_2364_ = v_snd_2432_;
goto v___jp_2362_;
}
}
}
}
else
{
lean_dec(v_fst_2427_);
lean_dec_ref_known(v_e_2343_, 3);
return v___x_2429_;
}
}
else
{
lean_dec_ref_known(v_e_2343_, 3);
return v___x_2425_;
}
}
case 7:
{
lean_object* v_binderName_2443_; lean_object* v_binderType_2444_; lean_object* v_body_2445_; uint8_t v_binderInfo_2446_; lean_object* v___x_2447_; 
v_binderName_2443_ = lean_ctor_get(v_e_2343_, 0);
v_binderType_2444_ = lean_ctor_get(v_e_2343_, 1);
v_body_2445_ = lean_ctor_get(v_e_2343_, 2);
v_binderInfo_2446_ = lean_ctor_get_uint8(v_e_2343_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2444_);
v___x_2447_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2444_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2447_) == 0)
{
lean_object* v_a_2448_; lean_object* v_fst_2449_; lean_object* v_snd_2450_; lean_object* v___x_2451_; 
v_a_2448_ = lean_ctor_get(v___x_2447_, 0);
lean_inc(v_a_2448_);
lean_dec_ref_known(v___x_2447_, 1);
v_fst_2449_ = lean_ctor_get(v_a_2448_, 0);
lean_inc(v_fst_2449_);
v_snd_2450_ = lean_ctor_get(v_a_2448_, 1);
lean_inc(v_snd_2450_);
lean_dec(v_a_2448_);
lean_inc_ref(v_body_2445_);
v___x_2451_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2445_, v_a_2344_, v_snd_2450_);
if (lean_obj_tag(v___x_2451_) == 0)
{
lean_object* v_a_2452_; lean_object* v_fst_2453_; lean_object* v_snd_2454_; size_t v___x_2455_; size_t v___x_2456_; uint8_t v___x_2457_; 
v_a_2452_ = lean_ctor_get(v___x_2451_, 0);
lean_inc(v_a_2452_);
lean_dec_ref_known(v___x_2451_, 1);
v_fst_2453_ = lean_ctor_get(v_a_2452_, 0);
lean_inc(v_fst_2453_);
v_snd_2454_ = lean_ctor_get(v_a_2452_, 1);
lean_inc(v_snd_2454_);
lean_dec(v_a_2452_);
v___x_2455_ = lean_ptr_addr(v_binderType_2444_);
v___x_2456_ = lean_ptr_addr(v_fst_2449_);
v___x_2457_ = lean_usize_dec_eq(v___x_2455_, v___x_2456_);
if (v___x_2457_ == 0)
{
lean_object* v___x_2458_; 
lean_inc(v_binderName_2443_);
v___x_2458_ = l_Lean_Expr_forallE___override(v_binderName_2443_, v_fst_2449_, v_fst_2453_, v_binderInfo_2446_);
v_e_x27_2363_ = v___x_2458_;
v___y_2364_ = v_snd_2454_;
goto v___jp_2362_;
}
else
{
size_t v___x_2459_; size_t v___x_2460_; uint8_t v___x_2461_; 
v___x_2459_ = lean_ptr_addr(v_body_2445_);
v___x_2460_ = lean_ptr_addr(v_fst_2453_);
v___x_2461_ = lean_usize_dec_eq(v___x_2459_, v___x_2460_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; 
lean_inc(v_binderName_2443_);
v___x_2462_ = l_Lean_Expr_forallE___override(v_binderName_2443_, v_fst_2449_, v_fst_2453_, v_binderInfo_2446_);
v_e_x27_2363_ = v___x_2462_;
v___y_2364_ = v_snd_2454_;
goto v___jp_2362_;
}
else
{
uint8_t v___x_2463_; 
v___x_2463_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2446_, v_binderInfo_2446_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; 
lean_inc(v_binderName_2443_);
v___x_2464_ = l_Lean_Expr_forallE___override(v_binderName_2443_, v_fst_2449_, v_fst_2453_, v_binderInfo_2446_);
v_e_x27_2363_ = v___x_2464_;
v___y_2364_ = v_snd_2454_;
goto v___jp_2362_;
}
else
{
lean_dec(v_fst_2453_);
lean_dec(v_fst_2449_);
lean_inc_ref(v_e_2343_);
v_e_x27_2363_ = v_e_2343_;
v___y_2364_ = v_snd_2454_;
goto v___jp_2362_;
}
}
}
}
else
{
lean_dec(v_fst_2449_);
lean_dec_ref_known(v_e_2343_, 3);
return v___x_2451_;
}
}
else
{
lean_dec_ref_known(v_e_2343_, 3);
return v___x_2447_;
}
}
case 8:
{
lean_object* v_declName_2465_; lean_object* v_type_2466_; lean_object* v_value_2467_; lean_object* v_body_2468_; uint8_t v_nondep_2469_; lean_object* v___x_2470_; 
v_declName_2465_ = lean_ctor_get(v_e_2343_, 0);
v_type_2466_ = lean_ctor_get(v_e_2343_, 1);
v_value_2467_ = lean_ctor_get(v_e_2343_, 2);
v_body_2468_ = lean_ctor_get(v_e_2343_, 3);
v_nondep_2469_ = lean_ctor_get_uint8(v_e_2343_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2466_);
v___x_2470_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_type_2466_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2470_) == 0)
{
lean_object* v_a_2471_; lean_object* v_fst_2472_; lean_object* v_snd_2473_; lean_object* v___x_2474_; 
v_a_2471_ = lean_ctor_get(v___x_2470_, 0);
lean_inc(v_a_2471_);
lean_dec_ref_known(v___x_2470_, 1);
v_fst_2472_ = lean_ctor_get(v_a_2471_, 0);
lean_inc(v_fst_2472_);
v_snd_2473_ = lean_ctor_get(v_a_2471_, 1);
lean_inc(v_snd_2473_);
lean_dec(v_a_2471_);
lean_inc_ref(v_value_2467_);
v___x_2474_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_value_2467_, v_a_2344_, v_snd_2473_);
if (lean_obj_tag(v___x_2474_) == 0)
{
lean_object* v_a_2475_; lean_object* v_fst_2476_; lean_object* v_snd_2477_; lean_object* v___x_2478_; 
v_a_2475_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_a_2475_);
lean_dec_ref_known(v___x_2474_, 1);
v_fst_2476_ = lean_ctor_get(v_a_2475_, 0);
lean_inc(v_fst_2476_);
v_snd_2477_ = lean_ctor_get(v_a_2475_, 1);
lean_inc(v_snd_2477_);
lean_dec(v_a_2475_);
lean_inc_ref(v_body_2468_);
v___x_2478_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2468_, v_a_2344_, v_snd_2477_);
if (lean_obj_tag(v___x_2478_) == 0)
{
lean_object* v_a_2479_; lean_object* v_fst_2480_; lean_object* v_snd_2481_; size_t v___x_2482_; size_t v___x_2483_; uint8_t v___x_2484_; 
v_a_2479_ = lean_ctor_get(v___x_2478_, 0);
lean_inc(v_a_2479_);
lean_dec_ref_known(v___x_2478_, 1);
v_fst_2480_ = lean_ctor_get(v_a_2479_, 0);
lean_inc(v_fst_2480_);
v_snd_2481_ = lean_ctor_get(v_a_2479_, 1);
lean_inc(v_snd_2481_);
lean_dec(v_a_2479_);
v___x_2482_ = lean_ptr_addr(v_type_2466_);
v___x_2483_ = lean_ptr_addr(v_fst_2472_);
v___x_2484_ = lean_usize_dec_eq(v___x_2482_, v___x_2483_);
if (v___x_2484_ == 0)
{
lean_object* v___x_2485_; 
lean_inc(v_declName_2465_);
v___x_2485_ = l_Lean_Expr_letE___override(v_declName_2465_, v_fst_2472_, v_fst_2476_, v_fst_2480_, v_nondep_2469_);
v_e_x27_2363_ = v___x_2485_;
v___y_2364_ = v_snd_2481_;
goto v___jp_2362_;
}
else
{
size_t v___x_2486_; size_t v___x_2487_; uint8_t v___x_2488_; 
v___x_2486_ = lean_ptr_addr(v_value_2467_);
v___x_2487_ = lean_ptr_addr(v_fst_2476_);
v___x_2488_ = lean_usize_dec_eq(v___x_2486_, v___x_2487_);
if (v___x_2488_ == 0)
{
lean_object* v___x_2489_; 
lean_inc(v_declName_2465_);
v___x_2489_ = l_Lean_Expr_letE___override(v_declName_2465_, v_fst_2472_, v_fst_2476_, v_fst_2480_, v_nondep_2469_);
v_e_x27_2363_ = v___x_2489_;
v___y_2364_ = v_snd_2481_;
goto v___jp_2362_;
}
else
{
size_t v___x_2490_; size_t v___x_2491_; uint8_t v___x_2492_; 
v___x_2490_ = lean_ptr_addr(v_body_2468_);
v___x_2491_ = lean_ptr_addr(v_fst_2480_);
v___x_2492_ = lean_usize_dec_eq(v___x_2490_, v___x_2491_);
if (v___x_2492_ == 0)
{
lean_object* v___x_2493_; 
lean_inc(v_declName_2465_);
v___x_2493_ = l_Lean_Expr_letE___override(v_declName_2465_, v_fst_2472_, v_fst_2476_, v_fst_2480_, v_nondep_2469_);
v_e_x27_2363_ = v___x_2493_;
v___y_2364_ = v_snd_2481_;
goto v___jp_2362_;
}
else
{
lean_dec(v_fst_2480_);
lean_dec(v_fst_2476_);
lean_dec(v_fst_2472_);
lean_inc_ref(v_e_2343_);
v_e_x27_2363_ = v_e_2343_;
v___y_2364_ = v_snd_2481_;
goto v___jp_2362_;
}
}
}
}
else
{
lean_dec(v_fst_2476_);
lean_dec(v_fst_2472_);
lean_dec_ref_known(v_e_2343_, 4);
return v___x_2478_;
}
}
else
{
lean_dec(v_fst_2472_);
lean_dec_ref_known(v_e_2343_, 4);
return v___x_2474_;
}
}
else
{
lean_dec_ref_known(v_e_2343_, 4);
return v___x_2470_;
}
}
case 10:
{
lean_object* v_expr_2494_; lean_object* v___x_2495_; 
v_expr_2494_ = lean_ctor_get(v_e_2343_, 1);
lean_inc_ref(v_expr_2494_);
v___x_2495_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_expr_2494_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2495_) == 0)
{
lean_object* v_a_2496_; lean_object* v_fst_2497_; lean_object* v_snd_2498_; 
v_a_2496_ = lean_ctor_get(v___x_2495_, 0);
lean_inc(v_a_2496_);
lean_dec_ref_known(v___x_2495_, 1);
v_fst_2497_ = lean_ctor_get(v_a_2496_, 0);
lean_inc(v_fst_2497_);
v_snd_2498_ = lean_ctor_get(v_a_2496_, 1);
lean_inc(v_snd_2498_);
lean_dec(v_a_2496_);
v_e_x27_2363_ = v_fst_2497_;
v___y_2364_ = v_snd_2498_;
goto v___jp_2362_;
}
else
{
lean_dec_ref_known(v_e_2343_, 2);
return v___x_2495_;
}
}
case 11:
{
lean_object* v_typeName_2499_; lean_object* v_idx_2500_; lean_object* v_struct_2501_; lean_object* v___x_2502_; 
v_typeName_2499_ = lean_ctor_get(v_e_2343_, 0);
v_idx_2500_ = lean_ctor_get(v_e_2343_, 1);
v_struct_2501_ = lean_ctor_get(v_e_2343_, 2);
lean_inc_ref(v_struct_2501_);
v___x_2502_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_struct_2501_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2502_) == 0)
{
lean_object* v_a_2503_; lean_object* v_fst_2504_; lean_object* v_snd_2505_; size_t v___x_2506_; size_t v___x_2507_; uint8_t v___x_2508_; 
v_a_2503_ = lean_ctor_get(v___x_2502_, 0);
lean_inc(v_a_2503_);
lean_dec_ref_known(v___x_2502_, 1);
v_fst_2504_ = lean_ctor_get(v_a_2503_, 0);
lean_inc(v_fst_2504_);
v_snd_2505_ = lean_ctor_get(v_a_2503_, 1);
lean_inc(v_snd_2505_);
lean_dec(v_a_2503_);
v___x_2506_ = lean_ptr_addr(v_struct_2501_);
v___x_2507_ = lean_ptr_addr(v_fst_2504_);
v___x_2508_ = lean_usize_dec_eq(v___x_2506_, v___x_2507_);
if (v___x_2508_ == 0)
{
lean_object* v___x_2509_; 
lean_inc(v_idx_2500_);
lean_inc(v_typeName_2499_);
v___x_2509_ = l_Lean_Expr_proj___override(v_typeName_2499_, v_idx_2500_, v_fst_2504_);
v_e_x27_2363_ = v___x_2509_;
v___y_2364_ = v_snd_2505_;
goto v___jp_2362_;
}
else
{
lean_dec(v_fst_2504_);
lean_inc_ref(v_e_2343_);
v_e_x27_2363_ = v_e_2343_;
v___y_2364_ = v_snd_2505_;
goto v___jp_2362_;
}
}
else
{
lean_dec_ref_known(v_e_2343_, 3);
return v___x_2502_;
}
}
default: 
{
lean_inc(v_recursorMap_2382_);
lean_inc_ref(v_noMDataExprs_2378_);
lean_inc_ref(v_visitedConstants_2377_);
lean_inc_ref(v_visitedExprs_2376_);
lean_inc_ref(v_visitedLevels_2375_);
lean_inc_ref(v_visitedNames_2374_);
lean_dec_ref(v_a_2345_);
lean_inc_ref(v_e_2343_);
v_e_x27_2348_ = v_e_2343_;
v_visitedNames_2349_ = v_visitedNames_2374_;
v_visitedLevels_2350_ = v_visitedLevels_2375_;
v_visitedExprs_2351_ = v_visitedExprs_2376_;
v_visitedConstants_2352_ = v_visitedConstants_2377_;
v_noMDataExprs_2353_ = v_noMDataExprs_2378_;
v_exportMData_2354_ = v_exportMData_2379_;
v_exportUnsafe_2355_ = v_exportUnsafe_2380_;
v_ignoreMissing_2356_ = v_ignoreMissing_2381_;
v_recursorMap_2357_ = v_recursorMap_2382_;
goto v___jp_2347_;
}
}
}
v___jp_2347_:
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; 
lean_inc_ref(v_e_x27_2348_);
v___x_2358_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_noMDataExprs_2353_, v_e_2343_, v_e_x27_2348_);
v___x_2359_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2359_, 0, v_visitedNames_2349_);
lean_ctor_set(v___x_2359_, 1, v_visitedLevels_2350_);
lean_ctor_set(v___x_2359_, 2, v_visitedExprs_2351_);
lean_ctor_set(v___x_2359_, 3, v_visitedConstants_2352_);
lean_ctor_set(v___x_2359_, 4, v___x_2358_);
lean_ctor_set(v___x_2359_, 5, v_recursorMap_2357_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*6, v_exportMData_2354_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*6 + 1, v_exportUnsafe_2355_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*6 + 2, v_ignoreMissing_2356_);
v___x_2360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2360_, 0, v_e_x27_2348_);
lean_ctor_set(v___x_2360_, 1, v___x_2359_);
v___x_2361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2360_);
return v___x_2361_;
}
v___jp_2362_:
{
lean_object* v_visitedNames_2365_; lean_object* v_visitedLevels_2366_; lean_object* v_visitedExprs_2367_; lean_object* v_visitedConstants_2368_; lean_object* v_noMDataExprs_2369_; uint8_t v_exportMData_2370_; uint8_t v_exportUnsafe_2371_; uint8_t v_ignoreMissing_2372_; lean_object* v_recursorMap_2373_; 
v_visitedNames_2365_ = lean_ctor_get(v___y_2364_, 0);
lean_inc_ref(v_visitedNames_2365_);
v_visitedLevels_2366_ = lean_ctor_get(v___y_2364_, 1);
lean_inc_ref(v_visitedLevels_2366_);
v_visitedExprs_2367_ = lean_ctor_get(v___y_2364_, 2);
lean_inc_ref(v_visitedExprs_2367_);
v_visitedConstants_2368_ = lean_ctor_get(v___y_2364_, 3);
lean_inc_ref(v_visitedConstants_2368_);
v_noMDataExprs_2369_ = lean_ctor_get(v___y_2364_, 4);
lean_inc_ref(v_noMDataExprs_2369_);
v_exportMData_2370_ = lean_ctor_get_uint8(v___y_2364_, sizeof(void*)*6);
v_exportUnsafe_2371_ = lean_ctor_get_uint8(v___y_2364_, sizeof(void*)*6 + 1);
v_ignoreMissing_2372_ = lean_ctor_get_uint8(v___y_2364_, sizeof(void*)*6 + 2);
v_recursorMap_2373_ = lean_ctor_get(v___y_2364_, 5);
lean_inc(v_recursorMap_2373_);
lean_dec_ref(v___y_2364_);
v_e_x27_2348_ = v_e_x27_2363_;
v_visitedNames_2349_ = v_visitedNames_2365_;
v_visitedLevels_2350_ = v_visitedLevels_2366_;
v_visitedExprs_2351_ = v_visitedExprs_2367_;
v_visitedConstants_2352_ = v_visitedConstants_2368_;
v_noMDataExprs_2353_ = v_noMDataExprs_2369_;
v_exportMData_2354_ = v_exportMData_2370_;
v_exportUnsafe_2355_ = v_exportUnsafe_2371_;
v_ignoreMissing_2356_ = v_ignoreMissing_2372_;
v_recursorMap_2357_ = v_recursorMap_2373_;
goto v___jp_2347_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData___boxed(lean_object* v_e_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_2510_, v_a_2511_, v_a_2512_);
lean_dec_ref(v_a_2511_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0(lean_object* v_00_u03b2_2515_, lean_object* v_m_2516_, lean_object* v_a_2517_, lean_object* v_b_2518_){
_start:
{
lean_object* v___x_2519_; 
v___x_2519_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_m_2516_, v_a_2517_, v_b_2518_);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(lean_object* v_00_u03b2_2520_, lean_object* v_m_2521_, lean_object* v_a_2522_){
_start:
{
lean_object* v___x_2523_; 
v___x_2523_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2521_, v_a_2522_);
return v___x_2523_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___boxed(lean_object* v_00_u03b2_2524_, lean_object* v_m_2525_, lean_object* v_a_2526_){
_start:
{
lean_object* v_res_2527_; 
v_res_2527_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(v_00_u03b2_2524_, v_m_2525_, v_a_2526_);
lean_dec_ref(v_a_2526_);
lean_dec_ref(v_m_2525_);
return v_res_2527_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(lean_object* v_00_u03b2_2528_, lean_object* v_a_2529_, lean_object* v_x_2530_){
_start:
{
uint8_t v___x_2531_; 
v___x_2531_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2529_, v_x_2530_);
return v___x_2531_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2532_, lean_object* v_a_2533_, lean_object* v_x_2534_){
_start:
{
uint8_t v_res_2535_; lean_object* v_r_2536_; 
v_res_2535_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(v_00_u03b2_2532_, v_a_2533_, v_x_2534_);
lean_dec(v_x_2534_);
lean_dec_ref(v_a_2533_);
v_r_2536_ = lean_box(v_res_2535_);
return v_r_2536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1(lean_object* v_00_u03b2_2537_, lean_object* v_data_2538_){
_start:
{
lean_object* v___x_2539_; 
v___x_2539_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_data_2538_);
return v___x_2539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2(lean_object* v_00_u03b2_2540_, lean_object* v_a_2541_, lean_object* v_b_2542_, lean_object* v_x_2543_){
_start:
{
lean_object* v___x_2544_; 
v___x_2544_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2541_, v_b_2542_, v_x_2543_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(lean_object* v_00_u03b2_2545_, lean_object* v_a_2546_, lean_object* v_x_2547_){
_start:
{
lean_object* v___x_2548_; 
v___x_2548_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2546_, v_x_2547_);
return v___x_2548_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2549_, lean_object* v_a_2550_, lean_object* v_x_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(v_00_u03b2_2549_, v_a_2550_, v_x_2551_);
lean_dec(v_x_2551_);
lean_dec_ref(v_a_2550_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2553_, lean_object* v_i_2554_, lean_object* v_source_2555_, lean_object* v_target_2556_){
_start:
{
lean_object* v___x_2557_; 
v___x_2557_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v_i_2554_, v_source_2555_, v_target_2556_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2558_, lean_object* v_x_2559_, lean_object* v_x_2560_){
_start:
{
lean_object* v___x_2561_; 
v___x_2561_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_x_2559_, v_x_2560_);
return v___x_2561_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(lean_object* v_d_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_){
_start:
{
lean_object* v_out_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v_out_2566_ = lean_ctor_get(v_a_2563_, 1);
v___x_2567_ = lean_st_ref_take(v_out_2566_);
v___x_2568_ = l_LeanExport_Scan_writeDeclLine(v_d_2562_, v___x_2567_);
v___x_2569_ = lean_st_ref_put(v_out_2566_, v___x_2568_);
v___x_2570_ = lean_st_ref_get(v_out_2566_);
v___x_2571_ = lean_unsigned_to_nat(1048576u);
v___x_2572_ = lean_byte_array_size(v___x_2570_);
lean_dec(v___x_2570_);
v___x_2573_ = lean_nat_dec_le(v___x_2571_, v___x_2572_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2574_ = lean_box(0);
v___x_2575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___x_2574_);
lean_ctor_set(v___x_2575_, 1, v_a_2564_);
v___x_2576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2575_);
return v___x_2576_;
}
else
{
lean_object* v___x_2577_; 
v___x_2577_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_2566_);
if (lean_obj_tag(v___x_2577_) == 0)
{
lean_object* v_a_2578_; lean_object* v___x_2580_; uint8_t v_isShared_2581_; uint8_t v_isSharedCheck_2586_; 
v_a_2578_ = lean_ctor_get(v___x_2577_, 0);
v_isSharedCheck_2586_ = !lean_is_exclusive(v___x_2577_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2580_ = v___x_2577_;
v_isShared_2581_ = v_isSharedCheck_2586_;
goto v_resetjp_2579_;
}
else
{
lean_inc(v_a_2578_);
lean_dec(v___x_2577_);
v___x_2580_ = lean_box(0);
v_isShared_2581_ = v_isSharedCheck_2586_;
goto v_resetjp_2579_;
}
v_resetjp_2579_:
{
lean_object* v___x_2582_; lean_object* v___x_2584_; 
v___x_2582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2582_, 0, v_a_2578_);
lean_ctor_set(v___x_2582_, 1, v_a_2564_);
if (v_isShared_2581_ == 0)
{
lean_ctor_set(v___x_2580_, 0, v___x_2582_);
v___x_2584_ = v___x_2580_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v___x_2582_);
v___x_2584_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
return v___x_2584_;
}
}
}
else
{
lean_object* v_a_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2594_; 
lean_dec_ref(v_a_2564_);
v_a_2587_ = lean_ctor_get(v___x_2577_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2577_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2589_ = v___x_2577_;
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
else
{
lean_inc(v_a_2587_);
lean_dec(v___x_2577_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2590_ == 0)
{
v___x_2592_ = v___x_2589_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2587_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj___boxed(lean_object* v_d_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_){
_start:
{
lean_object* v_res_2599_; 
v_res_2599_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v_d_2595_, v_a_2596_, v_a_2597_);
lean_dec_ref(v_a_2596_);
return v_res_2599_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24(lean_object* v_msg_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_){
_start:
{
lean_object* v___x_2604_; lean_object* v___f_2605_; lean_object* v___f_2606_; lean_object* v___f_2607_; lean_object* v___f_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___f_2617_; lean_object* v___x_116572__overap_2618_; lean_object* v___x_2619_; 
v___x_2604_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2605_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2605_, 0, v___x_2604_);
v___f_2606_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2606_, 0, v___x_2604_);
v___f_2607_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2607_, 0, v___x_2604_);
v___f_2608_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2608_, 0, v___x_2604_);
v___x_2609_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2609_, 0, lean_box(0));
lean_closure_set(v___x_2609_, 1, lean_box(0));
lean_closure_set(v___x_2609_, 2, v___x_2604_);
v___x_2610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2609_);
lean_ctor_set(v___x_2610_, 1, v___f_2605_);
v___x_2611_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2611_, 0, lean_box(0));
lean_closure_set(v___x_2611_, 1, lean_box(0));
lean_closure_set(v___x_2611_, 2, v___x_2604_);
v___x_2612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2610_);
lean_ctor_set(v___x_2612_, 1, v___x_2611_);
lean_ctor_set(v___x_2612_, 2, v___f_2606_);
lean_ctor_set(v___x_2612_, 3, v___f_2607_);
lean_ctor_set(v___x_2612_, 4, v___f_2608_);
v___x_2613_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2613_, 0, lean_box(0));
lean_closure_set(v___x_2613_, 1, lean_box(0));
lean_closure_set(v___x_2613_, 2, v___x_2604_);
v___x_2614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2612_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
v___x_2615_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedExprRec));
v___x_2616_ = l_instInhabitedOfMonad___redArg(v___x_2614_, v___x_2615_);
v___f_2617_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2617_, 0, v___x_2616_);
v___x_116572__overap_2618_ = lean_panic_fn_borrowed(v___f_2617_, v_msg_2600_);
lean_dec_ref(v___f_2617_);
lean_inc_ref(v___y_2601_);
v___x_2619_ = lean_apply_3(v___x_116572__overap_2618_, v___y_2601_, v___y_2602_, lean_box(0));
return v___x_2619_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24___boxed(lean_object* v_msg_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v_msg_2620_, v___y_2621_, v___y_2622_);
lean_dec_ref(v___y_2621_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4(lean_object* v_msg_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
lean_object* v___x_2629_; lean_object* v___f_2630_; lean_object* v___f_2631_; lean_object* v___f_2632_; lean_object* v___f_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___f_2642_; lean_object* v___x_109119__overap_2643_; lean_object* v___x_2644_; 
v___x_2629_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2630_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2630_, 0, v___x_2629_);
v___f_2631_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2631_, 0, v___x_2629_);
v___f_2632_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2632_, 0, v___x_2629_);
v___f_2633_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2633_, 0, v___x_2629_);
v___x_2634_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2634_, 0, lean_box(0));
lean_closure_set(v___x_2634_, 1, lean_box(0));
lean_closure_set(v___x_2634_, 2, v___x_2629_);
v___x_2635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2634_);
lean_ctor_set(v___x_2635_, 1, v___f_2630_);
v___x_2636_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2636_, 0, lean_box(0));
lean_closure_set(v___x_2636_, 1, lean_box(0));
lean_closure_set(v___x_2636_, 2, v___x_2629_);
v___x_2637_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2635_);
lean_ctor_set(v___x_2637_, 1, v___x_2636_);
lean_ctor_set(v___x_2637_, 2, v___f_2631_);
lean_ctor_set(v___x_2637_, 3, v___f_2632_);
lean_ctor_set(v___x_2637_, 4, v___f_2633_);
v___x_2638_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2638_, 0, lean_box(0));
lean_closure_set(v___x_2638_, 1, lean_box(0));
lean_closure_set(v___x_2638_, 2, v___x_2629_);
v___x_2639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
v___x_2640_ = lean_box(0);
v___x_2641_ = l_instInhabitedOfMonad___redArg(v___x_2639_, v___x_2640_);
v___f_2642_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2642_, 0, v___x_2641_);
v___x_109119__overap_2643_ = lean_panic_fn_borrowed(v___f_2642_, v_msg_2625_);
lean_dec_ref(v___f_2642_);
lean_inc_ref(v___y_2626_);
v___x_2644_ = lean_apply_3(v___x_109119__overap_2643_, v___y_2626_, v___y_2627_, lean_box(0));
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4___boxed(lean_object* v_msg_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_){
_start:
{
lean_object* v_res_2649_; 
v_res_2649_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v_msg_2645_, v___y_2646_, v___y_2647_);
lean_dec_ref(v___y_2646_);
return v_res_2649_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__5(lean_object* v_msg_2650_){
_start:
{
lean_object* v___x_2651_; lean_object* v___x_2652_; 
v___x_2651_ = l_Lean_instInhabitedConstantInfo_default;
v___x_2652_ = lean_panic_fn_borrowed(v___x_2651_, v_msg_2650_);
return v___x_2652_;
}
}
static lean_object* _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2653_; 
v___x_2653_ = l_Array_instInhabited___redArg();
return v___x_2653_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3(lean_object* v_msg_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_){
_start:
{
lean_object* v___x_2658_; lean_object* v___f_2659_; lean_object* v___f_2660_; lean_object* v___f_2661_; lean_object* v___f_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___f_2672_; lean_object* v___x_109107__overap_2673_; lean_object* v___x_2674_; 
v___x_2658_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2659_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2659_, 0, v___x_2658_);
v___f_2660_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2660_, 0, v___x_2658_);
v___f_2661_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2661_, 0, v___x_2658_);
v___f_2662_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2662_, 0, v___x_2658_);
v___x_2663_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2663_, 0, lean_box(0));
lean_closure_set(v___x_2663_, 1, lean_box(0));
lean_closure_set(v___x_2663_, 2, v___x_2658_);
v___x_2664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2663_);
lean_ctor_set(v___x_2664_, 1, v___f_2659_);
v___x_2665_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2665_, 0, lean_box(0));
lean_closure_set(v___x_2665_, 1, lean_box(0));
lean_closure_set(v___x_2665_, 2, v___x_2658_);
v___x_2666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2666_, 0, v___x_2664_);
lean_ctor_set(v___x_2666_, 1, v___x_2665_);
lean_ctor_set(v___x_2666_, 2, v___f_2660_);
lean_ctor_set(v___x_2666_, 3, v___f_2661_);
lean_ctor_set(v___x_2666_, 4, v___f_2662_);
v___x_2667_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2667_, 0, lean_box(0));
lean_closure_set(v___x_2667_, 1, lean_box(0));
lean_closure_set(v___x_2667_, 2, v___x_2658_);
v___x_2668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2668_, 0, v___x_2666_);
lean_ctor_set(v___x_2668_, 1, v___x_2667_);
v___x_2669_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2670_, 0, v___x_2669_);
v___x_2671_ = l_instInhabitedOfMonad___redArg(v___x_2668_, v___x_2670_);
v___f_2672_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2672_, 0, v___x_2671_);
v___x_109107__overap_2673_ = lean_panic_fn_borrowed(v___f_2672_, v_msg_2654_);
lean_dec_ref(v___f_2672_);
lean_inc_ref(v___y_2655_);
v___x_2674_ = lean_apply_3(v___x_109107__overap_2673_, v___y_2655_, v___y_2656_, lean_box(0));
return v___x_2674_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3___boxed(lean_object* v_msg_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_){
_start:
{
lean_object* v_res_2679_; 
v_res_2679_ = l_panic___at___00LeanExport_dumpConstant_spec__3(v_msg_2675_, v___y_2676_, v___y_2677_);
lean_dec_ref(v___y_2676_);
return v_res_2679_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2(void){
_start:
{
lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; 
v___x_2682_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1));
v___x_2683_ = lean_unsigned_to_nat(8u);
v___x_2684_ = lean_unsigned_to_nat(330u);
v___x_2685_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2686_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2687_ = l_mkPanicMessageWithDecl(v___x_2686_, v___x_2685_, v___x_2684_, v___x_2683_, v___x_2682_);
return v___x_2687_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4(void){
_start:
{
lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; 
v___x_2689_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__3));
v___x_2690_ = lean_unsigned_to_nat(13u);
v___x_2691_ = lean_unsigned_to_nat(332u);
v___x_2692_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2693_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2694_ = l_mkPanicMessageWithDecl(v___x_2693_, v___x_2692_, v___x_2691_, v___x_2690_, v___x_2689_);
return v___x_2694_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8(void){
_start:
{
lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v___x_2698_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__7));
v___x_2699_ = lean_unsigned_to_nat(14u);
v___x_2700_ = lean_unsigned_to_nat(22u);
v___x_2701_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__6));
v___x_2702_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__5));
v___x_2703_ = l_mkPanicMessageWithDecl(v___x_2702_, v___x_2701_, v___x_2700_, v___x_2699_, v___x_2698_);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(uint8_t v___x_2704_, lean_object* v_init_2705_, lean_object* v_x_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_){
_start:
{
lean_object* v_d_2711_; lean_object* v___y_2712_; 
if (lean_obj_tag(v_x_2706_) == 0)
{
lean_object* v_k_2716_; lean_object* v_l_2717_; lean_object* v_r_2718_; lean_object* v___x_2719_; 
v_k_2716_ = lean_ctor_get(v_x_2706_, 1);
lean_inc(v_k_2716_);
v_l_2717_ = lean_ctor_get(v_x_2706_, 3);
lean_inc(v_l_2717_);
v_r_2718_ = lean_ctor_get(v_x_2706_, 4);
lean_inc(v_r_2718_);
lean_dec_ref_known(v_x_2706_, 5);
v___x_2719_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_2704_, v_init_2705_, v_l_2717_, v___y_2707_, v___y_2708_);
if (lean_obj_tag(v___x_2719_) == 0)
{
lean_object* v_a_2720_; lean_object* v_fst_2721_; 
v_a_2720_ = lean_ctor_get(v___x_2719_, 0);
lean_inc(v_a_2720_);
lean_dec_ref_known(v___x_2719_, 1);
v_fst_2721_ = lean_ctor_get(v_a_2720_, 0);
lean_inc(v_fst_2721_);
if (lean_obj_tag(v_fst_2721_) == 0)
{
lean_object* v_snd_2722_; lean_object* v_a_2723_; 
lean_dec(v_r_2718_);
lean_dec(v_k_2716_);
v_snd_2722_ = lean_ctor_get(v_a_2720_, 1);
lean_inc(v_snd_2722_);
lean_dec(v_a_2720_);
v_a_2723_ = lean_ctor_get(v_fst_2721_, 0);
lean_inc(v_a_2723_);
lean_dec_ref_known(v_fst_2721_, 1);
v_d_2711_ = v_a_2723_;
v___y_2712_ = v_snd_2722_;
goto v___jp_2710_;
}
else
{
lean_object* v_snd_2724_; lean_object* v_a_2725_; lean_object* v___y_2727_; lean_object* v___y_2731_; lean_object* v_env_2757_; lean_object* v___x_2758_; 
v_snd_2724_ = lean_ctor_get(v_a_2720_, 1);
lean_inc(v_snd_2724_);
lean_dec(v_a_2720_);
v_a_2725_ = lean_ctor_get(v_fst_2721_, 0);
lean_inc(v_a_2725_);
lean_dec_ref_known(v_fst_2721_, 1);
v_env_2757_ = lean_ctor_get(v___y_2707_, 0);
lean_inc_ref(v_env_2757_);
v___x_2758_ = l_Lean_Environment_find_x3f(v_env_2757_, v_k_2716_, v___x_2704_);
if (lean_obj_tag(v___x_2758_) == 0)
{
lean_object* v___x_2759_; lean_object* v___x_2760_; 
v___x_2759_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2760_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2759_);
v___y_2731_ = v___x_2760_;
goto v___jp_2730_;
}
else
{
lean_object* v_val_2761_; 
v_val_2761_ = lean_ctor_get(v___x_2758_, 0);
lean_inc(v_val_2761_);
lean_dec_ref_known(v___x_2758_, 1);
v___y_2731_ = v_val_2761_;
goto v___jp_2730_;
}
v___jp_2726_:
{
lean_object* v___x_2728_; 
v___x_2728_ = lean_array_push(v_a_2725_, v___y_2727_);
v_init_2705_ = v___x_2728_;
v_x_2706_ = v_r_2718_;
v___y_2708_ = v_snd_2724_;
goto _start;
}
v___jp_2730_:
{
if (lean_obj_tag(v___y_2731_) == 7)
{
lean_object* v_val_2732_; uint8_t v_isUnsafe_2733_; 
v_val_2732_ = lean_ctor_get(v___y_2731_, 0);
lean_inc_ref(v_val_2732_);
lean_dec_ref_known(v___y_2731_, 1);
v_isUnsafe_2733_ = lean_ctor_get_uint8(v_val_2732_, sizeof(void*)*7 + 1);
if (v_isUnsafe_2733_ == 0)
{
v___y_2727_ = v_val_2732_;
goto v___jp_2726_;
}
else
{
if (v___x_2704_ == 0)
{
uint8_t v_exportUnsafe_2734_; 
v_exportUnsafe_2734_ = lean_ctor_get_uint8(v_snd_2724_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2734_ == 0)
{
lean_object* v___x_2735_; lean_object* v___x_2736_; 
lean_dec_ref(v_val_2732_);
lean_dec(v_a_2725_);
v___x_2735_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2);
v___x_2736_ = l_panic___at___00LeanExport_dumpConstant_spec__3(v___x_2735_, v___y_2707_, v_snd_2724_);
if (lean_obj_tag(v___x_2736_) == 0)
{
lean_object* v_a_2737_; lean_object* v_fst_2738_; 
v_a_2737_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_a_2737_);
lean_dec_ref_known(v___x_2736_, 1);
v_fst_2738_ = lean_ctor_get(v_a_2737_, 0);
lean_inc(v_fst_2738_);
if (lean_obj_tag(v_fst_2738_) == 0)
{
lean_object* v_snd_2739_; lean_object* v_a_2740_; 
lean_dec(v_r_2718_);
v_snd_2739_ = lean_ctor_get(v_a_2737_, 1);
lean_inc(v_snd_2739_);
lean_dec(v_a_2737_);
v_a_2740_ = lean_ctor_get(v_fst_2738_, 0);
lean_inc(v_a_2740_);
lean_dec_ref_known(v_fst_2738_, 1);
v_d_2711_ = v_a_2740_;
v___y_2712_ = v_snd_2739_;
goto v___jp_2710_;
}
else
{
lean_object* v_snd_2741_; lean_object* v_a_2742_; 
v_snd_2741_ = lean_ctor_get(v_a_2737_, 1);
lean_inc(v_snd_2741_);
lean_dec(v_a_2737_);
v_a_2742_ = lean_ctor_get(v_fst_2738_, 0);
lean_inc(v_a_2742_);
lean_dec_ref_known(v_fst_2738_, 1);
v_init_2705_ = v_a_2742_;
v_x_2706_ = v_r_2718_;
v___y_2708_ = v_snd_2741_;
goto _start;
}
}
else
{
lean_dec(v_r_2718_);
return v___x_2736_;
}
}
else
{
v___y_2727_ = v_val_2732_;
goto v___jp_2726_;
}
}
else
{
v___y_2727_ = v_val_2732_;
goto v___jp_2726_;
}
}
}
else
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
lean_dec_ref(v___y_2731_);
v___x_2744_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4);
v___x_2745_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2744_, v___y_2707_, v_snd_2724_);
if (lean_obj_tag(v___x_2745_) == 0)
{
lean_object* v_a_2746_; lean_object* v_snd_2747_; 
v_a_2746_ = lean_ctor_get(v___x_2745_, 0);
lean_inc(v_a_2746_);
lean_dec_ref_known(v___x_2745_, 1);
v_snd_2747_ = lean_ctor_get(v_a_2746_, 1);
lean_inc(v_snd_2747_);
lean_dec(v_a_2746_);
v_init_2705_ = v_a_2725_;
v_x_2706_ = v_r_2718_;
v___y_2708_ = v_snd_2747_;
goto _start;
}
else
{
lean_object* v_a_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2756_; 
lean_dec(v_a_2725_);
lean_dec(v_r_2718_);
v_a_2749_ = lean_ctor_get(v___x_2745_, 0);
v_isSharedCheck_2756_ = !lean_is_exclusive(v___x_2745_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2751_ = v___x_2745_;
v_isShared_2752_ = v_isSharedCheck_2756_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_a_2749_);
lean_dec(v___x_2745_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2756_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v___x_2754_; 
if (v_isShared_2752_ == 0)
{
v___x_2754_ = v___x_2751_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v_a_2749_);
v___x_2754_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
return v___x_2754_;
}
}
}
}
}
}
}
else
{
lean_dec(v_r_2718_);
lean_dec(v_k_2716_);
return v___x_2719_;
}
}
else
{
lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2762_, 0, v_init_2705_);
v___x_2763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2763_, 0, v___x_2762_);
lean_ctor_set(v___x_2763_, 1, v___y_2708_);
v___x_2764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2764_, 0, v___x_2763_);
return v___x_2764_;
}
v___jp_2710_:
{
lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; 
v___x_2713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2713_, 0, v_d_2711_);
v___x_2714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2714_, 0, v___x_2713_);
lean_ctor_set(v___x_2714_, 1, v___y_2712_);
v___x_2715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2715_, 0, v___x_2714_);
return v___x_2715_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___boxed(lean_object* v___x_2765_, lean_object* v_init_2766_, lean_object* v_x_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_){
_start:
{
uint8_t v___x_118576__boxed_2771_; lean_object* v_res_2772_; 
v___x_118576__boxed_2771_ = lean_unbox(v___x_2765_);
v_res_2772_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_118576__boxed_2771_, v_init_2766_, v_x_2767_, v___y_2768_, v___y_2769_);
lean_dec_ref(v___y_2768_);
return v_res_2772_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7(lean_object* v_msg_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_){
_start:
{
lean_object* v___x_2777_; lean_object* v___f_2778_; lean_object* v___f_2779_; lean_object* v___f_2780_; lean_object* v___f_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___f_2791_; lean_object* v___x_109802__overap_2792_; lean_object* v___x_2793_; 
v___x_2777_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2778_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2778_, 0, v___x_2777_);
v___f_2779_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2779_, 0, v___x_2777_);
v___f_2780_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2780_, 0, v___x_2777_);
v___f_2781_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2781_, 0, v___x_2777_);
v___x_2782_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2782_, 0, lean_box(0));
lean_closure_set(v___x_2782_, 1, lean_box(0));
lean_closure_set(v___x_2782_, 2, v___x_2777_);
v___x_2783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2782_);
lean_ctor_set(v___x_2783_, 1, v___f_2778_);
v___x_2784_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2784_, 0, lean_box(0));
lean_closure_set(v___x_2784_, 1, lean_box(0));
lean_closure_set(v___x_2784_, 2, v___x_2777_);
v___x_2785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2783_);
lean_ctor_set(v___x_2785_, 1, v___x_2784_);
lean_ctor_set(v___x_2785_, 2, v___f_2779_);
lean_ctor_set(v___x_2785_, 3, v___f_2780_);
lean_ctor_set(v___x_2785_, 4, v___f_2781_);
v___x_2786_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2786_, 0, lean_box(0));
lean_closure_set(v___x_2786_, 1, lean_box(0));
lean_closure_set(v___x_2786_, 2, v___x_2777_);
v___x_2787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2785_);
lean_ctor_set(v___x_2787_, 1, v___x_2786_);
v___x_2788_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2789_, 0, v___x_2788_);
v___x_2790_ = l_instInhabitedOfMonad___redArg(v___x_2787_, v___x_2789_);
v___f_2791_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2791_, 0, v___x_2790_);
v___x_109802__overap_2792_ = lean_panic_fn_borrowed(v___f_2791_, v_msg_2773_);
lean_dec_ref(v___f_2791_);
lean_inc_ref(v___y_2774_);
v___x_2793_ = lean_apply_3(v___x_109802__overap_2792_, v___y_2774_, v___y_2775_, lean_box(0));
return v___x_2793_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7___boxed(lean_object* v_msg_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_){
_start:
{
lean_object* v_res_2798_; 
v_res_2798_ = l_panic___at___00LeanExport_dumpConstant_spec__7(v_msg_2794_, v___y_2795_, v___y_2796_);
lean_dec_ref(v___y_2795_);
return v_res_2798_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2800_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0));
v___x_2801_ = lean_unsigned_to_nat(10u);
v___x_2802_ = lean_unsigned_to_nat(310u);
v___x_2803_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2804_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2805_ = l_mkPanicMessageWithDecl(v___x_2804_, v___x_2803_, v___x_2802_, v___x_2801_, v___x_2800_);
return v___x_2805_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2807_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2));
v___x_2808_ = lean_unsigned_to_nat(15u);
v___x_2809_ = lean_unsigned_to_nat(312u);
v___x_2810_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2811_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2812_ = l_mkPanicMessageWithDecl(v___x_2811_, v___x_2810_, v___x_2809_, v___x_2808_, v___x_2807_);
return v___x_2812_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(uint8_t v___y_2813_, uint8_t v___x_2814_, lean_object* v_as_x27_2815_, lean_object* v_b_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_){
_start:
{
if (lean_obj_tag(v_as_x27_2815_) == 0)
{
lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2820_, 0, v_b_2816_);
lean_ctor_set(v___x_2820_, 1, v___y_2818_);
v___x_2821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2821_, 0, v___x_2820_);
return v___x_2821_;
}
else
{
lean_object* v_head_2822_; lean_object* v_tail_2823_; lean_object* v___y_2825_; lean_object* v___y_2829_; lean_object* v___y_2864_; lean_object* v_env_2880_; lean_object* v___x_2881_; 
v_head_2822_ = lean_ctor_get(v_as_x27_2815_, 0);
v_tail_2823_ = lean_ctor_get(v_as_x27_2815_, 1);
v_env_2880_ = lean_ctor_get(v___y_2817_, 0);
lean_inc(v_head_2822_);
lean_inc_ref(v_env_2880_);
v___x_2881_ = l_Lean_Environment_find_x3f(v_env_2880_, v_head_2822_, v___x_2814_);
if (lean_obj_tag(v___x_2881_) == 0)
{
lean_object* v___x_2882_; lean_object* v___x_2883_; 
v___x_2882_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2883_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2882_);
v___y_2864_ = v___x_2883_;
goto v___jp_2863_;
}
else
{
lean_object* v_val_2884_; 
v_val_2884_ = lean_ctor_get(v___x_2881_, 0);
lean_inc(v_val_2884_);
lean_dec_ref_known(v___x_2881_, 1);
v___y_2864_ = v_val_2884_;
goto v___jp_2863_;
}
v___jp_2824_:
{
lean_object* v___x_2826_; 
v___x_2826_ = lean_array_push(v_b_2816_, v___y_2825_);
v_as_x27_2815_ = v_tail_2823_;
v_b_2816_ = v___x_2826_;
goto _start;
}
v___jp_2828_:
{
uint8_t v_exportUnsafe_2830_; 
v_exportUnsafe_2830_ = lean_ctor_get_uint8(v___y_2818_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2830_ == 0)
{
lean_object* v___x_2831_; lean_object* v___x_2832_; 
lean_dec_ref(v___y_2829_);
lean_dec_ref(v_b_2816_);
v___x_2831_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1);
v___x_2832_ = l_panic___at___00LeanExport_dumpConstant_spec__7(v___x_2831_, v___y_2817_, v___y_2818_);
if (lean_obj_tag(v___x_2832_) == 0)
{
lean_object* v_a_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2854_; 
v_a_2833_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2854_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2854_ == 0)
{
v___x_2835_ = v___x_2832_;
v_isShared_2836_ = v_isSharedCheck_2854_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_a_2833_);
lean_dec(v___x_2832_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2854_;
goto v_resetjp_2834_;
}
v_resetjp_2834_:
{
lean_object* v_fst_2837_; 
v_fst_2837_ = lean_ctor_get(v_a_2833_, 0);
lean_inc(v_fst_2837_);
if (lean_obj_tag(v_fst_2837_) == 0)
{
lean_object* v_snd_2838_; lean_object* v___x_2840_; uint8_t v_isShared_2841_; uint8_t v_isSharedCheck_2849_; 
v_snd_2838_ = lean_ctor_get(v_a_2833_, 1);
v_isSharedCheck_2849_ = !lean_is_exclusive(v_a_2833_);
if (v_isSharedCheck_2849_ == 0)
{
lean_object* v_unused_2850_; 
v_unused_2850_ = lean_ctor_get(v_a_2833_, 0);
lean_dec(v_unused_2850_);
v___x_2840_ = v_a_2833_;
v_isShared_2841_ = v_isSharedCheck_2849_;
goto v_resetjp_2839_;
}
else
{
lean_inc(v_snd_2838_);
lean_dec(v_a_2833_);
v___x_2840_ = lean_box(0);
v_isShared_2841_ = v_isSharedCheck_2849_;
goto v_resetjp_2839_;
}
v_resetjp_2839_:
{
lean_object* v_a_2842_; lean_object* v___x_2844_; 
v_a_2842_ = lean_ctor_get(v_fst_2837_, 0);
lean_inc(v_a_2842_);
lean_dec_ref_known(v_fst_2837_, 1);
if (v_isShared_2841_ == 0)
{
lean_ctor_set(v___x_2840_, 0, v_a_2842_);
v___x_2844_ = v___x_2840_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_a_2842_);
lean_ctor_set(v_reuseFailAlloc_2848_, 1, v_snd_2838_);
v___x_2844_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
lean_object* v___x_2846_; 
if (v_isShared_2836_ == 0)
{
lean_ctor_set(v___x_2835_, 0, v___x_2844_);
v___x_2846_ = v___x_2835_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v___x_2844_);
v___x_2846_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
return v___x_2846_;
}
}
}
}
else
{
lean_object* v_snd_2851_; lean_object* v_a_2852_; 
lean_del_object(v___x_2835_);
v_snd_2851_ = lean_ctor_get(v_a_2833_, 1);
lean_inc(v_snd_2851_);
lean_dec(v_a_2833_);
v_a_2852_ = lean_ctor_get(v_fst_2837_, 0);
lean_inc(v_a_2852_);
lean_dec_ref_known(v_fst_2837_, 1);
v_as_x27_2815_ = v_tail_2823_;
v_b_2816_ = v_a_2852_;
v___y_2818_ = v_snd_2851_;
goto _start;
}
}
}
else
{
lean_object* v_a_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2862_; 
v_a_2855_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2862_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2857_ = v___x_2832_;
v_isShared_2858_ = v_isSharedCheck_2862_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_a_2855_);
lean_dec(v___x_2832_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2862_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___x_2860_; 
if (v_isShared_2858_ == 0)
{
v___x_2860_ = v___x_2857_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_a_2855_);
v___x_2860_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
return v___x_2860_;
}
}
}
}
else
{
v___y_2825_ = v___y_2829_;
goto v___jp_2824_;
}
}
v___jp_2863_:
{
if (lean_obj_tag(v___y_2864_) == 6)
{
lean_object* v_val_2865_; uint8_t v_isUnsafe_2866_; 
v_val_2865_ = lean_ctor_get(v___y_2864_, 0);
lean_inc_ref(v_val_2865_);
lean_dec_ref_known(v___y_2864_, 1);
v_isUnsafe_2866_ = lean_ctor_get_uint8(v_val_2865_, sizeof(void*)*5);
if (v_isUnsafe_2866_ == 0)
{
if (v___y_2813_ == 0)
{
v___y_2829_ = v_val_2865_;
goto v___jp_2828_;
}
else
{
v___y_2825_ = v_val_2865_;
goto v___jp_2824_;
}
}
else
{
v___y_2829_ = v_val_2865_;
goto v___jp_2828_;
}
}
else
{
lean_object* v___x_2867_; lean_object* v___x_2868_; 
lean_dec_ref(v___y_2864_);
v___x_2867_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3);
v___x_2868_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2867_, v___y_2817_, v___y_2818_);
if (lean_obj_tag(v___x_2868_) == 0)
{
lean_object* v_a_2869_; lean_object* v_snd_2870_; 
v_a_2869_ = lean_ctor_get(v___x_2868_, 0);
lean_inc(v_a_2869_);
lean_dec_ref_known(v___x_2868_, 1);
v_snd_2870_ = lean_ctor_get(v_a_2869_, 1);
lean_inc(v_snd_2870_);
lean_dec(v_a_2869_);
v_as_x27_2815_ = v_tail_2823_;
v___y_2818_ = v_snd_2870_;
goto _start;
}
else
{
lean_object* v_a_2872_; lean_object* v___x_2874_; uint8_t v_isShared_2875_; uint8_t v_isSharedCheck_2879_; 
lean_dec_ref(v_b_2816_);
v_a_2872_ = lean_ctor_get(v___x_2868_, 0);
v_isSharedCheck_2879_ = !lean_is_exclusive(v___x_2868_);
if (v_isSharedCheck_2879_ == 0)
{
v___x_2874_ = v___x_2868_;
v_isShared_2875_ = v_isSharedCheck_2879_;
goto v_resetjp_2873_;
}
else
{
lean_inc(v_a_2872_);
lean_dec(v___x_2868_);
v___x_2874_ = lean_box(0);
v_isShared_2875_ = v_isSharedCheck_2879_;
goto v_resetjp_2873_;
}
v_resetjp_2873_:
{
lean_object* v___x_2877_; 
if (v_isShared_2875_ == 0)
{
v___x_2877_ = v___x_2874_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v_a_2872_);
v___x_2877_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
return v___x_2877_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___boxed(lean_object* v___y_2885_, lean_object* v___x_2886_, lean_object* v_as_x27_2887_, lean_object* v_b_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
uint8_t v___y_118806__boxed_2892_; uint8_t v___x_118807__boxed_2893_; lean_object* v_res_2894_; 
v___y_118806__boxed_2892_ = lean_unbox(v___y_2885_);
v___x_118807__boxed_2893_ = lean_unbox(v___x_2886_);
v_res_2894_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_118806__boxed_2892_, v___x_118807__boxed_2893_, v_as_x27_2887_, v_b_2888_, v___y_2889_, v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v_as_x27_2887_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10(lean_object* v_msg_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_){
_start:
{
lean_object* v___x_2899_; lean_object* v___f_2900_; lean_object* v___f_2901_; lean_object* v___f_2902_; lean_object* v___f_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___f_2916_; lean_object* v___x_110483__overap_2917_; lean_object* v___x_2918_; 
v___x_2899_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2900_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2900_, 0, v___x_2899_);
v___f_2901_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2901_, 0, v___x_2899_);
v___f_2902_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2902_, 0, v___x_2899_);
v___f_2903_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2903_, 0, v___x_2899_);
v___x_2904_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2904_, 0, lean_box(0));
lean_closure_set(v___x_2904_, 1, lean_box(0));
lean_closure_set(v___x_2904_, 2, v___x_2899_);
v___x_2905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2904_);
lean_ctor_set(v___x_2905_, 1, v___f_2900_);
v___x_2906_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2906_, 0, lean_box(0));
lean_closure_set(v___x_2906_, 1, lean_box(0));
lean_closure_set(v___x_2906_, 2, v___x_2899_);
v___x_2907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2907_, 0, v___x_2905_);
lean_ctor_set(v___x_2907_, 1, v___x_2906_);
lean_ctor_set(v___x_2907_, 2, v___f_2901_);
lean_ctor_set(v___x_2907_, 3, v___f_2902_);
lean_ctor_set(v___x_2907_, 4, v___f_2903_);
v___x_2908_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2908_, 0, lean_box(0));
lean_closure_set(v___x_2908_, 1, lean_box(0));
lean_closure_set(v___x_2908_, 2, v___x_2899_);
v___x_2909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2909_, 0, v___x_2907_);
lean_ctor_set(v___x_2909_, 1, v___x_2908_);
v___x_2910_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2911_ = lean_box(1);
v___x_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2910_);
lean_ctor_set(v___x_2912_, 1, v___x_2911_);
v___x_2913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2913_, 0, v___x_2910_);
lean_ctor_set(v___x_2913_, 1, v___x_2912_);
v___x_2914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2913_);
v___x_2915_ = l_instInhabitedOfMonad___redArg(v___x_2909_, v___x_2914_);
v___f_2916_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2916_, 0, v___x_2915_);
v___x_110483__overap_2917_ = lean_panic_fn_borrowed(v___f_2916_, v_msg_2895_);
lean_dec_ref(v___f_2916_);
lean_inc_ref(v___y_2896_);
v___x_2918_ = lean_apply_3(v___x_110483__overap_2917_, v___y_2896_, v___y_2897_, lean_box(0));
return v___x_2918_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10___boxed(lean_object* v_msg_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
lean_object* v_res_2923_; 
v_res_2923_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v_msg_2919_, v___y_2920_, v___y_2921_);
lean_dec_ref(v___y_2920_);
return v_res_2923_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(lean_object* v_t_2924_, lean_object* v_k_2925_){
_start:
{
if (lean_obj_tag(v_t_2924_) == 0)
{
lean_object* v_k_2926_; lean_object* v_v_2927_; lean_object* v_l_2928_; lean_object* v_r_2929_; uint8_t v___x_2930_; 
v_k_2926_ = lean_ctor_get(v_t_2924_, 1);
v_v_2927_ = lean_ctor_get(v_t_2924_, 2);
v_l_2928_ = lean_ctor_get(v_t_2924_, 3);
v_r_2929_ = lean_ctor_get(v_t_2924_, 4);
v___x_2930_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2925_, v_k_2926_);
switch(v___x_2930_)
{
case 0:
{
v_t_2924_ = v_l_2928_;
goto _start;
}
case 1:
{
lean_object* v___x_2932_; 
lean_inc(v_v_2927_);
v___x_2932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2932_, 0, v_v_2927_);
return v___x_2932_;
}
default: 
{
v_t_2924_ = v_r_2929_;
goto _start;
}
}
}
else
{
lean_object* v___x_2934_; 
v___x_2934_ = lean_box(0);
return v___x_2934_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg___boxed(lean_object* v_t_2935_, lean_object* v_k_2936_){
_start:
{
lean_object* v_res_2937_; 
v_res_2937_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_2935_, v_k_2936_);
lean_dec(v_k_2936_);
lean_dec(v_t_2935_);
return v_res_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(lean_object* v_as_2952_, size_t v_sz_2953_, size_t v_i_2954_, lean_object* v_b_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_){
_start:
{
uint8_t v___x_2959_; 
v___x_2959_ = lean_usize_dec_lt(v_i_2954_, v_sz_2953_);
if (v___x_2959_ == 0)
{
lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2960_, 0, v_b_2955_);
lean_ctor_set(v___x_2960_, 1, v___y_2957_);
v___x_2961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2960_);
return v___x_2961_;
}
else
{
lean_object* v___x_2962_; lean_object* v_a_2963_; lean_object* v___x_2964_; 
v___x_2962_ = lean_box(0);
v_a_2963_ = lean_array_uget_borrowed(v_as_2952_, v_i_2954_);
lean_inc(v_a_2963_);
v___x_2964_ = l_LeanExport_dumpConstant(v_a_2963_, v___y_2956_, v___y_2957_);
if (lean_obj_tag(v___x_2964_) == 0)
{
lean_object* v_a_2965_; lean_object* v_snd_2966_; size_t v___x_2967_; size_t v___x_2968_; 
v_a_2965_ = lean_ctor_get(v___x_2964_, 0);
lean_inc(v_a_2965_);
lean_dec_ref_known(v___x_2964_, 1);
v_snd_2966_ = lean_ctor_get(v_a_2965_, 1);
lean_inc(v_snd_2966_);
lean_dec(v_a_2965_);
v___x_2967_ = ((size_t)1ULL);
v___x_2968_ = lean_usize_add(v_i_2954_, v___x_2967_);
v_i_2954_ = v___x_2968_;
v_b_2955_ = v___x_2962_;
v___y_2957_ = v_snd_2966_;
goto _start;
}
else
{
return v___x_2964_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(lean_object* v_e_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_){
_start:
{
lean_object* v___x_2974_; lean_object* v___x_2975_; size_t v_sz_2976_; size_t v___x_2977_; lean_object* v___x_2978_; 
v___x_2974_ = l_Lean_Expr_getUsedConstants(v_e_2970_);
v___x_2975_ = lean_box(0);
v_sz_2976_ = lean_array_size(v___x_2974_);
v___x_2977_ = ((size_t)0ULL);
v___x_2978_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v___x_2974_, v_sz_2976_, v___x_2977_, v___x_2975_, v_a_2971_, v_a_2972_);
lean_dec_ref(v___x_2974_);
if (lean_obj_tag(v___x_2978_) == 0)
{
lean_object* v_a_2979_; lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_2995_; 
v_a_2979_ = lean_ctor_get(v___x_2978_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___x_2978_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2981_ = v___x_2978_;
v_isShared_2982_ = v_isSharedCheck_2995_;
goto v_resetjp_2980_;
}
else
{
lean_inc(v_a_2979_);
lean_dec(v___x_2978_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_2995_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v_snd_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_2993_; 
v_snd_2983_ = lean_ctor_get(v_a_2979_, 1);
v_isSharedCheck_2993_ = !lean_is_exclusive(v_a_2979_);
if (v_isSharedCheck_2993_ == 0)
{
lean_object* v_unused_2994_; 
v_unused_2994_ = lean_ctor_get(v_a_2979_, 0);
lean_dec(v_unused_2994_);
v___x_2985_ = v_a_2979_;
v_isShared_2986_ = v_isSharedCheck_2993_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_snd_2983_);
lean_dec(v_a_2979_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_2993_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v___x_2988_; 
if (v_isShared_2986_ == 0)
{
lean_ctor_set(v___x_2985_, 0, v___x_2975_);
v___x_2988_ = v___x_2985_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v___x_2975_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v_snd_2983_);
v___x_2988_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
lean_object* v___x_2990_; 
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 0, v___x_2988_);
v___x_2990_ = v___x_2981_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v___x_2988_);
v___x_2990_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
return v___x_2990_;
}
}
}
}
}
else
{
return v___x_2978_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(lean_object* v_as_2996_, size_t v_sz_2997_, size_t v_i_2998_, lean_object* v_b_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_){
_start:
{
uint8_t v___x_3003_; 
v___x_3003_ = lean_usize_dec_lt(v_i_2998_, v_sz_2997_);
if (v___x_3003_ == 0)
{
lean_object* v___x_3004_; lean_object* v___x_3005_; 
v___x_3004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3004_, 0, v_b_2999_);
lean_ctor_set(v___x_3004_, 1, v___y_3001_);
v___x_3005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3005_, 0, v___x_3004_);
return v___x_3005_;
}
else
{
lean_object* v_visitedNames_3006_; lean_object* v_visitedLevels_3007_; lean_object* v_visitedExprs_3008_; lean_object* v_visitedConstants_3009_; lean_object* v_noMDataExprs_3010_; uint8_t v_exportMData_3011_; uint8_t v_exportUnsafe_3012_; uint8_t v_ignoreMissing_3013_; lean_object* v_recursorMap_3014_; lean_object* v___x_3016_; uint8_t v_isShared_3017_; uint8_t v_isSharedCheck_3033_; 
v_visitedNames_3006_ = lean_ctor_get(v___y_3001_, 0);
v_visitedLevels_3007_ = lean_ctor_get(v___y_3001_, 1);
v_visitedExprs_3008_ = lean_ctor_get(v___y_3001_, 2);
v_visitedConstants_3009_ = lean_ctor_get(v___y_3001_, 3);
v_noMDataExprs_3010_ = lean_ctor_get(v___y_3001_, 4);
v_exportMData_3011_ = lean_ctor_get_uint8(v___y_3001_, sizeof(void*)*6);
v_exportUnsafe_3012_ = lean_ctor_get_uint8(v___y_3001_, sizeof(void*)*6 + 1);
v_ignoreMissing_3013_ = lean_ctor_get_uint8(v___y_3001_, sizeof(void*)*6 + 2);
v_recursorMap_3014_ = lean_ctor_get(v___y_3001_, 5);
v_isSharedCheck_3033_ = !lean_is_exclusive(v___y_3001_);
if (v_isSharedCheck_3033_ == 0)
{
v___x_3016_ = v___y_3001_;
v_isShared_3017_ = v_isSharedCheck_3033_;
goto v_resetjp_3015_;
}
else
{
lean_inc(v_recursorMap_3014_);
lean_inc(v_noMDataExprs_3010_);
lean_inc(v_visitedConstants_3009_);
lean_inc(v_visitedExprs_3008_);
lean_inc(v_visitedLevels_3007_);
lean_inc(v_visitedNames_3006_);
lean_dec(v___y_3001_);
v___x_3016_ = lean_box(0);
v_isShared_3017_ = v_isSharedCheck_3033_;
goto v_resetjp_3015_;
}
v_resetjp_3015_:
{
lean_object* v_a_3018_; lean_object* v_toConstantVal_3019_; lean_object* v_name_3020_; lean_object* v_type_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3025_; 
v_a_3018_ = lean_array_uget_borrowed(v_as_2996_, v_i_2998_);
v_toConstantVal_3019_ = lean_ctor_get(v_a_3018_, 0);
v_name_3020_ = lean_ctor_get(v_toConstantVal_3019_, 0);
v_type_3021_ = lean_ctor_get(v_toConstantVal_3019_, 2);
v___x_3022_ = lean_box(0);
lean_inc(v_name_3020_);
v___x_3023_ = l_Lean_NameHashSet_insert(v_visitedConstants_3009_, v_name_3020_);
if (v_isShared_3017_ == 0)
{
lean_ctor_set(v___x_3016_, 3, v___x_3023_);
v___x_3025_ = v___x_3016_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v_visitedNames_3006_);
lean_ctor_set(v_reuseFailAlloc_3032_, 1, v_visitedLevels_3007_);
lean_ctor_set(v_reuseFailAlloc_3032_, 2, v_visitedExprs_3008_);
lean_ctor_set(v_reuseFailAlloc_3032_, 3, v___x_3023_);
lean_ctor_set(v_reuseFailAlloc_3032_, 4, v_noMDataExprs_3010_);
lean_ctor_set(v_reuseFailAlloc_3032_, 5, v_recursorMap_3014_);
lean_ctor_set_uint8(v_reuseFailAlloc_3032_, sizeof(void*)*6, v_exportMData_3011_);
lean_ctor_set_uint8(v_reuseFailAlloc_3032_, sizeof(void*)*6 + 1, v_exportUnsafe_3012_);
lean_ctor_set_uint8(v_reuseFailAlloc_3032_, sizeof(void*)*6 + 2, v_ignoreMissing_3013_);
v___x_3025_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
lean_object* v___x_3026_; 
lean_inc_ref(v_type_3021_);
v___x_3026_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3021_, v___y_3000_, v___x_3025_);
if (lean_obj_tag(v___x_3026_) == 0)
{
lean_object* v_a_3027_; lean_object* v_snd_3028_; size_t v___x_3029_; size_t v___x_3030_; 
v_a_3027_ = lean_ctor_get(v___x_3026_, 0);
lean_inc(v_a_3027_);
lean_dec_ref_known(v___x_3026_, 1);
v_snd_3028_ = lean_ctor_get(v_a_3027_, 1);
lean_inc(v_snd_3028_);
lean_dec(v_a_3027_);
v___x_3029_ = ((size_t)1ULL);
v___x_3030_ = lean_usize_add(v_i_2998_, v___x_3029_);
v_i_2998_ = v___x_3030_;
v_b_2999_ = v___x_3022_;
v___y_3001_ = v_snd_3028_;
goto _start;
}
else
{
return v___x_3026_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(lean_object* v_as_x27_3034_, lean_object* v_b_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_){
_start:
{
if (lean_obj_tag(v_as_x27_3034_) == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v_b_3035_);
lean_ctor_set(v___x_3039_, 1, v___y_3037_);
v___x_3040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3039_);
return v___x_3040_;
}
else
{
lean_object* v_head_3041_; lean_object* v_tail_3042_; lean_object* v_rhs_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
v_head_3041_ = lean_ctor_get(v_as_x27_3034_, 0);
v_tail_3042_ = lean_ctor_get(v_as_x27_3034_, 1);
v_rhs_3043_ = lean_ctor_get(v_head_3041_, 2);
v___x_3044_ = lean_box(0);
lean_inc_ref(v_rhs_3043_);
v___x_3045_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_rhs_3043_, v___y_3036_, v___y_3037_);
if (lean_obj_tag(v___x_3045_) == 0)
{
lean_object* v_a_3046_; lean_object* v_snd_3047_; 
v_a_3046_ = lean_ctor_get(v___x_3045_, 0);
lean_inc(v_a_3046_);
lean_dec_ref_known(v___x_3045_, 1);
v_snd_3047_ = lean_ctor_get(v_a_3046_, 1);
lean_inc(v_snd_3047_);
lean_dec(v_a_3046_);
v_as_x27_3034_ = v_tail_3042_;
v_b_3035_ = v___x_3044_;
v___y_3037_ = v_snd_3047_;
goto _start;
}
else
{
return v___x_3045_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(lean_object* v_as_3049_, size_t v_sz_3050_, size_t v_i_3051_, lean_object* v_b_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_){
_start:
{
uint8_t v___x_3056_; 
v___x_3056_ = lean_usize_dec_lt(v_i_3051_, v_sz_3050_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3057_, 0, v_b_3052_);
lean_ctor_set(v___x_3057_, 1, v___y_3054_);
v___x_3058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3057_);
return v___x_3058_;
}
else
{
lean_object* v_a_3059_; lean_object* v_rules_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; 
v_a_3059_ = lean_array_uget_borrowed(v_as_3049_, v_i_3051_);
v_rules_3060_ = lean_ctor_get(v_a_3059_, 6);
v___x_3061_ = lean_box(0);
v___x_3062_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_rules_3060_, v___x_3061_, v___y_3053_, v___y_3054_);
if (lean_obj_tag(v___x_3062_) == 0)
{
lean_object* v_a_3063_; lean_object* v_snd_3064_; size_t v___x_3065_; size_t v___x_3066_; 
v_a_3063_ = lean_ctor_get(v___x_3062_, 0);
lean_inc(v_a_3063_);
lean_dec_ref_known(v___x_3062_, 1);
v_snd_3064_ = lean_ctor_get(v_a_3063_, 1);
lean_inc(v_snd_3064_);
lean_dec(v_a_3063_);
v___x_3065_ = ((size_t)1ULL);
v___x_3066_ = lean_usize_add(v_i_3051_, v___x_3065_);
v_i_3051_ = v___x_3066_;
v_b_3052_ = v___x_3061_;
v___y_3054_ = v_snd_3064_;
goto _start;
}
else
{
return v___x_3062_;
}
}
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__0(void){
_start:
{
lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; 
v___x_3068_ = lean_box(0);
v___x_3069_ = lean_unsigned_to_nat(16u);
v___x_3070_ = lean_mk_array(v___x_3069_, v___x_3068_);
return v___x_3070_;
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__1(void){
_start:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
v___x_3071_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__0, &l_LeanExport_dumpExpr___closed__0_once, _init_l_LeanExport_dumpExpr___closed__0);
v___x_3072_ = lean_unsigned_to_nat(0u);
v___x_3073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3073_, 0, v___x_3072_);
lean_ctor_set(v___x_3073_, 1, v___x_3071_);
return v___x_3073_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(lean_object* v_a_3077_, lean_object* v_a_3078_){
_start:
{
lean_object* v_visitedConstants_3084_; lean_object* v_nat_3085_; uint8_t v___x_3086_; 
v_visitedConstants_3084_ = lean_ctor_get(v_a_3078_, 3);
v_nat_3085_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1));
v___x_3086_ = l_Lean_NameHashSet_contains(v_visitedConstants_3084_, v_nat_3085_);
if (v___x_3086_ == 0)
{
lean_object* v_env_3087_; lean_object* v___x_3088_; 
v_env_3087_ = lean_ctor_get(v_a_3077_, 0);
lean_inc_ref(v_env_3087_);
v___x_3088_ = l_Lean_Environment_find_x3f(v_env_3087_, v_nat_3085_, v___x_3086_);
if (lean_obj_tag(v___x_3088_) == 0)
{
goto v___jp_3080_;
}
else
{
lean_object* v___x_3089_; 
lean_dec_ref_known(v___x_3088_, 1);
v___x_3089_ = l_LeanExport_dumpConstant(v_nat_3085_, v_a_3077_, v_a_3078_);
return v___x_3089_;
}
}
else
{
goto v___jp_3080_;
}
v___jp_3080_:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; 
v___x_3081_ = lean_box(0);
v___x_3082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3082_, 0, v___x_3081_);
lean_ctor_set(v___x_3082_, 1, v_a_3078_);
v___x_3083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3082_);
return v___x_3083_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(lean_object* v_a_3110_, lean_object* v_a_3111_){
_start:
{
lean_object* v___x_3113_; lean_object* v___x_3114_; 
v___x_3113_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__8));
v___x_3114_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_3113_, v_a_3110_, v_a_3111_);
if (lean_obj_tag(v___x_3114_) == 0)
{
lean_object* v_a_3115_; lean_object* v_snd_3116_; lean_object* v___x_3117_; 
v_a_3115_ = lean_ctor_get(v___x_3114_, 0);
lean_inc(v_a_3115_);
lean_dec_ref_known(v___x_3114_, 1);
v_snd_3116_ = lean_ctor_get(v_a_3115_, 1);
lean_inc(v_snd_3116_);
lean_dec(v_a_3115_);
v___x_3117_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_3110_, v_snd_3116_);
return v___x_3117_;
}
else
{
return v___x_3114_;
}
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__1(void){
_start:
{
lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; 
v___x_3119_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_3120_ = lean_unsigned_to_nat(19u);
v___x_3121_ = lean_unsigned_to_nat(211u);
v___x_3122_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_3123_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3124_ = l_mkPanicMessageWithDecl(v___x_3123_, v___x_3122_, v___x_3121_, v___x_3120_, v___x_3119_);
return v___x_3124_;
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__3(void){
_start:
{
lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3126_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__2));
v___x_3127_ = lean_unsigned_to_nat(29u);
v___x_3128_ = lean_unsigned_to_nat(210u);
v___x_3129_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_3130_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3131_ = l_mkPanicMessageWithDecl(v___x_3130_, v___x_3129_, v___x_3128_, v___x_3127_, v___x_3126_);
return v___x_3131_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux(lean_object* v_e_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_){
_start:
{
lean_object* v___y_3137_; lean_object* v_visitedNames_3138_; lean_object* v_visitedLevels_3139_; lean_object* v_visitedExprs_3140_; lean_object* v_visitedConstants_3141_; lean_object* v_noMDataExprs_3142_; uint8_t v_exportMData_3143_; uint8_t v_exportUnsafe_3144_; uint8_t v_ignoreMissing_3145_; lean_object* v_recursorMap_3146_; lean_object* v_fst_3152_; lean_object* v_visitedNames_3153_; lean_object* v_visitedLevels_3154_; lean_object* v_visitedExprs_3155_; lean_object* v_visitedConstants_3156_; lean_object* v_noMDataExprs_3157_; uint8_t v_exportMData_3158_; uint8_t v_exportUnsafe_3159_; uint8_t v_ignoreMissing_3160_; lean_object* v_recursorMap_3161_; lean_object* v_fst_3181_; lean_object* v_snd_3182_; lean_object* v___y_3193_; 
if (lean_obj_tag(v_e_3132_) == 10)
{
lean_object* v_data_3205_; lean_object* v_expr_3206_; lean_object* v_visitedExprs_3207_; lean_object* v___x_3208_; 
v_data_3205_ = lean_ctor_get(v_e_3132_, 0);
v_expr_3206_ = lean_ctor_get(v_e_3132_, 1);
v_visitedExprs_3207_ = lean_ctor_get(v_a_3134_, 2);
v___x_3208_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3207_, v_e_3132_);
if (lean_obj_tag(v___x_3208_) == 1)
{
lean_object* v_val_3209_; lean_object* v___x_3211_; uint8_t v_isShared_3212_; uint8_t v_isSharedCheck_3217_; 
lean_dec_ref_known(v_e_3132_, 2);
v_val_3209_ = lean_ctor_get(v___x_3208_, 0);
v_isSharedCheck_3217_ = !lean_is_exclusive(v___x_3208_);
if (v_isSharedCheck_3217_ == 0)
{
v___x_3211_ = v___x_3208_;
v_isShared_3212_ = v_isSharedCheck_3217_;
goto v_resetjp_3210_;
}
else
{
lean_inc(v_val_3209_);
lean_dec(v___x_3208_);
v___x_3211_ = lean_box(0);
v_isShared_3212_ = v_isSharedCheck_3217_;
goto v_resetjp_3210_;
}
v_resetjp_3210_:
{
lean_object* v___x_3213_; lean_object* v___x_3215_; 
v___x_3213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3213_, 0, v_val_3209_);
lean_ctor_set(v___x_3213_, 1, v_a_3134_);
if (v_isShared_3212_ == 0)
{
lean_ctor_set_tag(v___x_3211_, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3213_);
v___x_3215_ = v___x_3211_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3216_; 
v_reuseFailAlloc_3216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3216_, 0, v___x_3213_);
v___x_3215_ = v_reuseFailAlloc_3216_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
return v___x_3215_;
}
}
}
else
{
lean_object* v___x_3218_; 
lean_dec(v___x_3208_);
lean_inc_ref(v_expr_3206_);
v___x_3218_ = l_LeanExport_dumpExprAux(v_expr_3206_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3218_) == 0)
{
lean_object* v_a_3219_; lean_object* v___x_3221_; uint8_t v_isShared_3222_; uint8_t v_isSharedCheck_3284_; 
v_a_3219_ = lean_ctor_get(v___x_3218_, 0);
v_isSharedCheck_3284_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3284_ == 0)
{
v___x_3221_ = v___x_3218_;
v_isShared_3222_ = v_isSharedCheck_3284_;
goto v_resetjp_3220_;
}
else
{
lean_inc(v_a_3219_);
lean_dec(v___x_3218_);
v___x_3221_ = lean_box(0);
v_isShared_3222_ = v_isSharedCheck_3284_;
goto v_resetjp_3220_;
}
v_resetjp_3220_:
{
lean_object* v_snd_3223_; lean_object* v_visitedExprs_3224_; lean_object* v_fst_3225_; lean_object* v___x_3227_; uint8_t v_isShared_3228_; uint8_t v_isSharedCheck_3282_; 
v_snd_3223_ = lean_ctor_get(v_a_3219_, 1);
lean_inc(v_snd_3223_);
v_visitedExprs_3224_ = lean_ctor_get(v_snd_3223_, 2);
lean_inc_ref(v_visitedExprs_3224_);
v_fst_3225_ = lean_ctor_get(v_a_3219_, 0);
v_isSharedCheck_3282_ = !lean_is_exclusive(v_a_3219_);
if (v_isSharedCheck_3282_ == 0)
{
lean_object* v_unused_3283_; 
v_unused_3283_ = lean_ctor_get(v_a_3219_, 1);
lean_dec(v_unused_3283_);
v___x_3227_ = v_a_3219_;
v_isShared_3228_ = v_isSharedCheck_3282_;
goto v_resetjp_3226_;
}
else
{
lean_inc(v_fst_3225_);
lean_dec(v_a_3219_);
v___x_3227_ = lean_box(0);
v_isShared_3228_ = v_isSharedCheck_3282_;
goto v_resetjp_3226_;
}
v_resetjp_3226_:
{
lean_object* v_visitedNames_3229_; lean_object* v_visitedLevels_3230_; lean_object* v_visitedConstants_3231_; lean_object* v_noMDataExprs_3232_; uint8_t v_exportMData_3233_; uint8_t v_exportUnsafe_3234_; uint8_t v_ignoreMissing_3235_; lean_object* v_recursorMap_3236_; lean_object* v___x_3238_; uint8_t v_isShared_3239_; uint8_t v_isSharedCheck_3280_; 
v_visitedNames_3229_ = lean_ctor_get(v_snd_3223_, 0);
v_visitedLevels_3230_ = lean_ctor_get(v_snd_3223_, 1);
v_visitedConstants_3231_ = lean_ctor_get(v_snd_3223_, 3);
v_noMDataExprs_3232_ = lean_ctor_get(v_snd_3223_, 4);
v_exportMData_3233_ = lean_ctor_get_uint8(v_snd_3223_, sizeof(void*)*6);
v_exportUnsafe_3234_ = lean_ctor_get_uint8(v_snd_3223_, sizeof(void*)*6 + 1);
v_ignoreMissing_3235_ = lean_ctor_get_uint8(v_snd_3223_, sizeof(void*)*6 + 2);
v_recursorMap_3236_ = lean_ctor_get(v_snd_3223_, 5);
v_isSharedCheck_3280_ = !lean_is_exclusive(v_snd_3223_);
if (v_isSharedCheck_3280_ == 0)
{
lean_object* v_unused_3281_; 
v_unused_3281_ = lean_ctor_get(v_snd_3223_, 2);
lean_dec(v_unused_3281_);
v___x_3238_ = v_snd_3223_;
v_isShared_3239_ = v_isSharedCheck_3280_;
goto v_resetjp_3237_;
}
else
{
lean_inc(v_recursorMap_3236_);
lean_inc(v_noMDataExprs_3232_);
lean_inc(v_visitedConstants_3231_);
lean_inc(v_visitedLevels_3230_);
lean_inc(v_visitedNames_3229_);
lean_dec(v_snd_3223_);
v___x_3238_ = lean_box(0);
v_isShared_3239_ = v_isSharedCheck_3280_;
goto v_resetjp_3237_;
}
v_resetjp_3237_:
{
lean_object* v_size_3240_; lean_object* v_visitedNames_3242_; lean_object* v_visitedLevels_3243_; lean_object* v_visitedExprs_3244_; lean_object* v_visitedConstants_3245_; lean_object* v_noMDataExprs_3246_; uint8_t v_exportMData_3247_; uint8_t v_exportUnsafe_3248_; uint8_t v_ignoreMissing_3249_; lean_object* v_recursorMap_3250_; lean_object* v_out_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; uint8_t v___x_3270_; 
v_size_3240_ = lean_ctor_get(v_visitedExprs_3224_, 0);
lean_inc(v_size_3240_);
v_out_3261_ = lean_ctor_get(v_a_3133_, 1);
lean_inc(v_data_3205_);
v___x_3262_ = l___private_LeanExport_Basic_0__Lean_KVMap_toJson(v_data_3205_);
v___x_3263_ = l_Lean_Json_compress(v___x_3262_);
v___x_3264_ = lean_st_ref_take(v_out_3261_);
v___x_3265_ = l_LeanExport_Scan_writeMdataLine(v_size_3240_, v___x_3263_, v_fst_3225_, v___x_3264_);
lean_dec(v_fst_3225_);
lean_dec_ref(v___x_3263_);
v___x_3266_ = lean_st_ref_put(v_out_3261_, v___x_3265_);
v___x_3267_ = lean_st_ref_get(v_out_3261_);
v___x_3268_ = lean_unsigned_to_nat(1048576u);
v___x_3269_ = lean_byte_array_size(v___x_3267_);
lean_dec(v___x_3267_);
v___x_3270_ = lean_nat_dec_le(v___x_3268_, v___x_3269_);
if (v___x_3270_ == 0)
{
v_visitedNames_3242_ = v_visitedNames_3229_;
v_visitedLevels_3243_ = v_visitedLevels_3230_;
v_visitedExprs_3244_ = v_visitedExprs_3224_;
v_visitedConstants_3245_ = v_visitedConstants_3231_;
v_noMDataExprs_3246_ = v_noMDataExprs_3232_;
v_exportMData_3247_ = v_exportMData_3233_;
v_exportUnsafe_3248_ = v_exportUnsafe_3234_;
v_ignoreMissing_3249_ = v_ignoreMissing_3235_;
v_recursorMap_3250_ = v_recursorMap_3236_;
goto v___jp_3241_;
}
else
{
lean_object* v___x_3271_; 
v___x_3271_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_3261_);
if (lean_obj_tag(v___x_3271_) == 0)
{
lean_dec_ref_known(v___x_3271_, 1);
v_visitedNames_3242_ = v_visitedNames_3229_;
v_visitedLevels_3243_ = v_visitedLevels_3230_;
v_visitedExprs_3244_ = v_visitedExprs_3224_;
v_visitedConstants_3245_ = v_visitedConstants_3231_;
v_noMDataExprs_3246_ = v_noMDataExprs_3232_;
v_exportMData_3247_ = v_exportMData_3233_;
v_exportUnsafe_3248_ = v_exportUnsafe_3234_;
v_ignoreMissing_3249_ = v_ignoreMissing_3235_;
v_recursorMap_3250_ = v_recursorMap_3236_;
goto v___jp_3241_;
}
else
{
lean_object* v_a_3272_; lean_object* v___x_3274_; uint8_t v_isShared_3275_; uint8_t v_isSharedCheck_3279_; 
lean_dec(v_size_3240_);
lean_del_object(v___x_3238_);
lean_dec(v_recursorMap_3236_);
lean_dec_ref(v_noMDataExprs_3232_);
lean_dec_ref(v_visitedConstants_3231_);
lean_dec_ref(v_visitedLevels_3230_);
lean_dec_ref(v_visitedNames_3229_);
lean_del_object(v___x_3227_);
lean_dec_ref(v_visitedExprs_3224_);
lean_del_object(v___x_3221_);
lean_dec_ref_known(v_e_3132_, 2);
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
v_isSharedCheck_3279_ = !lean_is_exclusive(v___x_3271_);
if (v_isSharedCheck_3279_ == 0)
{
v___x_3274_ = v___x_3271_;
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
else
{
lean_inc(v_a_3272_);
lean_dec(v___x_3271_);
v___x_3274_ = lean_box(0);
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
v_resetjp_3273_:
{
lean_object* v___x_3277_; 
if (v_isShared_3275_ == 0)
{
v___x_3277_ = v___x_3274_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_a_3272_);
v___x_3277_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
return v___x_3277_;
}
}
}
}
v___jp_3241_:
{
lean_object* v___x_3251_; lean_object* v___x_3253_; 
lean_inc(v_size_3240_);
v___x_3251_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_3244_, v_e_3132_, v_size_3240_);
if (v_isShared_3239_ == 0)
{
lean_ctor_set(v___x_3238_, 5, v_recursorMap_3250_);
lean_ctor_set(v___x_3238_, 4, v_noMDataExprs_3246_);
lean_ctor_set(v___x_3238_, 3, v_visitedConstants_3245_);
lean_ctor_set(v___x_3238_, 2, v___x_3251_);
lean_ctor_set(v___x_3238_, 1, v_visitedLevels_3243_);
lean_ctor_set(v___x_3238_, 0, v_visitedNames_3242_);
v___x_3253_ = v___x_3238_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v_visitedNames_3242_);
lean_ctor_set(v_reuseFailAlloc_3260_, 1, v_visitedLevels_3243_);
lean_ctor_set(v_reuseFailAlloc_3260_, 2, v___x_3251_);
lean_ctor_set(v_reuseFailAlloc_3260_, 3, v_visitedConstants_3245_);
lean_ctor_set(v_reuseFailAlloc_3260_, 4, v_noMDataExprs_3246_);
lean_ctor_set(v_reuseFailAlloc_3260_, 5, v_recursorMap_3250_);
v___x_3253_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
lean_object* v___x_3255_; 
lean_ctor_set_uint8(v___x_3253_, sizeof(void*)*6, v_exportMData_3247_);
lean_ctor_set_uint8(v___x_3253_, sizeof(void*)*6 + 1, v_exportUnsafe_3248_);
lean_ctor_set_uint8(v___x_3253_, sizeof(void*)*6 + 2, v_ignoreMissing_3249_);
if (v_isShared_3228_ == 0)
{
lean_ctor_set(v___x_3227_, 1, v___x_3253_);
lean_ctor_set(v___x_3227_, 0, v_size_3240_);
v___x_3255_ = v___x_3227_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_size_3240_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v___x_3253_);
v___x_3255_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3257_; 
if (v_isShared_3222_ == 0)
{
lean_ctor_set(v___x_3221_, 0, v___x_3255_);
v___x_3257_ = v___x_3221_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3255_);
v___x_3257_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
return v___x_3257_;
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
lean_dec_ref_known(v_e_3132_, 2);
return v___x_3218_;
}
}
}
else
{
lean_object* v_visitedNames_3285_; lean_object* v_visitedLevels_3286_; lean_object* v_visitedExprs_3287_; lean_object* v_visitedConstants_3288_; lean_object* v_noMDataExprs_3289_; uint8_t v_exportMData_3290_; uint8_t v_exportUnsafe_3291_; uint8_t v_ignoreMissing_3292_; lean_object* v_recursorMap_3293_; lean_object* v___x_3294_; 
v_visitedNames_3285_ = lean_ctor_get(v_a_3134_, 0);
v_visitedLevels_3286_ = lean_ctor_get(v_a_3134_, 1);
v_visitedExprs_3287_ = lean_ctor_get(v_a_3134_, 2);
v_visitedConstants_3288_ = lean_ctor_get(v_a_3134_, 3);
v_noMDataExprs_3289_ = lean_ctor_get(v_a_3134_, 4);
v_exportMData_3290_ = lean_ctor_get_uint8(v_a_3134_, sizeof(void*)*6);
v_exportUnsafe_3291_ = lean_ctor_get_uint8(v_a_3134_, sizeof(void*)*6 + 1);
v_ignoreMissing_3292_ = lean_ctor_get_uint8(v_a_3134_, sizeof(void*)*6 + 2);
v_recursorMap_3293_ = lean_ctor_get(v_a_3134_, 5);
v___x_3294_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3287_, v_e_3132_);
if (lean_obj_tag(v___x_3294_) == 1)
{
lean_object* v_val_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3303_; 
lean_dec_ref(v_e_3132_);
v_val_3295_ = lean_ctor_get(v___x_3294_, 0);
v_isSharedCheck_3303_ = !lean_is_exclusive(v___x_3294_);
if (v_isSharedCheck_3303_ == 0)
{
v___x_3297_ = v___x_3294_;
v_isShared_3298_ = v_isSharedCheck_3303_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_val_3295_);
lean_dec(v___x_3294_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3303_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3299_; lean_object* v___x_3301_; 
v___x_3299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3299_, 0, v_val_3295_);
lean_ctor_set(v___x_3299_, 1, v_a_3134_);
if (v_isShared_3298_ == 0)
{
lean_ctor_set_tag(v___x_3297_, 0);
lean_ctor_set(v___x_3297_, 0, v___x_3299_);
v___x_3301_ = v___x_3297_;
goto v_reusejp_3300_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v___x_3299_);
v___x_3301_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3300_;
}
v_reusejp_3300_:
{
return v___x_3301_;
}
}
}
else
{
lean_dec(v___x_3294_);
switch(lean_obj_tag(v_e_3132_))
{
case 0:
{
lean_object* v_deBruijnIndex_3304_; lean_object* v___x_3305_; 
lean_inc(v_recursorMap_3293_);
lean_inc_ref(v_noMDataExprs_3289_);
lean_inc_ref(v_visitedConstants_3288_);
lean_inc_ref(v_visitedExprs_3287_);
lean_inc_ref(v_visitedLevels_3286_);
lean_inc_ref(v_visitedNames_3285_);
lean_dec_ref(v_a_3134_);
v_deBruijnIndex_3304_ = lean_ctor_get(v_e_3132_, 0);
lean_inc(v_deBruijnIndex_3304_);
v___x_3305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3305_, 0, v_deBruijnIndex_3304_);
v_fst_3152_ = v___x_3305_;
v_visitedNames_3153_ = v_visitedNames_3285_;
v_visitedLevels_3154_ = v_visitedLevels_3286_;
v_visitedExprs_3155_ = v_visitedExprs_3287_;
v_visitedConstants_3156_ = v_visitedConstants_3288_;
v_noMDataExprs_3157_ = v_noMDataExprs_3289_;
v_exportMData_3158_ = v_exportMData_3290_;
v_exportUnsafe_3159_ = v_exportUnsafe_3291_;
v_ignoreMissing_3160_ = v_ignoreMissing_3292_;
v_recursorMap_3161_ = v_recursorMap_3293_;
goto v___jp_3151_;
}
case 3:
{
lean_object* v_u_3306_; lean_object* v___x_3307_; 
v_u_3306_ = lean_ctor_get(v_e_3132_, 0);
lean_inc(v_u_3306_);
v___x_3307_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_u_3306_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3307_) == 0)
{
lean_object* v_a_3308_; lean_object* v___x_3310_; uint8_t v_isShared_3311_; uint8_t v_isSharedCheck_3317_; 
v_a_3308_ = lean_ctor_get(v___x_3307_, 0);
v_isSharedCheck_3317_ = !lean_is_exclusive(v___x_3307_);
if (v_isSharedCheck_3317_ == 0)
{
v___x_3310_ = v___x_3307_;
v_isShared_3311_ = v_isSharedCheck_3317_;
goto v_resetjp_3309_;
}
else
{
lean_inc(v_a_3308_);
lean_dec(v___x_3307_);
v___x_3310_ = lean_box(0);
v_isShared_3311_ = v_isSharedCheck_3317_;
goto v_resetjp_3309_;
}
v_resetjp_3309_:
{
lean_object* v_fst_3312_; lean_object* v_snd_3313_; lean_object* v___x_3315_; 
v_fst_3312_ = lean_ctor_get(v_a_3308_, 0);
lean_inc(v_fst_3312_);
v_snd_3313_ = lean_ctor_get(v_a_3308_, 1);
lean_inc(v_snd_3313_);
lean_dec(v_a_3308_);
if (v_isShared_3311_ == 0)
{
lean_ctor_set_tag(v___x_3310_, 1);
lean_ctor_set(v___x_3310_, 0, v_fst_3312_);
v___x_3315_ = v___x_3310_;
goto v_reusejp_3314_;
}
else
{
lean_object* v_reuseFailAlloc_3316_; 
v_reuseFailAlloc_3316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3316_, 0, v_fst_3312_);
v___x_3315_ = v_reuseFailAlloc_3316_;
goto v_reusejp_3314_;
}
v_reusejp_3314_:
{
v_fst_3181_ = v___x_3315_;
v_snd_3182_ = v_snd_3313_;
goto v___jp_3180_;
}
}
}
else
{
lean_dec_ref_known(v_e_3132_, 1);
return v___x_3307_;
}
}
case 4:
{
lean_object* v_declName_3318_; lean_object* v_us_3319_; lean_object* v___x_3320_; 
v_declName_3318_ = lean_ctor_get(v_e_3132_, 0);
v_us_3319_ = lean_ctor_get(v_e_3132_, 1);
lean_inc(v_declName_3318_);
v___x_3320_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3318_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3320_) == 0)
{
lean_object* v_a_3321_; lean_object* v_fst_3322_; lean_object* v_snd_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; 
v_a_3321_ = lean_ctor_get(v___x_3320_, 0);
lean_inc(v_a_3321_);
lean_dec_ref_known(v___x_3320_, 1);
v_fst_3322_ = lean_ctor_get(v_a_3321_, 0);
lean_inc(v_fst_3322_);
v_snd_3323_ = lean_ctor_get(v_a_3321_, 1);
lean_inc(v_snd_3323_);
lean_dec(v_a_3321_);
v___x_3324_ = lean_box(0);
lean_inc(v_us_3319_);
v___x_3325_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_us_3319_, v___x_3324_, v_a_3133_, v_snd_3323_);
if (lean_obj_tag(v___x_3325_) == 0)
{
lean_object* v_a_3326_; lean_object* v_fst_3327_; lean_object* v_snd_3328_; lean_object* v___x_3330_; uint8_t v_isShared_3331_; uint8_t v_isSharedCheck_3335_; 
v_a_3326_ = lean_ctor_get(v___x_3325_, 0);
lean_inc(v_a_3326_);
lean_dec_ref_known(v___x_3325_, 1);
v_fst_3327_ = lean_ctor_get(v_a_3326_, 0);
v_snd_3328_ = lean_ctor_get(v_a_3326_, 1);
v_isSharedCheck_3335_ = !lean_is_exclusive(v_a_3326_);
if (v_isSharedCheck_3335_ == 0)
{
v___x_3330_ = v_a_3326_;
v_isShared_3331_ = v_isSharedCheck_3335_;
goto v_resetjp_3329_;
}
else
{
lean_inc(v_snd_3328_);
lean_inc(v_fst_3327_);
lean_dec(v_a_3326_);
v___x_3330_ = lean_box(0);
v_isShared_3331_ = v_isSharedCheck_3335_;
goto v_resetjp_3329_;
}
v_resetjp_3329_:
{
lean_object* v___x_3333_; 
if (v_isShared_3331_ == 0)
{
lean_ctor_set_tag(v___x_3330_, 2);
lean_ctor_set(v___x_3330_, 1, v_fst_3327_);
lean_ctor_set(v___x_3330_, 0, v_fst_3322_);
v___x_3333_ = v___x_3330_;
goto v_reusejp_3332_;
}
else
{
lean_object* v_reuseFailAlloc_3334_; 
v_reuseFailAlloc_3334_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3334_, 0, v_fst_3322_);
lean_ctor_set(v_reuseFailAlloc_3334_, 1, v_fst_3327_);
v___x_3333_ = v_reuseFailAlloc_3334_;
goto v_reusejp_3332_;
}
v_reusejp_3332_:
{
v_fst_3181_ = v___x_3333_;
v_snd_3182_ = v_snd_3328_;
goto v___jp_3180_;
}
}
}
else
{
lean_object* v_a_3336_; lean_object* v___x_3338_; uint8_t v_isShared_3339_; uint8_t v_isSharedCheck_3343_; 
lean_dec(v_fst_3322_);
lean_dec_ref_known(v_e_3132_, 2);
v_a_3336_ = lean_ctor_get(v___x_3325_, 0);
v_isSharedCheck_3343_ = !lean_is_exclusive(v___x_3325_);
if (v_isSharedCheck_3343_ == 0)
{
v___x_3338_ = v___x_3325_;
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
else
{
lean_inc(v_a_3336_);
lean_dec(v___x_3325_);
v___x_3338_ = lean_box(0);
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
v_resetjp_3337_:
{
lean_object* v___x_3341_; 
if (v_isShared_3339_ == 0)
{
v___x_3341_ = v___x_3338_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v_a_3336_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
return v___x_3341_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3132_, 2);
return v___x_3320_;
}
}
case 5:
{
lean_object* v_fn_3344_; lean_object* v_arg_3345_; lean_object* v___x_3346_; 
v_fn_3344_ = lean_ctor_get(v_e_3132_, 0);
v_arg_3345_ = lean_ctor_get(v_e_3132_, 1);
lean_inc_ref(v_fn_3344_);
v___x_3346_ = l_LeanExport_dumpExprAux(v_fn_3344_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3346_) == 0)
{
lean_object* v_a_3347_; lean_object* v_fst_3348_; lean_object* v_snd_3349_; lean_object* v___x_3350_; 
v_a_3347_ = lean_ctor_get(v___x_3346_, 0);
lean_inc(v_a_3347_);
lean_dec_ref_known(v___x_3346_, 1);
v_fst_3348_ = lean_ctor_get(v_a_3347_, 0);
lean_inc(v_fst_3348_);
v_snd_3349_ = lean_ctor_get(v_a_3347_, 1);
lean_inc(v_snd_3349_);
lean_dec(v_a_3347_);
lean_inc_ref(v_arg_3345_);
v___x_3350_ = l_LeanExport_dumpExprAux(v_arg_3345_, v_a_3133_, v_snd_3349_);
if (lean_obj_tag(v___x_3350_) == 0)
{
lean_object* v_a_3351_; lean_object* v_fst_3352_; lean_object* v_snd_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3360_; 
v_a_3351_ = lean_ctor_get(v___x_3350_, 0);
lean_inc(v_a_3351_);
lean_dec_ref_known(v___x_3350_, 1);
v_fst_3352_ = lean_ctor_get(v_a_3351_, 0);
v_snd_3353_ = lean_ctor_get(v_a_3351_, 1);
v_isSharedCheck_3360_ = !lean_is_exclusive(v_a_3351_);
if (v_isSharedCheck_3360_ == 0)
{
v___x_3355_ = v_a_3351_;
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_snd_3353_);
lean_inc(v_fst_3352_);
lean_dec(v_a_3351_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3358_; 
if (v_isShared_3356_ == 0)
{
lean_ctor_set_tag(v___x_3355_, 3);
lean_ctor_set(v___x_3355_, 1, v_fst_3352_);
lean_ctor_set(v___x_3355_, 0, v_fst_3348_);
v___x_3358_ = v___x_3355_;
goto v_reusejp_3357_;
}
else
{
lean_object* v_reuseFailAlloc_3359_; 
v_reuseFailAlloc_3359_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3359_, 0, v_fst_3348_);
lean_ctor_set(v_reuseFailAlloc_3359_, 1, v_fst_3352_);
v___x_3358_ = v_reuseFailAlloc_3359_;
goto v_reusejp_3357_;
}
v_reusejp_3357_:
{
v_fst_3181_ = v___x_3358_;
v_snd_3182_ = v_snd_3353_;
goto v___jp_3180_;
}
}
}
else
{
lean_dec(v_fst_3348_);
lean_dec_ref_known(v_e_3132_, 2);
return v___x_3350_;
}
}
else
{
lean_dec_ref_known(v_e_3132_, 2);
return v___x_3346_;
}
}
case 6:
{
lean_object* v_binderName_3361_; lean_object* v_binderType_3362_; lean_object* v_body_3363_; uint8_t v_binderInfo_3364_; lean_object* v___x_3365_; 
v_binderName_3361_ = lean_ctor_get(v_e_3132_, 0);
v_binderType_3362_ = lean_ctor_get(v_e_3132_, 1);
v_body_3363_ = lean_ctor_get(v_e_3132_, 2);
v_binderInfo_3364_ = lean_ctor_get_uint8(v_e_3132_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3361_);
v___x_3365_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3361_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v_fst_3367_; lean_object* v_snd_3368_; lean_object* v___x_3369_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc(v_a_3366_);
lean_dec_ref_known(v___x_3365_, 1);
v_fst_3367_ = lean_ctor_get(v_a_3366_, 0);
lean_inc(v_fst_3367_);
v_snd_3368_ = lean_ctor_get(v_a_3366_, 1);
lean_inc(v_snd_3368_);
lean_dec(v_a_3366_);
lean_inc_ref(v_binderType_3362_);
v___x_3369_ = l_LeanExport_dumpExprAux(v_binderType_3362_, v_a_3133_, v_snd_3368_);
if (lean_obj_tag(v___x_3369_) == 0)
{
lean_object* v_a_3370_; lean_object* v_fst_3371_; lean_object* v_snd_3372_; lean_object* v___x_3373_; 
v_a_3370_ = lean_ctor_get(v___x_3369_, 0);
lean_inc(v_a_3370_);
lean_dec_ref_known(v___x_3369_, 1);
v_fst_3371_ = lean_ctor_get(v_a_3370_, 0);
lean_inc(v_fst_3371_);
v_snd_3372_ = lean_ctor_get(v_a_3370_, 1);
lean_inc(v_snd_3372_);
lean_dec(v_a_3370_);
lean_inc_ref(v_body_3363_);
v___x_3373_ = l_LeanExport_dumpExprAux(v_body_3363_, v_a_3133_, v_snd_3372_);
if (lean_obj_tag(v___x_3373_) == 0)
{
lean_object* v_a_3374_; lean_object* v_fst_3375_; lean_object* v_snd_3376_; uint8_t v___x_3377_; lean_object* v___x_3378_; 
v_a_3374_ = lean_ctor_get(v___x_3373_, 0);
lean_inc(v_a_3374_);
lean_dec_ref_known(v___x_3373_, 1);
v_fst_3375_ = lean_ctor_get(v_a_3374_, 0);
lean_inc(v_fst_3375_);
v_snd_3376_ = lean_ctor_get(v_a_3374_, 1);
lean_inc(v_snd_3376_);
lean_dec(v_a_3374_);
v___x_3377_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3364_);
v___x_3378_ = lean_alloc_ctor(4, 3, 1);
lean_ctor_set(v___x_3378_, 0, v_fst_3367_);
lean_ctor_set(v___x_3378_, 1, v_fst_3371_);
lean_ctor_set(v___x_3378_, 2, v_fst_3375_);
lean_ctor_set_uint8(v___x_3378_, sizeof(void*)*3, v___x_3377_);
v_fst_3181_ = v___x_3378_;
v_snd_3182_ = v_snd_3376_;
goto v___jp_3180_;
}
else
{
lean_dec(v_fst_3371_);
lean_dec(v_fst_3367_);
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3373_;
}
}
else
{
lean_dec(v_fst_3367_);
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3369_;
}
}
else
{
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3365_;
}
}
case 7:
{
lean_object* v_binderName_3379_; lean_object* v_binderType_3380_; lean_object* v_body_3381_; uint8_t v_binderInfo_3382_; lean_object* v___x_3383_; 
v_binderName_3379_ = lean_ctor_get(v_e_3132_, 0);
v_binderType_3380_ = lean_ctor_get(v_e_3132_, 1);
v_body_3381_ = lean_ctor_get(v_e_3132_, 2);
v_binderInfo_3382_ = lean_ctor_get_uint8(v_e_3132_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3379_);
v___x_3383_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3379_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3383_) == 0)
{
lean_object* v_a_3384_; lean_object* v_fst_3385_; lean_object* v_snd_3386_; lean_object* v___x_3387_; 
v_a_3384_ = lean_ctor_get(v___x_3383_, 0);
lean_inc(v_a_3384_);
lean_dec_ref_known(v___x_3383_, 1);
v_fst_3385_ = lean_ctor_get(v_a_3384_, 0);
lean_inc(v_fst_3385_);
v_snd_3386_ = lean_ctor_get(v_a_3384_, 1);
lean_inc(v_snd_3386_);
lean_dec(v_a_3384_);
lean_inc_ref(v_binderType_3380_);
v___x_3387_ = l_LeanExport_dumpExprAux(v_binderType_3380_, v_a_3133_, v_snd_3386_);
if (lean_obj_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v_fst_3389_; lean_object* v_snd_3390_; lean_object* v___x_3391_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3388_);
lean_dec_ref_known(v___x_3387_, 1);
v_fst_3389_ = lean_ctor_get(v_a_3388_, 0);
lean_inc(v_fst_3389_);
v_snd_3390_ = lean_ctor_get(v_a_3388_, 1);
lean_inc(v_snd_3390_);
lean_dec(v_a_3388_);
lean_inc_ref(v_body_3381_);
v___x_3391_ = l_LeanExport_dumpExprAux(v_body_3381_, v_a_3133_, v_snd_3390_);
if (lean_obj_tag(v___x_3391_) == 0)
{
lean_object* v_a_3392_; lean_object* v_fst_3393_; lean_object* v_snd_3394_; uint8_t v___x_3395_; lean_object* v___x_3396_; 
v_a_3392_ = lean_ctor_get(v___x_3391_, 0);
lean_inc(v_a_3392_);
lean_dec_ref_known(v___x_3391_, 1);
v_fst_3393_ = lean_ctor_get(v_a_3392_, 0);
lean_inc(v_fst_3393_);
v_snd_3394_ = lean_ctor_get(v_a_3392_, 1);
lean_inc(v_snd_3394_);
lean_dec(v_a_3392_);
v___x_3395_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3382_);
v___x_3396_ = lean_alloc_ctor(5, 3, 1);
lean_ctor_set(v___x_3396_, 0, v_fst_3385_);
lean_ctor_set(v___x_3396_, 1, v_fst_3389_);
lean_ctor_set(v___x_3396_, 2, v_fst_3393_);
lean_ctor_set_uint8(v___x_3396_, sizeof(void*)*3, v___x_3395_);
v_fst_3181_ = v___x_3396_;
v_snd_3182_ = v_snd_3394_;
goto v___jp_3180_;
}
else
{
lean_dec(v_fst_3389_);
lean_dec(v_fst_3385_);
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3391_;
}
}
else
{
lean_dec(v_fst_3385_);
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3387_;
}
}
else
{
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3383_;
}
}
case 8:
{
lean_object* v_declName_3397_; lean_object* v_type_3398_; lean_object* v_value_3399_; lean_object* v_body_3400_; uint8_t v_nondep_3401_; lean_object* v___x_3402_; 
v_declName_3397_ = lean_ctor_get(v_e_3132_, 0);
v_type_3398_ = lean_ctor_get(v_e_3132_, 1);
v_value_3399_ = lean_ctor_get(v_e_3132_, 2);
v_body_3400_ = lean_ctor_get(v_e_3132_, 3);
v_nondep_3401_ = lean_ctor_get_uint8(v_e_3132_, sizeof(void*)*4 + 8);
lean_inc(v_declName_3397_);
v___x_3402_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3397_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3402_) == 0)
{
lean_object* v_a_3403_; lean_object* v_fst_3404_; lean_object* v_snd_3405_; lean_object* v___x_3406_; 
v_a_3403_ = lean_ctor_get(v___x_3402_, 0);
lean_inc(v_a_3403_);
lean_dec_ref_known(v___x_3402_, 1);
v_fst_3404_ = lean_ctor_get(v_a_3403_, 0);
lean_inc(v_fst_3404_);
v_snd_3405_ = lean_ctor_get(v_a_3403_, 1);
lean_inc(v_snd_3405_);
lean_dec(v_a_3403_);
lean_inc_ref(v_type_3398_);
v___x_3406_ = l_LeanExport_dumpExprAux(v_type_3398_, v_a_3133_, v_snd_3405_);
if (lean_obj_tag(v___x_3406_) == 0)
{
lean_object* v_a_3407_; lean_object* v_fst_3408_; lean_object* v_snd_3409_; lean_object* v___x_3410_; 
v_a_3407_ = lean_ctor_get(v___x_3406_, 0);
lean_inc(v_a_3407_);
lean_dec_ref_known(v___x_3406_, 1);
v_fst_3408_ = lean_ctor_get(v_a_3407_, 0);
lean_inc(v_fst_3408_);
v_snd_3409_ = lean_ctor_get(v_a_3407_, 1);
lean_inc(v_snd_3409_);
lean_dec(v_a_3407_);
lean_inc_ref(v_value_3399_);
v___x_3410_ = l_LeanExport_dumpExprAux(v_value_3399_, v_a_3133_, v_snd_3409_);
if (lean_obj_tag(v___x_3410_) == 0)
{
lean_object* v_a_3411_; lean_object* v_fst_3412_; lean_object* v_snd_3413_; lean_object* v___x_3414_; 
v_a_3411_ = lean_ctor_get(v___x_3410_, 0);
lean_inc(v_a_3411_);
lean_dec_ref_known(v___x_3410_, 1);
v_fst_3412_ = lean_ctor_get(v_a_3411_, 0);
lean_inc(v_fst_3412_);
v_snd_3413_ = lean_ctor_get(v_a_3411_, 1);
lean_inc(v_snd_3413_);
lean_dec(v_a_3411_);
lean_inc_ref(v_body_3400_);
v___x_3414_ = l_LeanExport_dumpExprAux(v_body_3400_, v_a_3133_, v_snd_3413_);
if (lean_obj_tag(v___x_3414_) == 0)
{
lean_object* v_a_3415_; lean_object* v_fst_3416_; lean_object* v_snd_3417_; lean_object* v___x_3418_; 
v_a_3415_ = lean_ctor_get(v___x_3414_, 0);
lean_inc(v_a_3415_);
lean_dec_ref_known(v___x_3414_, 1);
v_fst_3416_ = lean_ctor_get(v_a_3415_, 0);
lean_inc(v_fst_3416_);
v_snd_3417_ = lean_ctor_get(v_a_3415_, 1);
lean_inc(v_snd_3417_);
lean_dec(v_a_3415_);
v___x_3418_ = lean_alloc_ctor(6, 4, 1);
lean_ctor_set(v___x_3418_, 0, v_fst_3404_);
lean_ctor_set(v___x_3418_, 1, v_fst_3408_);
lean_ctor_set(v___x_3418_, 2, v_fst_3412_);
lean_ctor_set(v___x_3418_, 3, v_fst_3416_);
lean_ctor_set_uint8(v___x_3418_, sizeof(void*)*4, v_nondep_3401_);
v_fst_3181_ = v___x_3418_;
v_snd_3182_ = v_snd_3417_;
goto v___jp_3180_;
}
else
{
lean_dec(v_fst_3412_);
lean_dec(v_fst_3408_);
lean_dec(v_fst_3404_);
lean_dec_ref_known(v_e_3132_, 4);
return v___x_3414_;
}
}
else
{
lean_dec(v_fst_3408_);
lean_dec(v_fst_3404_);
lean_dec_ref_known(v_e_3132_, 4);
return v___x_3410_;
}
}
else
{
lean_dec(v_fst_3404_);
lean_dec_ref_known(v_e_3132_, 4);
return v___x_3406_;
}
}
else
{
lean_dec_ref_known(v_e_3132_, 4);
return v___x_3402_;
}
}
case 9:
{
lean_object* v_a_3419_; 
v_a_3419_ = lean_ctor_get(v_e_3132_, 0);
lean_inc_ref(v_a_3419_);
switch(lean_obj_tag(v_a_3419_))
{
case 0:
{
lean_object* v_val_3420_; lean_object* v___x_3422_; uint8_t v_isShared_3423_; uint8_t v_isSharedCheck_3438_; 
v_val_3420_ = lean_ctor_get(v_a_3419_, 0);
v_isSharedCheck_3438_ = !lean_is_exclusive(v_a_3419_);
if (v_isSharedCheck_3438_ == 0)
{
v___x_3422_ = v_a_3419_;
v_isShared_3423_ = v_isSharedCheck_3438_;
goto v_resetjp_3421_;
}
else
{
lean_inc(v_val_3420_);
lean_dec(v_a_3419_);
v___x_3422_ = lean_box(0);
v_isShared_3423_ = v_isSharedCheck_3438_;
goto v_resetjp_3421_;
}
v_resetjp_3421_:
{
lean_object* v___x_3424_; 
v___x_3424_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3424_) == 0)
{
lean_object* v_a_3425_; lean_object* v_snd_3426_; lean_object* v___x_3428_; 
v_a_3425_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_a_3425_);
lean_dec_ref_known(v___x_3424_, 1);
v_snd_3426_ = lean_ctor_get(v_a_3425_, 1);
lean_inc(v_snd_3426_);
lean_dec(v_a_3425_);
if (v_isShared_3423_ == 0)
{
lean_ctor_set_tag(v___x_3422_, 8);
v___x_3428_ = v___x_3422_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v_val_3420_);
v___x_3428_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
v_fst_3181_ = v___x_3428_;
v_snd_3182_ = v_snd_3426_;
goto v___jp_3180_;
}
}
else
{
lean_object* v_a_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3437_; 
lean_del_object(v___x_3422_);
lean_dec(v_val_3420_);
lean_dec_ref_known(v_e_3132_, 1);
v_a_3430_ = lean_ctor_get(v___x_3424_, 0);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3424_);
if (v_isSharedCheck_3437_ == 0)
{
v___x_3432_ = v___x_3424_;
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_a_3430_);
lean_dec(v___x_3424_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___x_3435_; 
if (v_isShared_3433_ == 0)
{
v___x_3435_ = v___x_3432_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v_a_3430_);
v___x_3435_ = v_reuseFailAlloc_3436_;
goto v_reusejp_3434_;
}
v_reusejp_3434_:
{
return v___x_3435_;
}
}
}
}
}
case 1:
{
lean_object* v_val_3439_; lean_object* v___x_3441_; uint8_t v_isShared_3442_; uint8_t v_isSharedCheck_3457_; 
v_val_3439_ = lean_ctor_get(v_a_3419_, 0);
v_isSharedCheck_3457_ = !lean_is_exclusive(v_a_3419_);
if (v_isSharedCheck_3457_ == 0)
{
v___x_3441_ = v_a_3419_;
v_isShared_3442_ = v_isSharedCheck_3457_;
goto v_resetjp_3440_;
}
else
{
lean_inc(v_val_3439_);
lean_dec(v_a_3419_);
v___x_3441_ = lean_box(0);
v_isShared_3442_ = v_isSharedCheck_3457_;
goto v_resetjp_3440_;
}
v_resetjp_3440_:
{
lean_object* v___x_3443_; 
v___x_3443_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3443_) == 0)
{
lean_object* v_a_3444_; lean_object* v_snd_3445_; lean_object* v___x_3447_; 
v_a_3444_ = lean_ctor_get(v___x_3443_, 0);
lean_inc(v_a_3444_);
lean_dec_ref_known(v___x_3443_, 1);
v_snd_3445_ = lean_ctor_get(v_a_3444_, 1);
lean_inc(v_snd_3445_);
lean_dec(v_a_3444_);
if (v_isShared_3442_ == 0)
{
lean_ctor_set_tag(v___x_3441_, 9);
v___x_3447_ = v___x_3441_;
goto v_reusejp_3446_;
}
else
{
lean_object* v_reuseFailAlloc_3448_; 
v_reuseFailAlloc_3448_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3448_, 0, v_val_3439_);
v___x_3447_ = v_reuseFailAlloc_3448_;
goto v_reusejp_3446_;
}
v_reusejp_3446_:
{
v_fst_3181_ = v___x_3447_;
v_snd_3182_ = v_snd_3445_;
goto v___jp_3180_;
}
}
else
{
lean_object* v_a_3449_; lean_object* v___x_3451_; uint8_t v_isShared_3452_; uint8_t v_isSharedCheck_3456_; 
lean_del_object(v___x_3441_);
lean_dec_ref(v_val_3439_);
lean_dec_ref_known(v_e_3132_, 1);
v_a_3449_ = lean_ctor_get(v___x_3443_, 0);
v_isSharedCheck_3456_ = !lean_is_exclusive(v___x_3443_);
if (v_isSharedCheck_3456_ == 0)
{
v___x_3451_ = v___x_3443_;
v_isShared_3452_ = v_isSharedCheck_3456_;
goto v_resetjp_3450_;
}
else
{
lean_inc(v_a_3449_);
lean_dec(v___x_3443_);
v___x_3451_ = lean_box(0);
v_isShared_3452_ = v_isSharedCheck_3456_;
goto v_resetjp_3450_;
}
v_resetjp_3450_:
{
lean_object* v___x_3454_; 
if (v_isShared_3452_ == 0)
{
v___x_3454_ = v___x_3451_;
goto v_reusejp_3453_;
}
else
{
lean_object* v_reuseFailAlloc_3455_; 
v_reuseFailAlloc_3455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3455_, 0, v_a_3449_);
v___x_3454_ = v_reuseFailAlloc_3455_;
goto v_reusejp_3453_;
}
v_reusejp_3453_:
{
return v___x_3454_;
}
}
}
}
}
default: 
{
lean_object* v_val_3458_; lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3476_; 
v_val_3458_ = lean_ctor_get(v_a_3419_, 0);
v_isSharedCheck_3476_ = !lean_is_exclusive(v_a_3419_);
if (v_isSharedCheck_3476_ == 0)
{
v___x_3460_ = v_a_3419_;
v_isShared_3461_ = v_isSharedCheck_3476_;
goto v_resetjp_3459_;
}
else
{
lean_inc(v_val_3458_);
lean_dec(v_a_3419_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3476_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
lean_object* v___x_3462_; 
v___x_3462_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3462_) == 0)
{
lean_object* v_a_3463_; lean_object* v_snd_3464_; lean_object* v___x_3466_; 
v_a_3463_ = lean_ctor_get(v___x_3462_, 0);
lean_inc(v_a_3463_);
lean_dec_ref_known(v___x_3462_, 1);
v_snd_3464_ = lean_ctor_get(v_a_3463_, 1);
lean_inc(v_snd_3464_);
lean_dec(v_a_3463_);
if (v_isShared_3461_ == 0)
{
lean_ctor_set_tag(v___x_3460_, 10);
v___x_3466_ = v___x_3460_;
goto v_reusejp_3465_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v_val_3458_);
v___x_3466_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3465_;
}
v_reusejp_3465_:
{
v_fst_3181_ = v___x_3466_;
v_snd_3182_ = v_snd_3464_;
goto v___jp_3180_;
}
}
else
{
lean_object* v_a_3468_; lean_object* v___x_3470_; uint8_t v_isShared_3471_; uint8_t v_isSharedCheck_3475_; 
lean_del_object(v___x_3460_);
lean_dec_ref(v_val_3458_);
lean_dec_ref_known(v_e_3132_, 1);
v_a_3468_ = lean_ctor_get(v___x_3462_, 0);
v_isSharedCheck_3475_ = !lean_is_exclusive(v___x_3462_);
if (v_isSharedCheck_3475_ == 0)
{
v___x_3470_ = v___x_3462_;
v_isShared_3471_ = v_isSharedCheck_3475_;
goto v_resetjp_3469_;
}
else
{
lean_inc(v_a_3468_);
lean_dec(v___x_3462_);
v___x_3470_ = lean_box(0);
v_isShared_3471_ = v_isSharedCheck_3475_;
goto v_resetjp_3469_;
}
v_resetjp_3469_:
{
lean_object* v___x_3473_; 
if (v_isShared_3471_ == 0)
{
v___x_3473_ = v___x_3470_;
goto v_reusejp_3472_;
}
else
{
lean_object* v_reuseFailAlloc_3474_; 
v_reuseFailAlloc_3474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3474_, 0, v_a_3468_);
v___x_3473_ = v_reuseFailAlloc_3474_;
goto v_reusejp_3472_;
}
v_reusejp_3472_:
{
return v___x_3473_;
}
}
}
}
}
}
}
case 10:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; 
v___x_3477_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__1, &l_LeanExport_dumpExprAux___closed__1_once, _init_l_LeanExport_dumpExprAux___closed__1);
v___x_3478_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3477_, v_a_3133_, v_a_3134_);
v___y_3193_ = v___x_3478_;
goto v___jp_3192_;
}
case 11:
{
lean_object* v_typeName_3479_; lean_object* v_idx_3480_; lean_object* v_struct_3481_; lean_object* v___x_3482_; 
v_typeName_3479_ = lean_ctor_get(v_e_3132_, 0);
v_idx_3480_ = lean_ctor_get(v_e_3132_, 1);
v_struct_3481_ = lean_ctor_get(v_e_3132_, 2);
lean_inc(v_typeName_3479_);
v___x_3482_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_typeName_3479_, v_a_3133_, v_a_3134_);
if (lean_obj_tag(v___x_3482_) == 0)
{
lean_object* v_a_3483_; lean_object* v_fst_3484_; lean_object* v_snd_3485_; lean_object* v___x_3486_; 
v_a_3483_ = lean_ctor_get(v___x_3482_, 0);
lean_inc(v_a_3483_);
lean_dec_ref_known(v___x_3482_, 1);
v_fst_3484_ = lean_ctor_get(v_a_3483_, 0);
lean_inc(v_fst_3484_);
v_snd_3485_ = lean_ctor_get(v_a_3483_, 1);
lean_inc(v_snd_3485_);
lean_dec(v_a_3483_);
lean_inc_ref(v_struct_3481_);
v___x_3486_ = l_LeanExport_dumpExprAux(v_struct_3481_, v_a_3133_, v_snd_3485_);
if (lean_obj_tag(v___x_3486_) == 0)
{
lean_object* v_a_3487_; lean_object* v_fst_3488_; lean_object* v_snd_3489_; lean_object* v___x_3490_; 
v_a_3487_ = lean_ctor_get(v___x_3486_, 0);
lean_inc(v_a_3487_);
lean_dec_ref_known(v___x_3486_, 1);
v_fst_3488_ = lean_ctor_get(v_a_3487_, 0);
lean_inc(v_fst_3488_);
v_snd_3489_ = lean_ctor_get(v_a_3487_, 1);
lean_inc(v_snd_3489_);
lean_dec(v_a_3487_);
lean_inc(v_idx_3480_);
v___x_3490_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_3490_, 0, v_fst_3484_);
lean_ctor_set(v___x_3490_, 1, v_idx_3480_);
lean_ctor_set(v___x_3490_, 2, v_fst_3488_);
v_fst_3181_ = v___x_3490_;
v_snd_3182_ = v_snd_3489_;
goto v___jp_3180_;
}
else
{
lean_dec(v_fst_3484_);
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3486_;
}
}
else
{
lean_dec_ref_known(v_e_3132_, 3);
return v___x_3482_;
}
}
default: 
{
lean_object* v___x_3491_; lean_object* v___x_3492_; 
v___x_3491_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__3, &l_LeanExport_dumpExprAux___closed__3_once, _init_l_LeanExport_dumpExprAux___closed__3);
v___x_3492_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3491_, v_a_3133_, v_a_3134_);
v___y_3193_ = v___x_3492_;
goto v___jp_3192_;
}
}
}
}
v___jp_3136_:
{
lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; 
lean_inc(v___y_3137_);
v___x_3147_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_3140_, v_e_3132_, v___y_3137_);
v___x_3148_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_3148_, 0, v_visitedNames_3138_);
lean_ctor_set(v___x_3148_, 1, v_visitedLevels_3139_);
lean_ctor_set(v___x_3148_, 2, v___x_3147_);
lean_ctor_set(v___x_3148_, 3, v_visitedConstants_3141_);
lean_ctor_set(v___x_3148_, 4, v_noMDataExprs_3142_);
lean_ctor_set(v___x_3148_, 5, v_recursorMap_3146_);
lean_ctor_set_uint8(v___x_3148_, sizeof(void*)*6, v_exportMData_3143_);
lean_ctor_set_uint8(v___x_3148_, sizeof(void*)*6 + 1, v_exportUnsafe_3144_);
lean_ctor_set_uint8(v___x_3148_, sizeof(void*)*6 + 2, v_ignoreMissing_3145_);
v___x_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3149_, 0, v___y_3137_);
lean_ctor_set(v___x_3149_, 1, v___x_3148_);
v___x_3150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3150_, 0, v___x_3149_);
return v___x_3150_;
}
v___jp_3151_:
{
lean_object* v_size_3162_; lean_object* v_out_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; uint8_t v___x_3170_; 
v_size_3162_ = lean_ctor_get(v_visitedExprs_3155_, 0);
lean_inc(v_size_3162_);
v_out_3163_ = lean_ctor_get(v_a_3133_, 1);
v___x_3164_ = lean_st_ref_take(v_out_3163_);
v___x_3165_ = l_LeanExport_Scan_writeExprLine(v_size_3162_, v_fst_3152_, v___x_3164_);
lean_dec_ref(v_fst_3152_);
v___x_3166_ = lean_st_ref_put(v_out_3163_, v___x_3165_);
v___x_3167_ = lean_st_ref_get(v_out_3163_);
v___x_3168_ = lean_unsigned_to_nat(1048576u);
v___x_3169_ = lean_byte_array_size(v___x_3167_);
lean_dec(v___x_3167_);
v___x_3170_ = lean_nat_dec_le(v___x_3168_, v___x_3169_);
if (v___x_3170_ == 0)
{
v___y_3137_ = v_size_3162_;
v_visitedNames_3138_ = v_visitedNames_3153_;
v_visitedLevels_3139_ = v_visitedLevels_3154_;
v_visitedExprs_3140_ = v_visitedExprs_3155_;
v_visitedConstants_3141_ = v_visitedConstants_3156_;
v_noMDataExprs_3142_ = v_noMDataExprs_3157_;
v_exportMData_3143_ = v_exportMData_3158_;
v_exportUnsafe_3144_ = v_exportUnsafe_3159_;
v_ignoreMissing_3145_ = v_ignoreMissing_3160_;
v_recursorMap_3146_ = v_recursorMap_3161_;
goto v___jp_3136_;
}
else
{
lean_object* v___x_3171_; 
v___x_3171_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_3163_);
if (lean_obj_tag(v___x_3171_) == 0)
{
lean_dec_ref_known(v___x_3171_, 1);
v___y_3137_ = v_size_3162_;
v_visitedNames_3138_ = v_visitedNames_3153_;
v_visitedLevels_3139_ = v_visitedLevels_3154_;
v_visitedExprs_3140_ = v_visitedExprs_3155_;
v_visitedConstants_3141_ = v_visitedConstants_3156_;
v_noMDataExprs_3142_ = v_noMDataExprs_3157_;
v_exportMData_3143_ = v_exportMData_3158_;
v_exportUnsafe_3144_ = v_exportUnsafe_3159_;
v_ignoreMissing_3145_ = v_ignoreMissing_3160_;
v_recursorMap_3146_ = v_recursorMap_3161_;
goto v___jp_3136_;
}
else
{
lean_object* v_a_3172_; lean_object* v___x_3174_; uint8_t v_isShared_3175_; uint8_t v_isSharedCheck_3179_; 
lean_dec(v_size_3162_);
lean_dec(v_recursorMap_3161_);
lean_dec_ref(v_noMDataExprs_3157_);
lean_dec_ref(v_visitedConstants_3156_);
lean_dec_ref(v_visitedExprs_3155_);
lean_dec_ref(v_visitedLevels_3154_);
lean_dec_ref(v_visitedNames_3153_);
lean_dec_ref(v_e_3132_);
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
v_isSharedCheck_3179_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3179_ == 0)
{
v___x_3174_ = v___x_3171_;
v_isShared_3175_ = v_isSharedCheck_3179_;
goto v_resetjp_3173_;
}
else
{
lean_inc(v_a_3172_);
lean_dec(v___x_3171_);
v___x_3174_ = lean_box(0);
v_isShared_3175_ = v_isSharedCheck_3179_;
goto v_resetjp_3173_;
}
v_resetjp_3173_:
{
lean_object* v___x_3177_; 
if (v_isShared_3175_ == 0)
{
v___x_3177_ = v___x_3174_;
goto v_reusejp_3176_;
}
else
{
lean_object* v_reuseFailAlloc_3178_; 
v_reuseFailAlloc_3178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3178_, 0, v_a_3172_);
v___x_3177_ = v_reuseFailAlloc_3178_;
goto v_reusejp_3176_;
}
v_reusejp_3176_:
{
return v___x_3177_;
}
}
}
}
}
v___jp_3180_:
{
lean_object* v_visitedNames_3183_; lean_object* v_visitedLevels_3184_; lean_object* v_visitedExprs_3185_; lean_object* v_visitedConstants_3186_; lean_object* v_noMDataExprs_3187_; uint8_t v_exportMData_3188_; uint8_t v_exportUnsafe_3189_; uint8_t v_ignoreMissing_3190_; lean_object* v_recursorMap_3191_; 
v_visitedNames_3183_ = lean_ctor_get(v_snd_3182_, 0);
lean_inc_ref(v_visitedNames_3183_);
v_visitedLevels_3184_ = lean_ctor_get(v_snd_3182_, 1);
lean_inc_ref(v_visitedLevels_3184_);
v_visitedExprs_3185_ = lean_ctor_get(v_snd_3182_, 2);
lean_inc_ref(v_visitedExprs_3185_);
v_visitedConstants_3186_ = lean_ctor_get(v_snd_3182_, 3);
lean_inc_ref(v_visitedConstants_3186_);
v_noMDataExprs_3187_ = lean_ctor_get(v_snd_3182_, 4);
lean_inc_ref(v_noMDataExprs_3187_);
v_exportMData_3188_ = lean_ctor_get_uint8(v_snd_3182_, sizeof(void*)*6);
v_exportUnsafe_3189_ = lean_ctor_get_uint8(v_snd_3182_, sizeof(void*)*6 + 1);
v_ignoreMissing_3190_ = lean_ctor_get_uint8(v_snd_3182_, sizeof(void*)*6 + 2);
v_recursorMap_3191_ = lean_ctor_get(v_snd_3182_, 5);
lean_inc(v_recursorMap_3191_);
lean_dec_ref(v_snd_3182_);
v_fst_3152_ = v_fst_3181_;
v_visitedNames_3153_ = v_visitedNames_3183_;
v_visitedLevels_3154_ = v_visitedLevels_3184_;
v_visitedExprs_3155_ = v_visitedExprs_3185_;
v_visitedConstants_3156_ = v_visitedConstants_3186_;
v_noMDataExprs_3157_ = v_noMDataExprs_3187_;
v_exportMData_3158_ = v_exportMData_3188_;
v_exportUnsafe_3159_ = v_exportUnsafe_3189_;
v_ignoreMissing_3160_ = v_ignoreMissing_3190_;
v_recursorMap_3161_ = v_recursorMap_3191_;
goto v___jp_3151_;
}
v___jp_3192_:
{
if (lean_obj_tag(v___y_3193_) == 0)
{
lean_object* v_a_3194_; lean_object* v_fst_3195_; lean_object* v_snd_3196_; 
v_a_3194_ = lean_ctor_get(v___y_3193_, 0);
lean_inc(v_a_3194_);
lean_dec_ref_known(v___y_3193_, 1);
v_fst_3195_ = lean_ctor_get(v_a_3194_, 0);
lean_inc(v_fst_3195_);
v_snd_3196_ = lean_ctor_get(v_a_3194_, 1);
lean_inc(v_snd_3196_);
lean_dec(v_a_3194_);
v_fst_3181_ = v_fst_3195_;
v_snd_3182_ = v_snd_3196_;
goto v___jp_3180_;
}
else
{
lean_object* v_a_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3204_; 
lean_dec_ref(v_e_3132_);
v_a_3197_ = lean_ctor_get(v___y_3193_, 0);
v_isSharedCheck_3204_ = !lean_is_exclusive(v___y_3193_);
if (v_isSharedCheck_3204_ == 0)
{
v___x_3199_ = v___y_3193_;
v_isShared_3200_ = v_isSharedCheck_3204_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_a_3197_);
lean_dec(v___y_3193_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3204_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___x_3202_; 
if (v_isShared_3200_ == 0)
{
v___x_3202_ = v___x_3199_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v_a_3197_);
v___x_3202_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
return v___x_3202_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr(lean_object* v_e_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_){
_start:
{
uint8_t v_exportMData_3497_; 
v_exportMData_3497_ = lean_ctor_get_uint8(v_a_3495_, sizeof(void*)*6);
if (v_exportMData_3497_ == 0)
{
lean_object* v_visitedNames_3498_; lean_object* v_visitedLevels_3499_; lean_object* v_visitedExprs_3500_; lean_object* v_visitedConstants_3501_; uint8_t v_exportUnsafe_3502_; uint8_t v_ignoreMissing_3503_; lean_object* v_recursorMap_3504_; lean_object* v___x_3506_; uint8_t v_isShared_3507_; uint8_t v_isSharedCheck_3525_; 
v_visitedNames_3498_ = lean_ctor_get(v_a_3495_, 0);
v_visitedLevels_3499_ = lean_ctor_get(v_a_3495_, 1);
v_visitedExprs_3500_ = lean_ctor_get(v_a_3495_, 2);
v_visitedConstants_3501_ = lean_ctor_get(v_a_3495_, 3);
v_exportUnsafe_3502_ = lean_ctor_get_uint8(v_a_3495_, sizeof(void*)*6 + 1);
v_ignoreMissing_3503_ = lean_ctor_get_uint8(v_a_3495_, sizeof(void*)*6 + 2);
v_recursorMap_3504_ = lean_ctor_get(v_a_3495_, 5);
v_isSharedCheck_3525_ = !lean_is_exclusive(v_a_3495_);
if (v_isSharedCheck_3525_ == 0)
{
lean_object* v_unused_3526_; 
v_unused_3526_ = lean_ctor_get(v_a_3495_, 4);
lean_dec(v_unused_3526_);
v___x_3506_ = v_a_3495_;
v_isShared_3507_ = v_isSharedCheck_3525_;
goto v_resetjp_3505_;
}
else
{
lean_inc(v_recursorMap_3504_);
lean_inc(v_visitedConstants_3501_);
lean_inc(v_visitedExprs_3500_);
lean_inc(v_visitedLevels_3499_);
lean_inc(v_visitedNames_3498_);
lean_dec(v_a_3495_);
v___x_3506_ = lean_box(0);
v_isShared_3507_ = v_isSharedCheck_3525_;
goto v_resetjp_3505_;
}
v_resetjp_3505_:
{
lean_object* v___x_3508_; lean_object* v___x_3510_; 
v___x_3508_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_3507_ == 0)
{
lean_ctor_set(v___x_3506_, 4, v___x_3508_);
v___x_3510_ = v___x_3506_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_visitedNames_3498_);
lean_ctor_set(v_reuseFailAlloc_3524_, 1, v_visitedLevels_3499_);
lean_ctor_set(v_reuseFailAlloc_3524_, 2, v_visitedExprs_3500_);
lean_ctor_set(v_reuseFailAlloc_3524_, 3, v_visitedConstants_3501_);
lean_ctor_set(v_reuseFailAlloc_3524_, 4, v___x_3508_);
lean_ctor_set(v_reuseFailAlloc_3524_, 5, v_recursorMap_3504_);
lean_ctor_set_uint8(v_reuseFailAlloc_3524_, sizeof(void*)*6, v_exportMData_3497_);
lean_ctor_set_uint8(v_reuseFailAlloc_3524_, sizeof(void*)*6 + 1, v_exportUnsafe_3502_);
lean_ctor_set_uint8(v_reuseFailAlloc_3524_, sizeof(void*)*6 + 2, v_ignoreMissing_3503_);
v___x_3510_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
lean_object* v___x_3511_; 
v___x_3511_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_3493_, v_a_3494_, v___x_3510_);
if (lean_obj_tag(v___x_3511_) == 0)
{
lean_object* v_a_3512_; lean_object* v_fst_3513_; lean_object* v_snd_3514_; lean_object* v___x_3515_; 
v_a_3512_ = lean_ctor_get(v___x_3511_, 0);
lean_inc(v_a_3512_);
lean_dec_ref_known(v___x_3511_, 1);
v_fst_3513_ = lean_ctor_get(v_a_3512_, 0);
lean_inc(v_fst_3513_);
v_snd_3514_ = lean_ctor_get(v_a_3512_, 1);
lean_inc(v_snd_3514_);
lean_dec(v_a_3512_);
v___x_3515_ = l_LeanExport_dumpExprAux(v_fst_3513_, v_a_3494_, v_snd_3514_);
return v___x_3515_;
}
else
{
lean_object* v_a_3516_; lean_object* v___x_3518_; uint8_t v_isShared_3519_; uint8_t v_isSharedCheck_3523_; 
v_a_3516_ = lean_ctor_get(v___x_3511_, 0);
v_isSharedCheck_3523_ = !lean_is_exclusive(v___x_3511_);
if (v_isSharedCheck_3523_ == 0)
{
v___x_3518_ = v___x_3511_;
v_isShared_3519_ = v_isSharedCheck_3523_;
goto v_resetjp_3517_;
}
else
{
lean_inc(v_a_3516_);
lean_dec(v___x_3511_);
v___x_3518_ = lean_box(0);
v_isShared_3519_ = v_isSharedCheck_3523_;
goto v_resetjp_3517_;
}
v_resetjp_3517_:
{
lean_object* v___x_3521_; 
if (v_isShared_3519_ == 0)
{
v___x_3521_ = v___x_3518_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v_a_3516_);
v___x_3521_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
return v___x_3521_;
}
}
}
}
}
}
else
{
lean_object* v___x_3527_; 
v___x_3527_ = l_LeanExport_dumpExprAux(v_e_3493_, v_a_3494_, v_a_3495_);
return v___x_3527_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(lean_object* v_cv_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_){
_start:
{
lean_object* v_name_3532_; lean_object* v_levelParams_3533_; lean_object* v_type_3534_; lean_object* v___x_3536_; uint8_t v_isShared_3537_; uint8_t v_isSharedCheck_3591_; 
v_name_3532_ = lean_ctor_get(v_cv_3528_, 0);
v_levelParams_3533_ = lean_ctor_get(v_cv_3528_, 1);
v_type_3534_ = lean_ctor_get(v_cv_3528_, 2);
v_isSharedCheck_3591_ = !lean_is_exclusive(v_cv_3528_);
if (v_isSharedCheck_3591_ == 0)
{
v___x_3536_ = v_cv_3528_;
v_isShared_3537_ = v_isSharedCheck_3591_;
goto v_resetjp_3535_;
}
else
{
lean_inc(v_type_3534_);
lean_inc(v_levelParams_3533_);
lean_inc(v_name_3532_);
lean_dec(v_cv_3528_);
v___x_3536_ = lean_box(0);
v_isShared_3537_ = v_isSharedCheck_3591_;
goto v_resetjp_3535_;
}
v_resetjp_3535_:
{
lean_object* v___x_3538_; 
v___x_3538_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_name_3532_, v_a_3529_, v_a_3530_);
if (lean_obj_tag(v___x_3538_) == 0)
{
lean_object* v_a_3539_; lean_object* v_fst_3540_; lean_object* v_snd_3541_; lean_object* v___x_3542_; 
v_a_3539_ = lean_ctor_get(v___x_3538_, 0);
lean_inc(v_a_3539_);
lean_dec_ref_known(v___x_3538_, 1);
v_fst_3540_ = lean_ctor_get(v_a_3539_, 0);
lean_inc(v_fst_3540_);
v_snd_3541_ = lean_ctor_get(v_a_3539_, 1);
lean_inc(v_snd_3541_);
lean_dec(v_a_3539_);
v___x_3542_ = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_levelParams_3533_, v_a_3529_, v_snd_3541_);
if (lean_obj_tag(v___x_3542_) == 0)
{
lean_object* v_a_3543_; lean_object* v_fst_3544_; lean_object* v_snd_3545_; lean_object* v___x_3546_; 
v_a_3543_ = lean_ctor_get(v___x_3542_, 0);
lean_inc(v_a_3543_);
lean_dec_ref_known(v___x_3542_, 1);
v_fst_3544_ = lean_ctor_get(v_a_3543_, 0);
lean_inc(v_fst_3544_);
v_snd_3545_ = lean_ctor_get(v_a_3543_, 1);
lean_inc(v_snd_3545_);
lean_dec(v_a_3543_);
v___x_3546_ = l_LeanExport_dumpExpr(v_type_3534_, v_a_3529_, v_snd_3545_);
if (lean_obj_tag(v___x_3546_) == 0)
{
lean_object* v_a_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3566_; 
v_a_3547_ = lean_ctor_get(v___x_3546_, 0);
v_isSharedCheck_3566_ = !lean_is_exclusive(v___x_3546_);
if (v_isSharedCheck_3566_ == 0)
{
v___x_3549_ = v___x_3546_;
v_isShared_3550_ = v_isSharedCheck_3566_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_a_3547_);
lean_dec(v___x_3546_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3566_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
lean_object* v_fst_3551_; lean_object* v_snd_3552_; lean_object* v___x_3554_; uint8_t v_isShared_3555_; uint8_t v_isSharedCheck_3565_; 
v_fst_3551_ = lean_ctor_get(v_a_3547_, 0);
v_snd_3552_ = lean_ctor_get(v_a_3547_, 1);
v_isSharedCheck_3565_ = !lean_is_exclusive(v_a_3547_);
if (v_isSharedCheck_3565_ == 0)
{
v___x_3554_ = v_a_3547_;
v_isShared_3555_ = v_isSharedCheck_3565_;
goto v_resetjp_3553_;
}
else
{
lean_inc(v_snd_3552_);
lean_inc(v_fst_3551_);
lean_dec(v_a_3547_);
v___x_3554_ = lean_box(0);
v_isShared_3555_ = v_isSharedCheck_3565_;
goto v_resetjp_3553_;
}
v_resetjp_3553_:
{
lean_object* v___x_3557_; 
if (v_isShared_3537_ == 0)
{
lean_ctor_set(v___x_3536_, 2, v_fst_3551_);
lean_ctor_set(v___x_3536_, 1, v_fst_3544_);
lean_ctor_set(v___x_3536_, 0, v_fst_3540_);
v___x_3557_ = v___x_3536_;
goto v_reusejp_3556_;
}
else
{
lean_object* v_reuseFailAlloc_3564_; 
v_reuseFailAlloc_3564_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3564_, 0, v_fst_3540_);
lean_ctor_set(v_reuseFailAlloc_3564_, 1, v_fst_3544_);
lean_ctor_set(v_reuseFailAlloc_3564_, 2, v_fst_3551_);
v___x_3557_ = v_reuseFailAlloc_3564_;
goto v_reusejp_3556_;
}
v_reusejp_3556_:
{
lean_object* v___x_3559_; 
if (v_isShared_3555_ == 0)
{
lean_ctor_set(v___x_3554_, 0, v___x_3557_);
v___x_3559_ = v___x_3554_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v___x_3557_);
lean_ctor_set(v_reuseFailAlloc_3563_, 1, v_snd_3552_);
v___x_3559_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
lean_object* v___x_3561_; 
if (v_isShared_3550_ == 0)
{
lean_ctor_set(v___x_3549_, 0, v___x_3559_);
v___x_3561_ = v___x_3549_;
goto v_reusejp_3560_;
}
else
{
lean_object* v_reuseFailAlloc_3562_; 
v_reuseFailAlloc_3562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3562_, 0, v___x_3559_);
v___x_3561_ = v_reuseFailAlloc_3562_;
goto v_reusejp_3560_;
}
v_reusejp_3560_:
{
return v___x_3561_;
}
}
}
}
}
}
else
{
lean_object* v_a_3567_; lean_object* v___x_3569_; uint8_t v_isShared_3570_; uint8_t v_isSharedCheck_3574_; 
lean_dec(v_fst_3544_);
lean_dec(v_fst_3540_);
lean_del_object(v___x_3536_);
v_a_3567_ = lean_ctor_get(v___x_3546_, 0);
v_isSharedCheck_3574_ = !lean_is_exclusive(v___x_3546_);
if (v_isSharedCheck_3574_ == 0)
{
v___x_3569_ = v___x_3546_;
v_isShared_3570_ = v_isSharedCheck_3574_;
goto v_resetjp_3568_;
}
else
{
lean_inc(v_a_3567_);
lean_dec(v___x_3546_);
v___x_3569_ = lean_box(0);
v_isShared_3570_ = v_isSharedCheck_3574_;
goto v_resetjp_3568_;
}
v_resetjp_3568_:
{
lean_object* v___x_3572_; 
if (v_isShared_3570_ == 0)
{
v___x_3572_ = v___x_3569_;
goto v_reusejp_3571_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v_a_3567_);
v___x_3572_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3571_;
}
v_reusejp_3571_:
{
return v___x_3572_;
}
}
}
}
else
{
lean_object* v_a_3575_; lean_object* v___x_3577_; uint8_t v_isShared_3578_; uint8_t v_isSharedCheck_3582_; 
lean_dec(v_fst_3540_);
lean_del_object(v___x_3536_);
lean_dec_ref(v_type_3534_);
v_a_3575_ = lean_ctor_get(v___x_3542_, 0);
v_isSharedCheck_3582_ = !lean_is_exclusive(v___x_3542_);
if (v_isSharedCheck_3582_ == 0)
{
v___x_3577_ = v___x_3542_;
v_isShared_3578_ = v_isSharedCheck_3582_;
goto v_resetjp_3576_;
}
else
{
lean_inc(v_a_3575_);
lean_dec(v___x_3542_);
v___x_3577_ = lean_box(0);
v_isShared_3578_ = v_isSharedCheck_3582_;
goto v_resetjp_3576_;
}
v_resetjp_3576_:
{
lean_object* v___x_3580_; 
if (v_isShared_3578_ == 0)
{
v___x_3580_ = v___x_3577_;
goto v_reusejp_3579_;
}
else
{
lean_object* v_reuseFailAlloc_3581_; 
v_reuseFailAlloc_3581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3581_, 0, v_a_3575_);
v___x_3580_ = v_reuseFailAlloc_3581_;
goto v_reusejp_3579_;
}
v_reusejp_3579_:
{
return v___x_3580_;
}
}
}
}
else
{
lean_object* v_a_3583_; lean_object* v___x_3585_; uint8_t v_isShared_3586_; uint8_t v_isSharedCheck_3590_; 
lean_del_object(v___x_3536_);
lean_dec_ref(v_type_3534_);
lean_dec(v_levelParams_3533_);
v_a_3583_ = lean_ctor_get(v___x_3538_, 0);
v_isSharedCheck_3590_ = !lean_is_exclusive(v___x_3538_);
if (v_isSharedCheck_3590_ == 0)
{
v___x_3585_ = v___x_3538_;
v_isShared_3586_ = v_isSharedCheck_3590_;
goto v_resetjp_3584_;
}
else
{
lean_inc(v_a_3583_);
lean_dec(v___x_3538_);
v___x_3585_ = lean_box(0);
v_isShared_3586_ = v_isSharedCheck_3590_;
goto v_resetjp_3584_;
}
v_resetjp_3584_:
{
lean_object* v___x_3588_; 
if (v_isShared_3586_ == 0)
{
v___x_3588_ = v___x_3585_;
goto v_reusejp_3587_;
}
else
{
lean_object* v_reuseFailAlloc_3589_; 
v_reuseFailAlloc_3589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3589_, 0, v_a_3583_);
v___x_3588_ = v_reuseFailAlloc_3589_;
goto v_reusejp_3587_;
}
v_reusejp_3587_:
{
return v___x_3588_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(lean_object* v_x_3592_, lean_object* v_x_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_){
_start:
{
if (lean_obj_tag(v_x_3592_) == 0)
{
lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3597_ = l_List_reverse___redArg(v_x_3593_);
v___x_3598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3598_, 0, v___x_3597_);
lean_ctor_set(v___x_3598_, 1, v___y_3595_);
v___x_3599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3599_, 0, v___x_3598_);
return v___x_3599_;
}
else
{
lean_object* v_head_3600_; lean_object* v_tail_3601_; lean_object* v___x_3603_; uint8_t v_isShared_3604_; uint8_t v_isSharedCheck_3665_; 
v_head_3600_ = lean_ctor_get(v_x_3592_, 0);
v_tail_3601_ = lean_ctor_get(v_x_3592_, 1);
v_isSharedCheck_3665_ = !lean_is_exclusive(v_x_3592_);
if (v_isSharedCheck_3665_ == 0)
{
v___x_3603_ = v_x_3592_;
v_isShared_3604_ = v_isSharedCheck_3665_;
goto v_resetjp_3602_;
}
else
{
lean_inc(v_tail_3601_);
lean_inc(v_head_3600_);
lean_dec(v_x_3592_);
v___x_3603_ = lean_box(0);
v_isShared_3604_ = v_isSharedCheck_3665_;
goto v_resetjp_3602_;
}
v_resetjp_3602_:
{
lean_object* v_toConstantVal_3605_; lean_object* v_numParams_3606_; lean_object* v_numIndices_3607_; lean_object* v_all_3608_; lean_object* v_ctors_3609_; lean_object* v_numNested_3610_; uint8_t v_isRec_3611_; uint8_t v_isUnsafe_3612_; uint8_t v_isImpredicative_3613_; uint8_t v_isK_3614_; uint8_t v_hasProjections_3615_; uint8_t v_hasEta_3616_; uint8_t v_hasLargeElim_3617_; lean_object* v___x_3619_; uint8_t v_isShared_3620_; uint8_t v_isSharedCheck_3664_; 
v_toConstantVal_3605_ = lean_ctor_get(v_head_3600_, 0);
v_numParams_3606_ = lean_ctor_get(v_head_3600_, 1);
v_numIndices_3607_ = lean_ctor_get(v_head_3600_, 2);
v_all_3608_ = lean_ctor_get(v_head_3600_, 3);
v_ctors_3609_ = lean_ctor_get(v_head_3600_, 4);
v_numNested_3610_ = lean_ctor_get(v_head_3600_, 5);
v_isRec_3611_ = lean_ctor_get_uint8(v_head_3600_, sizeof(void*)*6);
v_isUnsafe_3612_ = lean_ctor_get_uint8(v_head_3600_, sizeof(void*)*6 + 1);
v_isImpredicative_3613_ = lean_ctor_get_uint8(v_head_3600_, sizeof(void*)*6 + 2);
v_isK_3614_ = lean_ctor_get_uint8(v_head_3600_, sizeof(void*)*6 + 3);
v_hasProjections_3615_ = lean_ctor_get_uint8(v_head_3600_, sizeof(void*)*6 + 4);
v_hasEta_3616_ = lean_ctor_get_uint8(v_head_3600_, sizeof(void*)*6 + 5);
v_hasLargeElim_3617_ = lean_ctor_get_uint8(v_head_3600_, sizeof(void*)*6 + 6);
v_isSharedCheck_3664_ = !lean_is_exclusive(v_head_3600_);
if (v_isSharedCheck_3664_ == 0)
{
v___x_3619_ = v_head_3600_;
v_isShared_3620_ = v_isSharedCheck_3664_;
goto v_resetjp_3618_;
}
else
{
lean_inc(v_numNested_3610_);
lean_inc(v_ctors_3609_);
lean_inc(v_all_3608_);
lean_inc(v_numIndices_3607_);
lean_inc(v_numParams_3606_);
lean_inc(v_toConstantVal_3605_);
lean_dec(v_head_3600_);
v___x_3619_ = lean_box(0);
v_isShared_3620_ = v_isSharedCheck_3664_;
goto v_resetjp_3618_;
}
v_resetjp_3618_:
{
lean_object* v___x_3621_; 
v___x_3621_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3605_, v___y_3594_, v___y_3595_);
if (lean_obj_tag(v___x_3621_) == 0)
{
lean_object* v_a_3622_; lean_object* v_fst_3623_; lean_object* v_snd_3624_; lean_object* v___x_3625_; 
v_a_3622_ = lean_ctor_get(v___x_3621_, 0);
lean_inc(v_a_3622_);
lean_dec_ref_known(v___x_3621_, 1);
v_fst_3623_ = lean_ctor_get(v_a_3622_, 0);
lean_inc(v_fst_3623_);
v_snd_3624_ = lean_ctor_get(v_a_3622_, 1);
lean_inc(v_snd_3624_);
lean_dec(v_a_3622_);
v___x_3625_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3608_, v___y_3594_, v_snd_3624_);
if (lean_obj_tag(v___x_3625_) == 0)
{
lean_object* v_a_3626_; lean_object* v_fst_3627_; lean_object* v_snd_3628_; lean_object* v___x_3629_; 
v_a_3626_ = lean_ctor_get(v___x_3625_, 0);
lean_inc(v_a_3626_);
lean_dec_ref_known(v___x_3625_, 1);
v_fst_3627_ = lean_ctor_get(v_a_3626_, 0);
lean_inc(v_fst_3627_);
v_snd_3628_ = lean_ctor_get(v_a_3626_, 1);
lean_inc(v_snd_3628_);
lean_dec(v_a_3626_);
v___x_3629_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_ctors_3609_, v___y_3594_, v_snd_3628_);
if (lean_obj_tag(v___x_3629_) == 0)
{
lean_object* v_a_3630_; lean_object* v_fst_3631_; lean_object* v_snd_3632_; lean_object* v___x_3634_; 
v_a_3630_ = lean_ctor_get(v___x_3629_, 0);
lean_inc(v_a_3630_);
lean_dec_ref_known(v___x_3629_, 1);
v_fst_3631_ = lean_ctor_get(v_a_3630_, 0);
lean_inc(v_fst_3631_);
v_snd_3632_ = lean_ctor_get(v_a_3630_, 1);
lean_inc(v_snd_3632_);
lean_dec(v_a_3630_);
if (v_isShared_3620_ == 0)
{
lean_ctor_set(v___x_3619_, 5, v_fst_3627_);
lean_ctor_set(v___x_3619_, 4, v_numParams_3606_);
lean_ctor_set(v___x_3619_, 3, v_numNested_3610_);
lean_ctor_set(v___x_3619_, 1, v_fst_3631_);
lean_ctor_set(v___x_3619_, 0, v_fst_3623_);
v___x_3634_ = v___x_3619_;
goto v_reusejp_3633_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v_fst_3623_);
lean_ctor_set(v_reuseFailAlloc_3639_, 1, v_fst_3631_);
lean_ctor_set(v_reuseFailAlloc_3639_, 2, v_numIndices_3607_);
lean_ctor_set(v_reuseFailAlloc_3639_, 3, v_numNested_3610_);
lean_ctor_set(v_reuseFailAlloc_3639_, 4, v_numParams_3606_);
lean_ctor_set(v_reuseFailAlloc_3639_, 5, v_fst_3627_);
lean_ctor_set_uint8(v_reuseFailAlloc_3639_, sizeof(void*)*6, v_isRec_3611_);
lean_ctor_set_uint8(v_reuseFailAlloc_3639_, sizeof(void*)*6 + 1, v_isUnsafe_3612_);
lean_ctor_set_uint8(v_reuseFailAlloc_3639_, sizeof(void*)*6 + 2, v_isImpredicative_3613_);
lean_ctor_set_uint8(v_reuseFailAlloc_3639_, sizeof(void*)*6 + 3, v_isK_3614_);
lean_ctor_set_uint8(v_reuseFailAlloc_3639_, sizeof(void*)*6 + 4, v_hasProjections_3615_);
lean_ctor_set_uint8(v_reuseFailAlloc_3639_, sizeof(void*)*6 + 5, v_hasEta_3616_);
lean_ctor_set_uint8(v_reuseFailAlloc_3639_, sizeof(void*)*6 + 6, v_hasLargeElim_3617_);
v___x_3634_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3633_;
}
v_reusejp_3633_:
{
lean_object* v___x_3636_; 
if (v_isShared_3604_ == 0)
{
lean_ctor_set(v___x_3603_, 1, v_x_3593_);
lean_ctor_set(v___x_3603_, 0, v___x_3634_);
v___x_3636_ = v___x_3603_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v___x_3634_);
lean_ctor_set(v_reuseFailAlloc_3638_, 1, v_x_3593_);
v___x_3636_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
v_x_3592_ = v_tail_3601_;
v_x_3593_ = v___x_3636_;
v___y_3595_ = v_snd_3632_;
goto _start;
}
}
}
else
{
lean_object* v_a_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3647_; 
lean_dec(v_fst_3627_);
lean_dec(v_fst_3623_);
lean_del_object(v___x_3619_);
lean_dec(v_numNested_3610_);
lean_dec(v_numIndices_3607_);
lean_dec(v_numParams_3606_);
lean_del_object(v___x_3603_);
lean_dec(v_tail_3601_);
lean_dec(v_x_3593_);
v_a_3640_ = lean_ctor_get(v___x_3629_, 0);
v_isSharedCheck_3647_ = !lean_is_exclusive(v___x_3629_);
if (v_isSharedCheck_3647_ == 0)
{
v___x_3642_ = v___x_3629_;
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_a_3640_);
lean_dec(v___x_3629_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
lean_object* v___x_3645_; 
if (v_isShared_3643_ == 0)
{
v___x_3645_ = v___x_3642_;
goto v_reusejp_3644_;
}
else
{
lean_object* v_reuseFailAlloc_3646_; 
v_reuseFailAlloc_3646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3646_, 0, v_a_3640_);
v___x_3645_ = v_reuseFailAlloc_3646_;
goto v_reusejp_3644_;
}
v_reusejp_3644_:
{
return v___x_3645_;
}
}
}
}
else
{
lean_object* v_a_3648_; lean_object* v___x_3650_; uint8_t v_isShared_3651_; uint8_t v_isSharedCheck_3655_; 
lean_dec(v_fst_3623_);
lean_del_object(v___x_3619_);
lean_dec(v_numNested_3610_);
lean_dec(v_ctors_3609_);
lean_dec(v_numIndices_3607_);
lean_dec(v_numParams_3606_);
lean_del_object(v___x_3603_);
lean_dec(v_tail_3601_);
lean_dec(v_x_3593_);
v_a_3648_ = lean_ctor_get(v___x_3625_, 0);
v_isSharedCheck_3655_ = !lean_is_exclusive(v___x_3625_);
if (v_isSharedCheck_3655_ == 0)
{
v___x_3650_ = v___x_3625_;
v_isShared_3651_ = v_isSharedCheck_3655_;
goto v_resetjp_3649_;
}
else
{
lean_inc(v_a_3648_);
lean_dec(v___x_3625_);
v___x_3650_ = lean_box(0);
v_isShared_3651_ = v_isSharedCheck_3655_;
goto v_resetjp_3649_;
}
v_resetjp_3649_:
{
lean_object* v___x_3653_; 
if (v_isShared_3651_ == 0)
{
v___x_3653_ = v___x_3650_;
goto v_reusejp_3652_;
}
else
{
lean_object* v_reuseFailAlloc_3654_; 
v_reuseFailAlloc_3654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3654_, 0, v_a_3648_);
v___x_3653_ = v_reuseFailAlloc_3654_;
goto v_reusejp_3652_;
}
v_reusejp_3652_:
{
return v___x_3653_;
}
}
}
}
else
{
lean_object* v_a_3656_; lean_object* v___x_3658_; uint8_t v_isShared_3659_; uint8_t v_isSharedCheck_3663_; 
lean_del_object(v___x_3619_);
lean_dec(v_numNested_3610_);
lean_dec(v_ctors_3609_);
lean_dec(v_all_3608_);
lean_dec(v_numIndices_3607_);
lean_dec(v_numParams_3606_);
lean_del_object(v___x_3603_);
lean_dec(v_tail_3601_);
lean_dec(v_x_3593_);
v_a_3656_ = lean_ctor_get(v___x_3621_, 0);
v_isSharedCheck_3663_ = !lean_is_exclusive(v___x_3621_);
if (v_isSharedCheck_3663_ == 0)
{
v___x_3658_ = v___x_3621_;
v_isShared_3659_ = v_isSharedCheck_3663_;
goto v_resetjp_3657_;
}
else
{
lean_inc(v_a_3656_);
lean_dec(v___x_3621_);
v___x_3658_ = lean_box(0);
v_isShared_3659_ = v_isSharedCheck_3663_;
goto v_resetjp_3657_;
}
v_resetjp_3657_:
{
lean_object* v___x_3661_; 
if (v_isShared_3659_ == 0)
{
v___x_3661_ = v___x_3658_;
goto v_reusejp_3660_;
}
else
{
lean_object* v_reuseFailAlloc_3662_; 
v_reuseFailAlloc_3662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3662_, 0, v_a_3656_);
v___x_3661_ = v_reuseFailAlloc_3662_;
goto v_reusejp_3660_;
}
v_reusejp_3660_:
{
return v___x_3661_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(lean_object* v_x_3666_, lean_object* v_x_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_){
_start:
{
if (lean_obj_tag(v_x_3666_) == 0)
{
lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3671_ = l_List_reverse___redArg(v_x_3667_);
v___x_3672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3672_, 0, v___x_3671_);
lean_ctor_set(v___x_3672_, 1, v___y_3669_);
v___x_3673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3673_, 0, v___x_3672_);
return v___x_3673_;
}
else
{
lean_object* v_head_3674_; lean_object* v_tail_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3720_; 
v_head_3674_ = lean_ctor_get(v_x_3666_, 0);
v_tail_3675_ = lean_ctor_get(v_x_3666_, 1);
v_isSharedCheck_3720_ = !lean_is_exclusive(v_x_3666_);
if (v_isSharedCheck_3720_ == 0)
{
v___x_3677_ = v_x_3666_;
v_isShared_3678_ = v_isSharedCheck_3720_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_tail_3675_);
lean_inc(v_head_3674_);
lean_dec(v_x_3666_);
v___x_3677_ = lean_box(0);
v_isShared_3678_ = v_isSharedCheck_3720_;
goto v_resetjp_3676_;
}
v_resetjp_3676_:
{
lean_object* v_toConstantVal_3679_; lean_object* v_induct_3680_; lean_object* v_cidx_3681_; lean_object* v_numParams_3682_; lean_object* v_numFields_3683_; uint8_t v_isUnsafe_3684_; lean_object* v___x_3686_; uint8_t v_isShared_3687_; uint8_t v_isSharedCheck_3719_; 
v_toConstantVal_3679_ = lean_ctor_get(v_head_3674_, 0);
v_induct_3680_ = lean_ctor_get(v_head_3674_, 1);
v_cidx_3681_ = lean_ctor_get(v_head_3674_, 2);
v_numParams_3682_ = lean_ctor_get(v_head_3674_, 3);
v_numFields_3683_ = lean_ctor_get(v_head_3674_, 4);
v_isUnsafe_3684_ = lean_ctor_get_uint8(v_head_3674_, sizeof(void*)*5);
v_isSharedCheck_3719_ = !lean_is_exclusive(v_head_3674_);
if (v_isSharedCheck_3719_ == 0)
{
v___x_3686_ = v_head_3674_;
v_isShared_3687_ = v_isSharedCheck_3719_;
goto v_resetjp_3685_;
}
else
{
lean_inc(v_numFields_3683_);
lean_inc(v_numParams_3682_);
lean_inc(v_cidx_3681_);
lean_inc(v_induct_3680_);
lean_inc(v_toConstantVal_3679_);
lean_dec(v_head_3674_);
v___x_3686_ = lean_box(0);
v_isShared_3687_ = v_isSharedCheck_3719_;
goto v_resetjp_3685_;
}
v_resetjp_3685_:
{
lean_object* v___x_3688_; 
v___x_3688_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3679_, v___y_3668_, v___y_3669_);
if (lean_obj_tag(v___x_3688_) == 0)
{
lean_object* v_a_3689_; lean_object* v_fst_3690_; lean_object* v_snd_3691_; lean_object* v___x_3692_; 
v_a_3689_ = lean_ctor_get(v___x_3688_, 0);
lean_inc(v_a_3689_);
lean_dec_ref_known(v___x_3688_, 1);
v_fst_3690_ = lean_ctor_get(v_a_3689_, 0);
lean_inc(v_fst_3690_);
v_snd_3691_ = lean_ctor_get(v_a_3689_, 1);
lean_inc(v_snd_3691_);
lean_dec(v_a_3689_);
v___x_3692_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_induct_3680_, v___y_3668_, v_snd_3691_);
if (lean_obj_tag(v___x_3692_) == 0)
{
lean_object* v_a_3693_; lean_object* v_fst_3694_; lean_object* v_snd_3695_; lean_object* v___x_3697_; 
v_a_3693_ = lean_ctor_get(v___x_3692_, 0);
lean_inc(v_a_3693_);
lean_dec_ref_known(v___x_3692_, 1);
v_fst_3694_ = lean_ctor_get(v_a_3693_, 0);
lean_inc(v_fst_3694_);
v_snd_3695_ = lean_ctor_get(v_a_3693_, 1);
lean_inc(v_snd_3695_);
lean_dec(v_a_3693_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v_fst_3694_);
lean_ctor_set(v___x_3686_, 3, v_cidx_3681_);
lean_ctor_set(v___x_3686_, 2, v_numParams_3682_);
lean_ctor_set(v___x_3686_, 1, v_numFields_3683_);
lean_ctor_set(v___x_3686_, 0, v_fst_3690_);
v___x_3697_ = v___x_3686_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3702_; 
v_reuseFailAlloc_3702_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3702_, 0, v_fst_3690_);
lean_ctor_set(v_reuseFailAlloc_3702_, 1, v_numFields_3683_);
lean_ctor_set(v_reuseFailAlloc_3702_, 2, v_numParams_3682_);
lean_ctor_set(v_reuseFailAlloc_3702_, 3, v_cidx_3681_);
lean_ctor_set(v_reuseFailAlloc_3702_, 4, v_fst_3694_);
lean_ctor_set_uint8(v_reuseFailAlloc_3702_, sizeof(void*)*5, v_isUnsafe_3684_);
v___x_3697_ = v_reuseFailAlloc_3702_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
lean_object* v___x_3699_; 
if (v_isShared_3678_ == 0)
{
lean_ctor_set(v___x_3677_, 1, v_x_3667_);
lean_ctor_set(v___x_3677_, 0, v___x_3697_);
v___x_3699_ = v___x_3677_;
goto v_reusejp_3698_;
}
else
{
lean_object* v_reuseFailAlloc_3701_; 
v_reuseFailAlloc_3701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3701_, 0, v___x_3697_);
lean_ctor_set(v_reuseFailAlloc_3701_, 1, v_x_3667_);
v___x_3699_ = v_reuseFailAlloc_3701_;
goto v_reusejp_3698_;
}
v_reusejp_3698_:
{
v_x_3666_ = v_tail_3675_;
v_x_3667_ = v___x_3699_;
v___y_3669_ = v_snd_3695_;
goto _start;
}
}
}
else
{
lean_object* v_a_3703_; lean_object* v___x_3705_; uint8_t v_isShared_3706_; uint8_t v_isSharedCheck_3710_; 
lean_dec(v_fst_3690_);
lean_del_object(v___x_3686_);
lean_dec(v_numFields_3683_);
lean_dec(v_numParams_3682_);
lean_dec(v_cidx_3681_);
lean_del_object(v___x_3677_);
lean_dec(v_tail_3675_);
lean_dec(v_x_3667_);
v_a_3703_ = lean_ctor_get(v___x_3692_, 0);
v_isSharedCheck_3710_ = !lean_is_exclusive(v___x_3692_);
if (v_isSharedCheck_3710_ == 0)
{
v___x_3705_ = v___x_3692_;
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
else
{
lean_inc(v_a_3703_);
lean_dec(v___x_3692_);
v___x_3705_ = lean_box(0);
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
v_resetjp_3704_:
{
lean_object* v___x_3708_; 
if (v_isShared_3706_ == 0)
{
v___x_3708_ = v___x_3705_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_a_3703_);
v___x_3708_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
return v___x_3708_;
}
}
}
}
else
{
lean_object* v_a_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3718_; 
lean_del_object(v___x_3686_);
lean_dec(v_numFields_3683_);
lean_dec(v_numParams_3682_);
lean_dec(v_cidx_3681_);
lean_dec(v_induct_3680_);
lean_del_object(v___x_3677_);
lean_dec(v_tail_3675_);
lean_dec(v_x_3667_);
v_a_3711_ = lean_ctor_get(v___x_3688_, 0);
v_isSharedCheck_3718_ = !lean_is_exclusive(v___x_3688_);
if (v_isSharedCheck_3718_ == 0)
{
v___x_3713_ = v___x_3688_;
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_a_3711_);
lean_dec(v___x_3688_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v___x_3716_; 
if (v_isShared_3714_ == 0)
{
v___x_3716_ = v___x_3713_;
goto v_reusejp_3715_;
}
else
{
lean_object* v_reuseFailAlloc_3717_; 
v_reuseFailAlloc_3717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3717_, 0, v_a_3711_);
v___x_3716_ = v_reuseFailAlloc_3717_;
goto v_reusejp_3715_;
}
v_reusejp_3715_:
{
return v___x_3716_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(lean_object* v_rule_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_){
_start:
{
lean_object* v_ctor_3725_; lean_object* v_nfields_3726_; lean_object* v_rhs_3727_; lean_object* v___x_3729_; uint8_t v_isShared_3730_; uint8_t v_isSharedCheck_3772_; 
v_ctor_3725_ = lean_ctor_get(v_rule_3721_, 0);
v_nfields_3726_ = lean_ctor_get(v_rule_3721_, 1);
v_rhs_3727_ = lean_ctor_get(v_rule_3721_, 2);
v_isSharedCheck_3772_ = !lean_is_exclusive(v_rule_3721_);
if (v_isSharedCheck_3772_ == 0)
{
v___x_3729_ = v_rule_3721_;
v_isShared_3730_ = v_isSharedCheck_3772_;
goto v_resetjp_3728_;
}
else
{
lean_inc(v_rhs_3727_);
lean_inc(v_nfields_3726_);
lean_inc(v_ctor_3725_);
lean_dec(v_rule_3721_);
v___x_3729_ = lean_box(0);
v_isShared_3730_ = v_isSharedCheck_3772_;
goto v_resetjp_3728_;
}
v_resetjp_3728_:
{
lean_object* v___x_3731_; 
v___x_3731_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_ctor_3725_, v_a_3722_, v_a_3723_);
if (lean_obj_tag(v___x_3731_) == 0)
{
lean_object* v_a_3732_; lean_object* v_fst_3733_; lean_object* v_snd_3734_; lean_object* v___x_3735_; 
v_a_3732_ = lean_ctor_get(v___x_3731_, 0);
lean_inc(v_a_3732_);
lean_dec_ref_known(v___x_3731_, 1);
v_fst_3733_ = lean_ctor_get(v_a_3732_, 0);
lean_inc(v_fst_3733_);
v_snd_3734_ = lean_ctor_get(v_a_3732_, 1);
lean_inc(v_snd_3734_);
lean_dec(v_a_3732_);
v___x_3735_ = l_LeanExport_dumpExpr(v_rhs_3727_, v_a_3722_, v_snd_3734_);
if (lean_obj_tag(v___x_3735_) == 0)
{
lean_object* v_a_3736_; lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3755_; 
v_a_3736_ = lean_ctor_get(v___x_3735_, 0);
v_isSharedCheck_3755_ = !lean_is_exclusive(v___x_3735_);
if (v_isSharedCheck_3755_ == 0)
{
v___x_3738_ = v___x_3735_;
v_isShared_3739_ = v_isSharedCheck_3755_;
goto v_resetjp_3737_;
}
else
{
lean_inc(v_a_3736_);
lean_dec(v___x_3735_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3755_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v_fst_3740_; lean_object* v_snd_3741_; lean_object* v___x_3743_; uint8_t v_isShared_3744_; uint8_t v_isSharedCheck_3754_; 
v_fst_3740_ = lean_ctor_get(v_a_3736_, 0);
v_snd_3741_ = lean_ctor_get(v_a_3736_, 1);
v_isSharedCheck_3754_ = !lean_is_exclusive(v_a_3736_);
if (v_isSharedCheck_3754_ == 0)
{
v___x_3743_ = v_a_3736_;
v_isShared_3744_ = v_isSharedCheck_3754_;
goto v_resetjp_3742_;
}
else
{
lean_inc(v_snd_3741_);
lean_inc(v_fst_3740_);
lean_dec(v_a_3736_);
v___x_3743_ = lean_box(0);
v_isShared_3744_ = v_isSharedCheck_3754_;
goto v_resetjp_3742_;
}
v_resetjp_3742_:
{
lean_object* v___x_3746_; 
if (v_isShared_3730_ == 0)
{
lean_ctor_set(v___x_3729_, 2, v_fst_3740_);
lean_ctor_set(v___x_3729_, 0, v_fst_3733_);
v___x_3746_ = v___x_3729_;
goto v_reusejp_3745_;
}
else
{
lean_object* v_reuseFailAlloc_3753_; 
v_reuseFailAlloc_3753_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3753_, 0, v_fst_3733_);
lean_ctor_set(v_reuseFailAlloc_3753_, 1, v_nfields_3726_);
lean_ctor_set(v_reuseFailAlloc_3753_, 2, v_fst_3740_);
v___x_3746_ = v_reuseFailAlloc_3753_;
goto v_reusejp_3745_;
}
v_reusejp_3745_:
{
lean_object* v___x_3748_; 
if (v_isShared_3744_ == 0)
{
lean_ctor_set(v___x_3743_, 0, v___x_3746_);
v___x_3748_ = v___x_3743_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3752_; 
v_reuseFailAlloc_3752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3752_, 0, v___x_3746_);
lean_ctor_set(v_reuseFailAlloc_3752_, 1, v_snd_3741_);
v___x_3748_ = v_reuseFailAlloc_3752_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
lean_object* v___x_3750_; 
if (v_isShared_3739_ == 0)
{
lean_ctor_set(v___x_3738_, 0, v___x_3748_);
v___x_3750_ = v___x_3738_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
return v___x_3750_;
}
}
}
}
}
}
else
{
lean_object* v_a_3756_; lean_object* v___x_3758_; uint8_t v_isShared_3759_; uint8_t v_isSharedCheck_3763_; 
lean_dec(v_fst_3733_);
lean_del_object(v___x_3729_);
lean_dec(v_nfields_3726_);
v_a_3756_ = lean_ctor_get(v___x_3735_, 0);
v_isSharedCheck_3763_ = !lean_is_exclusive(v___x_3735_);
if (v_isSharedCheck_3763_ == 0)
{
v___x_3758_ = v___x_3735_;
v_isShared_3759_ = v_isSharedCheck_3763_;
goto v_resetjp_3757_;
}
else
{
lean_inc(v_a_3756_);
lean_dec(v___x_3735_);
v___x_3758_ = lean_box(0);
v_isShared_3759_ = v_isSharedCheck_3763_;
goto v_resetjp_3757_;
}
v_resetjp_3757_:
{
lean_object* v___x_3761_; 
if (v_isShared_3759_ == 0)
{
v___x_3761_ = v___x_3758_;
goto v_reusejp_3760_;
}
else
{
lean_object* v_reuseFailAlloc_3762_; 
v_reuseFailAlloc_3762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3762_, 0, v_a_3756_);
v___x_3761_ = v_reuseFailAlloc_3762_;
goto v_reusejp_3760_;
}
v_reusejp_3760_:
{
return v___x_3761_;
}
}
}
}
else
{
lean_object* v_a_3764_; lean_object* v___x_3766_; uint8_t v_isShared_3767_; uint8_t v_isSharedCheck_3771_; 
lean_del_object(v___x_3729_);
lean_dec_ref(v_rhs_3727_);
lean_dec(v_nfields_3726_);
v_a_3764_ = lean_ctor_get(v___x_3731_, 0);
v_isSharedCheck_3771_ = !lean_is_exclusive(v___x_3731_);
if (v_isSharedCheck_3771_ == 0)
{
v___x_3766_ = v___x_3731_;
v_isShared_3767_ = v_isSharedCheck_3771_;
goto v_resetjp_3765_;
}
else
{
lean_inc(v_a_3764_);
lean_dec(v___x_3731_);
v___x_3766_ = lean_box(0);
v_isShared_3767_ = v_isSharedCheck_3771_;
goto v_resetjp_3765_;
}
v_resetjp_3765_:
{
lean_object* v___x_3769_; 
if (v_isShared_3767_ == 0)
{
v___x_3769_ = v___x_3766_;
goto v_reusejp_3768_;
}
else
{
lean_object* v_reuseFailAlloc_3770_; 
v_reuseFailAlloc_3770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3770_, 0, v_a_3764_);
v___x_3769_ = v_reuseFailAlloc_3770_;
goto v_reusejp_3768_;
}
v_reusejp_3768_:
{
return v___x_3769_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(lean_object* v_x_3773_, lean_object* v_x_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_){
_start:
{
if (lean_obj_tag(v_x_3773_) == 0)
{
lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; 
v___x_3778_ = l_List_reverse___redArg(v_x_3774_);
v___x_3779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3779_, 0, v___x_3778_);
lean_ctor_set(v___x_3779_, 1, v___y_3776_);
v___x_3780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3780_, 0, v___x_3779_);
return v___x_3780_;
}
else
{
lean_object* v_head_3781_; lean_object* v_tail_3782_; lean_object* v___x_3784_; uint8_t v_isShared_3785_; uint8_t v_isSharedCheck_3802_; 
v_head_3781_ = lean_ctor_get(v_x_3773_, 0);
v_tail_3782_ = lean_ctor_get(v_x_3773_, 1);
v_isSharedCheck_3802_ = !lean_is_exclusive(v_x_3773_);
if (v_isSharedCheck_3802_ == 0)
{
v___x_3784_ = v_x_3773_;
v_isShared_3785_ = v_isSharedCheck_3802_;
goto v_resetjp_3783_;
}
else
{
lean_inc(v_tail_3782_);
lean_inc(v_head_3781_);
lean_dec(v_x_3773_);
v___x_3784_ = lean_box(0);
v_isShared_3785_ = v_isSharedCheck_3802_;
goto v_resetjp_3783_;
}
v_resetjp_3783_:
{
lean_object* v___x_3786_; 
v___x_3786_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_head_3781_, v___y_3775_, v___y_3776_);
if (lean_obj_tag(v___x_3786_) == 0)
{
lean_object* v_a_3787_; lean_object* v_fst_3788_; lean_object* v_snd_3789_; lean_object* v___x_3791_; 
v_a_3787_ = lean_ctor_get(v___x_3786_, 0);
lean_inc(v_a_3787_);
lean_dec_ref_known(v___x_3786_, 1);
v_fst_3788_ = lean_ctor_get(v_a_3787_, 0);
lean_inc(v_fst_3788_);
v_snd_3789_ = lean_ctor_get(v_a_3787_, 1);
lean_inc(v_snd_3789_);
lean_dec(v_a_3787_);
if (v_isShared_3785_ == 0)
{
lean_ctor_set(v___x_3784_, 1, v_x_3774_);
lean_ctor_set(v___x_3784_, 0, v_fst_3788_);
v___x_3791_ = v___x_3784_;
goto v_reusejp_3790_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_fst_3788_);
lean_ctor_set(v_reuseFailAlloc_3793_, 1, v_x_3774_);
v___x_3791_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3790_;
}
v_reusejp_3790_:
{
v_x_3773_ = v_tail_3782_;
v_x_3774_ = v___x_3791_;
v___y_3776_ = v_snd_3789_;
goto _start;
}
}
else
{
lean_object* v_a_3794_; lean_object* v___x_3796_; uint8_t v_isShared_3797_; uint8_t v_isSharedCheck_3801_; 
lean_del_object(v___x_3784_);
lean_dec(v_tail_3782_);
lean_dec(v_x_3774_);
v_a_3794_ = lean_ctor_get(v___x_3786_, 0);
v_isSharedCheck_3801_ = !lean_is_exclusive(v___x_3786_);
if (v_isSharedCheck_3801_ == 0)
{
v___x_3796_ = v___x_3786_;
v_isShared_3797_ = v_isSharedCheck_3801_;
goto v_resetjp_3795_;
}
else
{
lean_inc(v_a_3794_);
lean_dec(v___x_3786_);
v___x_3796_ = lean_box(0);
v_isShared_3797_ = v_isSharedCheck_3801_;
goto v_resetjp_3795_;
}
v_resetjp_3795_:
{
lean_object* v___x_3799_; 
if (v_isShared_3797_ == 0)
{
v___x_3799_ = v___x_3796_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v_a_3794_);
v___x_3799_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
return v___x_3799_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(lean_object* v_x_3803_, lean_object* v_x_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_){
_start:
{
if (lean_obj_tag(v_x_3803_) == 0)
{
lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; 
v___x_3808_ = l_List_reverse___redArg(v_x_3804_);
v___x_3809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3809_, 0, v___x_3808_);
lean_ctor_set(v___x_3809_, 1, v___y_3806_);
v___x_3810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3810_, 0, v___x_3809_);
return v___x_3810_;
}
else
{
lean_object* v_head_3811_; lean_object* v_tail_3812_; lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3873_; 
v_head_3811_ = lean_ctor_get(v_x_3803_, 0);
v_tail_3812_ = lean_ctor_get(v_x_3803_, 1);
v_isSharedCheck_3873_ = !lean_is_exclusive(v_x_3803_);
if (v_isSharedCheck_3873_ == 0)
{
v___x_3814_ = v_x_3803_;
v_isShared_3815_ = v_isSharedCheck_3873_;
goto v_resetjp_3813_;
}
else
{
lean_inc(v_tail_3812_);
lean_inc(v_head_3811_);
lean_dec(v_x_3803_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3873_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
lean_object* v_toConstantVal_3816_; lean_object* v_all_3817_; lean_object* v_numParams_3818_; lean_object* v_numIndices_3819_; lean_object* v_numMotives_3820_; lean_object* v_numMinors_3821_; lean_object* v_rules_3822_; uint8_t v_k_3823_; uint8_t v_isUnsafe_3824_; lean_object* v___x_3826_; uint8_t v_isShared_3827_; uint8_t v_isSharedCheck_3872_; 
v_toConstantVal_3816_ = lean_ctor_get(v_head_3811_, 0);
v_all_3817_ = lean_ctor_get(v_head_3811_, 1);
v_numParams_3818_ = lean_ctor_get(v_head_3811_, 2);
v_numIndices_3819_ = lean_ctor_get(v_head_3811_, 3);
v_numMotives_3820_ = lean_ctor_get(v_head_3811_, 4);
v_numMinors_3821_ = lean_ctor_get(v_head_3811_, 5);
v_rules_3822_ = lean_ctor_get(v_head_3811_, 6);
v_k_3823_ = lean_ctor_get_uint8(v_head_3811_, sizeof(void*)*7);
v_isUnsafe_3824_ = lean_ctor_get_uint8(v_head_3811_, sizeof(void*)*7 + 1);
v_isSharedCheck_3872_ = !lean_is_exclusive(v_head_3811_);
if (v_isSharedCheck_3872_ == 0)
{
v___x_3826_ = v_head_3811_;
v_isShared_3827_ = v_isSharedCheck_3872_;
goto v_resetjp_3825_;
}
else
{
lean_inc(v_rules_3822_);
lean_inc(v_numMinors_3821_);
lean_inc(v_numMotives_3820_);
lean_inc(v_numIndices_3819_);
lean_inc(v_numParams_3818_);
lean_inc(v_all_3817_);
lean_inc(v_toConstantVal_3816_);
lean_dec(v_head_3811_);
v___x_3826_ = lean_box(0);
v_isShared_3827_ = v_isSharedCheck_3872_;
goto v_resetjp_3825_;
}
v_resetjp_3825_:
{
lean_object* v___x_3828_; 
v___x_3828_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3816_, v___y_3805_, v___y_3806_);
if (lean_obj_tag(v___x_3828_) == 0)
{
lean_object* v_a_3829_; lean_object* v_fst_3830_; lean_object* v_snd_3831_; lean_object* v___x_3832_; 
v_a_3829_ = lean_ctor_get(v___x_3828_, 0);
lean_inc(v_a_3829_);
lean_dec_ref_known(v___x_3828_, 1);
v_fst_3830_ = lean_ctor_get(v_a_3829_, 0);
lean_inc(v_fst_3830_);
v_snd_3831_ = lean_ctor_get(v_a_3829_, 1);
lean_inc(v_snd_3831_);
lean_dec(v_a_3829_);
v___x_3832_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3817_, v___y_3805_, v_snd_3831_);
if (lean_obj_tag(v___x_3832_) == 0)
{
lean_object* v_a_3833_; lean_object* v_fst_3834_; lean_object* v_snd_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
v_a_3833_ = lean_ctor_get(v___x_3832_, 0);
lean_inc(v_a_3833_);
lean_dec_ref_known(v___x_3832_, 1);
v_fst_3834_ = lean_ctor_get(v_a_3833_, 0);
lean_inc(v_fst_3834_);
v_snd_3835_ = lean_ctor_get(v_a_3833_, 1);
lean_inc(v_snd_3835_);
lean_dec(v_a_3833_);
v___x_3836_ = lean_box(0);
v___x_3837_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_rules_3822_, v___x_3836_, v___y_3805_, v_snd_3835_);
if (lean_obj_tag(v___x_3837_) == 0)
{
lean_object* v_a_3838_; lean_object* v_fst_3839_; lean_object* v_snd_3840_; lean_object* v___x_3842_; 
v_a_3838_ = lean_ctor_get(v___x_3837_, 0);
lean_inc(v_a_3838_);
lean_dec_ref_known(v___x_3837_, 1);
v_fst_3839_ = lean_ctor_get(v_a_3838_, 0);
lean_inc(v_fst_3839_);
v_snd_3840_ = lean_ctor_get(v_a_3838_, 1);
lean_inc(v_snd_3840_);
lean_dec(v_a_3838_);
if (v_isShared_3827_ == 0)
{
lean_ctor_set(v___x_3826_, 6, v_fst_3834_);
lean_ctor_set(v___x_3826_, 5, v_fst_3839_);
lean_ctor_set(v___x_3826_, 4, v_numParams_3818_);
lean_ctor_set(v___x_3826_, 3, v_numMotives_3820_);
lean_ctor_set(v___x_3826_, 2, v_numMinors_3821_);
lean_ctor_set(v___x_3826_, 1, v_numIndices_3819_);
lean_ctor_set(v___x_3826_, 0, v_fst_3830_);
v___x_3842_ = v___x_3826_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3847_; 
v_reuseFailAlloc_3847_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_3847_, 0, v_fst_3830_);
lean_ctor_set(v_reuseFailAlloc_3847_, 1, v_numIndices_3819_);
lean_ctor_set(v_reuseFailAlloc_3847_, 2, v_numMinors_3821_);
lean_ctor_set(v_reuseFailAlloc_3847_, 3, v_numMotives_3820_);
lean_ctor_set(v_reuseFailAlloc_3847_, 4, v_numParams_3818_);
lean_ctor_set(v_reuseFailAlloc_3847_, 5, v_fst_3839_);
lean_ctor_set(v_reuseFailAlloc_3847_, 6, v_fst_3834_);
v___x_3842_ = v_reuseFailAlloc_3847_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
lean_object* v___x_3844_; 
lean_ctor_set_uint8(v___x_3842_, sizeof(void*)*7, v_isUnsafe_3824_);
lean_ctor_set_uint8(v___x_3842_, sizeof(void*)*7 + 1, v_k_3823_);
if (v_isShared_3815_ == 0)
{
lean_ctor_set(v___x_3814_, 1, v_x_3804_);
lean_ctor_set(v___x_3814_, 0, v___x_3842_);
v___x_3844_ = v___x_3814_;
goto v_reusejp_3843_;
}
else
{
lean_object* v_reuseFailAlloc_3846_; 
v_reuseFailAlloc_3846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3846_, 0, v___x_3842_);
lean_ctor_set(v_reuseFailAlloc_3846_, 1, v_x_3804_);
v___x_3844_ = v_reuseFailAlloc_3846_;
goto v_reusejp_3843_;
}
v_reusejp_3843_:
{
v_x_3803_ = v_tail_3812_;
v_x_3804_ = v___x_3844_;
v___y_3806_ = v_snd_3840_;
goto _start;
}
}
}
else
{
lean_object* v_a_3848_; lean_object* v___x_3850_; uint8_t v_isShared_3851_; uint8_t v_isSharedCheck_3855_; 
lean_dec(v_fst_3834_);
lean_dec(v_fst_3830_);
lean_del_object(v___x_3826_);
lean_dec(v_numMinors_3821_);
lean_dec(v_numMotives_3820_);
lean_dec(v_numIndices_3819_);
lean_dec(v_numParams_3818_);
lean_del_object(v___x_3814_);
lean_dec(v_tail_3812_);
lean_dec(v_x_3804_);
v_a_3848_ = lean_ctor_get(v___x_3837_, 0);
v_isSharedCheck_3855_ = !lean_is_exclusive(v___x_3837_);
if (v_isSharedCheck_3855_ == 0)
{
v___x_3850_ = v___x_3837_;
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
else
{
lean_inc(v_a_3848_);
lean_dec(v___x_3837_);
v___x_3850_ = lean_box(0);
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
v_resetjp_3849_:
{
lean_object* v___x_3853_; 
if (v_isShared_3851_ == 0)
{
v___x_3853_ = v___x_3850_;
goto v_reusejp_3852_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v_a_3848_);
v___x_3853_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3852_;
}
v_reusejp_3852_:
{
return v___x_3853_;
}
}
}
}
else
{
lean_object* v_a_3856_; lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3863_; 
lean_dec(v_fst_3830_);
lean_del_object(v___x_3826_);
lean_dec(v_rules_3822_);
lean_dec(v_numMinors_3821_);
lean_dec(v_numMotives_3820_);
lean_dec(v_numIndices_3819_);
lean_dec(v_numParams_3818_);
lean_del_object(v___x_3814_);
lean_dec(v_tail_3812_);
lean_dec(v_x_3804_);
v_a_3856_ = lean_ctor_get(v___x_3832_, 0);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3832_);
if (v_isSharedCheck_3863_ == 0)
{
v___x_3858_ = v___x_3832_;
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
else
{
lean_inc(v_a_3856_);
lean_dec(v___x_3832_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3861_; 
if (v_isShared_3859_ == 0)
{
v___x_3861_ = v___x_3858_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_a_3856_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
}
}
else
{
lean_object* v_a_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3871_; 
lean_del_object(v___x_3826_);
lean_dec(v_rules_3822_);
lean_dec(v_numMinors_3821_);
lean_dec(v_numMotives_3820_);
lean_dec(v_numIndices_3819_);
lean_dec(v_numParams_3818_);
lean_dec(v_all_3817_);
lean_del_object(v___x_3814_);
lean_dec(v_tail_3812_);
lean_dec(v_x_3804_);
v_a_3864_ = lean_ctor_get(v___x_3828_, 0);
v_isSharedCheck_3871_ = !lean_is_exclusive(v___x_3828_);
if (v_isSharedCheck_3871_ == 0)
{
v___x_3866_ = v___x_3828_;
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_a_3864_);
lean_dec(v___x_3828_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v___x_3869_; 
if (v_isShared_3867_ == 0)
{
v___x_3869_ = v___x_3866_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v_a_3864_);
v___x_3869_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
return v___x_3869_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(uint8_t v___x_3912_, lean_object* v_as_x27_3913_, lean_object* v_b_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_){
_start:
{
if (lean_obj_tag(v_as_x27_3913_) == 0)
{
lean_object* v___x_3918_; lean_object* v___x_3919_; 
v___x_3918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3918_, 0, v_b_3914_);
lean_ctor_set(v___x_3918_, 1, v___y_3916_);
v___x_3919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3919_, 0, v___x_3918_);
return v___x_3919_;
}
else
{
lean_object* v_head_3920_; lean_object* v_tail_3921_; lean_object* v_env_3922_; lean_object* v___x_3923_; lean_object* v___y_3925_; lean_object* v___y_3926_; lean_object* v___x_3954_; 
lean_dec_ref(v_b_3914_);
v_head_3920_ = lean_ctor_get(v_as_x27_3913_, 0);
v_tail_3921_ = lean_ctor_get(v_as_x27_3913_, 1);
v_env_3922_ = lean_ctor_get(v___y_3915_, 0);
v___x_3923_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
lean_inc(v_head_3920_);
lean_inc_ref(v_env_3922_);
v___x_3954_ = l_Lean_Environment_find_x3f(v_env_3922_, v_head_3920_, v___x_3912_);
if (lean_obj_tag(v___x_3954_) == 1)
{
lean_object* v_val_3955_; 
v_val_3955_ = lean_ctor_get(v___x_3954_, 0);
lean_inc(v_val_3955_);
lean_dec_ref_known(v___x_3954_, 1);
if (lean_obj_tag(v_val_3955_) == 4)
{
lean_object* v_val_3956_; lean_object* v_visitedNames_3957_; lean_object* v_visitedLevels_3958_; lean_object* v_visitedExprs_3959_; lean_object* v_visitedConstants_3960_; lean_object* v_noMDataExprs_3961_; uint8_t v_exportMData_3962_; uint8_t v_exportUnsafe_3963_; uint8_t v_ignoreMissing_3964_; lean_object* v_recursorMap_3965_; lean_object* v___x_3967_; uint8_t v_isShared_3968_; uint8_t v_isSharedCheck_4007_; 
v_val_3956_ = lean_ctor_get(v_val_3955_, 0);
lean_inc_ref(v_val_3956_);
lean_dec_ref_known(v_val_3955_, 1);
v_visitedNames_3957_ = lean_ctor_get(v___y_3916_, 0);
v_visitedLevels_3958_ = lean_ctor_get(v___y_3916_, 1);
v_visitedExprs_3959_ = lean_ctor_get(v___y_3916_, 2);
v_visitedConstants_3960_ = lean_ctor_get(v___y_3916_, 3);
v_noMDataExprs_3961_ = lean_ctor_get(v___y_3916_, 4);
v_exportMData_3962_ = lean_ctor_get_uint8(v___y_3916_, sizeof(void*)*6);
v_exportUnsafe_3963_ = lean_ctor_get_uint8(v___y_3916_, sizeof(void*)*6 + 1);
v_ignoreMissing_3964_ = lean_ctor_get_uint8(v___y_3916_, sizeof(void*)*6 + 2);
v_recursorMap_3965_ = lean_ctor_get(v___y_3916_, 5);
v_isSharedCheck_4007_ = !lean_is_exclusive(v___y_3916_);
if (v_isSharedCheck_4007_ == 0)
{
v___x_3967_ = v___y_3916_;
v_isShared_3968_ = v_isSharedCheck_4007_;
goto v_resetjp_3966_;
}
else
{
lean_inc(v_recursorMap_3965_);
lean_inc(v_noMDataExprs_3961_);
lean_inc(v_visitedConstants_3960_);
lean_inc(v_visitedExprs_3959_);
lean_inc(v_visitedLevels_3958_);
lean_inc(v_visitedNames_3957_);
lean_dec(v___y_3916_);
v___x_3967_ = lean_box(0);
v_isShared_3968_ = v_isSharedCheck_4007_;
goto v_resetjp_3966_;
}
v_resetjp_3966_:
{
lean_object* v_toConstantVal_3969_; uint8_t v_kind_3970_; lean_object* v___x_3971_; lean_object* v___x_3973_; 
v_toConstantVal_3969_ = lean_ctor_get(v_val_3956_, 0);
lean_inc_ref(v_toConstantVal_3969_);
v_kind_3970_ = lean_ctor_get_uint8(v_val_3956_, sizeof(void*)*1);
lean_dec_ref(v_val_3956_);
lean_inc(v_head_3920_);
v___x_3971_ = l_Lean_NameHashSet_insert(v_visitedConstants_3960_, v_head_3920_);
if (v_isShared_3968_ == 0)
{
lean_ctor_set(v___x_3967_, 3, v___x_3971_);
v___x_3973_ = v___x_3967_;
goto v_reusejp_3972_;
}
else
{
lean_object* v_reuseFailAlloc_4006_; 
v_reuseFailAlloc_4006_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4006_, 0, v_visitedNames_3957_);
lean_ctor_set(v_reuseFailAlloc_4006_, 1, v_visitedLevels_3958_);
lean_ctor_set(v_reuseFailAlloc_4006_, 2, v_visitedExprs_3959_);
lean_ctor_set(v_reuseFailAlloc_4006_, 3, v___x_3971_);
lean_ctor_set(v_reuseFailAlloc_4006_, 4, v_noMDataExprs_3961_);
lean_ctor_set(v_reuseFailAlloc_4006_, 5, v_recursorMap_3965_);
lean_ctor_set_uint8(v_reuseFailAlloc_4006_, sizeof(void*)*6, v_exportMData_3962_);
lean_ctor_set_uint8(v_reuseFailAlloc_4006_, sizeof(void*)*6 + 1, v_exportUnsafe_3963_);
lean_ctor_set_uint8(v_reuseFailAlloc_4006_, sizeof(void*)*6 + 2, v_ignoreMissing_3964_);
v___x_3973_ = v_reuseFailAlloc_4006_;
goto v_reusejp_3972_;
}
v_reusejp_3972_:
{
lean_object* v___x_3974_; 
v___x_3974_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3969_, v___y_3915_, v___x_3973_);
if (lean_obj_tag(v___x_3974_) == 0)
{
lean_object* v_a_3975_; lean_object* v_fst_3976_; lean_object* v_snd_3977_; lean_object* v___x_3979_; uint8_t v_isShared_3980_; uint8_t v_isSharedCheck_3997_; 
v_a_3975_ = lean_ctor_get(v___x_3974_, 0);
lean_inc(v_a_3975_);
lean_dec_ref_known(v___x_3974_, 1);
v_fst_3976_ = lean_ctor_get(v_a_3975_, 0);
v_snd_3977_ = lean_ctor_get(v_a_3975_, 1);
v_isSharedCheck_3997_ = !lean_is_exclusive(v_a_3975_);
if (v_isSharedCheck_3997_ == 0)
{
v___x_3979_ = v_a_3975_;
v_isShared_3980_ = v_isSharedCheck_3997_;
goto v_resetjp_3978_;
}
else
{
lean_inc(v_snd_3977_);
lean_inc(v_fst_3976_);
lean_dec(v_a_3975_);
v___x_3979_ = lean_box(0);
v_isShared_3980_ = v_isSharedCheck_3997_;
goto v_resetjp_3978_;
}
v_resetjp_3978_:
{
lean_object* v___x_3981_; lean_object* v___x_3983_; 
v___x_3981_ = l___private_LeanExport_Basic_0__Lean_QuotKind_spelling(v_kind_3970_);
if (v_isShared_3980_ == 0)
{
lean_ctor_set_tag(v___x_3979_, 4);
lean_ctor_set(v___x_3979_, 1, v___x_3981_);
v___x_3983_ = v___x_3979_;
goto v_reusejp_3982_;
}
else
{
lean_object* v_reuseFailAlloc_3996_; 
v_reuseFailAlloc_3996_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3996_, 0, v_fst_3976_);
lean_ctor_set(v_reuseFailAlloc_3996_, 1, v___x_3981_);
v___x_3983_ = v_reuseFailAlloc_3996_;
goto v_reusejp_3982_;
}
v_reusejp_3982_:
{
lean_object* v___x_3984_; 
v___x_3984_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3983_, v___y_3915_, v_snd_3977_);
if (lean_obj_tag(v___x_3984_) == 0)
{
lean_object* v_a_3985_; lean_object* v_snd_3986_; 
v_a_3985_ = lean_ctor_get(v___x_3984_, 0);
lean_inc(v_a_3985_);
lean_dec_ref_known(v___x_3984_, 1);
v_snd_3986_ = lean_ctor_get(v_a_3985_, 1);
lean_inc(v_snd_3986_);
lean_dec(v_a_3985_);
v_as_x27_3913_ = v_tail_3921_;
v_b_3914_ = v___x_3923_;
v___y_3916_ = v_snd_3986_;
goto _start;
}
else
{
lean_object* v_a_3988_; lean_object* v___x_3990_; uint8_t v_isShared_3991_; uint8_t v_isSharedCheck_3995_; 
v_a_3988_ = lean_ctor_get(v___x_3984_, 0);
v_isSharedCheck_3995_ = !lean_is_exclusive(v___x_3984_);
if (v_isSharedCheck_3995_ == 0)
{
v___x_3990_ = v___x_3984_;
v_isShared_3991_ = v_isSharedCheck_3995_;
goto v_resetjp_3989_;
}
else
{
lean_inc(v_a_3988_);
lean_dec(v___x_3984_);
v___x_3990_ = lean_box(0);
v_isShared_3991_ = v_isSharedCheck_3995_;
goto v_resetjp_3989_;
}
v_resetjp_3989_:
{
lean_object* v___x_3993_; 
if (v_isShared_3991_ == 0)
{
v___x_3993_ = v___x_3990_;
goto v_reusejp_3992_;
}
else
{
lean_object* v_reuseFailAlloc_3994_; 
v_reuseFailAlloc_3994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3994_, 0, v_a_3988_);
v___x_3993_ = v_reuseFailAlloc_3994_;
goto v_reusejp_3992_;
}
v_reusejp_3992_:
{
return v___x_3993_;
}
}
}
}
}
}
else
{
lean_object* v_a_3998_; lean_object* v___x_4000_; uint8_t v_isShared_4001_; uint8_t v_isSharedCheck_4005_; 
v_a_3998_ = lean_ctor_get(v___x_3974_, 0);
v_isSharedCheck_4005_ = !lean_is_exclusive(v___x_3974_);
if (v_isSharedCheck_4005_ == 0)
{
v___x_4000_ = v___x_3974_;
v_isShared_4001_ = v_isSharedCheck_4005_;
goto v_resetjp_3999_;
}
else
{
lean_inc(v_a_3998_);
lean_dec(v___x_3974_);
v___x_4000_ = lean_box(0);
v_isShared_4001_ = v_isSharedCheck_4005_;
goto v_resetjp_3999_;
}
v_resetjp_3999_:
{
lean_object* v___x_4003_; 
if (v_isShared_4001_ == 0)
{
v___x_4003_ = v___x_4000_;
goto v_reusejp_4002_;
}
else
{
lean_object* v_reuseFailAlloc_4004_; 
v_reuseFailAlloc_4004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4004_, 0, v_a_3998_);
v___x_4003_ = v_reuseFailAlloc_4004_;
goto v_reusejp_4002_;
}
v_reusejp_4002_:
{
return v___x_4003_;
}
}
}
}
}
}
else
{
lean_dec(v_val_3955_);
v___y_3925_ = v___y_3915_;
v___y_3926_ = v___y_3916_;
goto v___jp_3924_;
}
}
else
{
lean_dec(v___x_3954_);
v___y_3925_ = v___y_3915_;
v___y_3926_ = v___y_3916_;
goto v___jp_3924_;
}
v___jp_3924_:
{
uint8_t v_ignoreMissing_3927_; 
v_ignoreMissing_3927_ = lean_ctor_get_uint8(v___y_3926_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_3927_ == 0)
{
lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; uint8_t v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; 
v___x_3928_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3929_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_3930_ = lean_unsigned_to_nat(296u);
v___x_3931_ = lean_unsigned_to_nat(52u);
v___x_3932_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_3933_ = 1;
lean_inc(v_head_3920_);
v___x_3934_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_head_3920_, v___x_3933_);
v___x_3935_ = lean_string_append(v___x_3932_, v___x_3934_);
lean_dec_ref(v___x_3934_);
v___x_3936_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2));
v___x_3937_ = lean_string_append(v___x_3935_, v___x_3936_);
v___x_3938_ = l_mkPanicMessageWithDecl(v___x_3928_, v___x_3929_, v___x_3930_, v___x_3931_, v___x_3937_);
lean_dec_ref(v___x_3937_);
v___x_3939_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_3938_, v___y_3925_, v___y_3926_);
if (lean_obj_tag(v___x_3939_) == 0)
{
lean_object* v_a_3940_; lean_object* v_snd_3941_; 
v_a_3940_ = lean_ctor_get(v___x_3939_, 0);
lean_inc(v_a_3940_);
lean_dec_ref_known(v___x_3939_, 1);
v_snd_3941_ = lean_ctor_get(v_a_3940_, 1);
lean_inc(v_snd_3941_);
lean_dec(v_a_3940_);
v_as_x27_3913_ = v_tail_3921_;
v_b_3914_ = v___x_3923_;
v___y_3916_ = v_snd_3941_;
goto _start;
}
else
{
lean_object* v_a_3943_; lean_object* v___x_3945_; uint8_t v_isShared_3946_; uint8_t v_isSharedCheck_3950_; 
v_a_3943_ = lean_ctor_get(v___x_3939_, 0);
v_isSharedCheck_3950_ = !lean_is_exclusive(v___x_3939_);
if (v_isSharedCheck_3950_ == 0)
{
v___x_3945_ = v___x_3939_;
v_isShared_3946_ = v_isSharedCheck_3950_;
goto v_resetjp_3944_;
}
else
{
lean_inc(v_a_3943_);
lean_dec(v___x_3939_);
v___x_3945_ = lean_box(0);
v_isShared_3946_ = v_isSharedCheck_3950_;
goto v_resetjp_3944_;
}
v_resetjp_3944_:
{
lean_object* v___x_3948_; 
if (v_isShared_3946_ == 0)
{
v___x_3948_ = v___x_3945_;
goto v_reusejp_3947_;
}
else
{
lean_object* v_reuseFailAlloc_3949_; 
v_reuseFailAlloc_3949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3949_, 0, v_a_3943_);
v___x_3948_ = v_reuseFailAlloc_3949_;
goto v_reusejp_3947_;
}
v_reusejp_3947_:
{
return v___x_3948_;
}
}
}
}
else
{
lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v___x_3951_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4));
v___x_3952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3952_, 0, v___x_3951_);
lean_ctor_set(v___x_3952_, 1, v___y_3926_);
v___x_3953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3952_);
return v___x_3953_;
}
}
}
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__13(void){
_start:
{
lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; 
v___x_4010_ = l_Lean_NameSet_empty;
v___x_4011_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4012_, 0, v___x_4011_);
lean_ctor_set(v___x_4012_, 1, v___x_4010_);
return v___x_4012_;
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__14(void){
_start:
{
lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; 
v___x_4013_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__13, &l_LeanExport_dumpConstant___closed__13_once, _init_l_LeanExport_dumpConstant___closed__13);
v___x_4014_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4015_, 0, v___x_4014_);
lean_ctor_set(v___x_4015_, 1, v___x_4013_);
return v___x_4015_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; 
v___x_4018_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__1));
v___x_4019_ = lean_unsigned_to_nat(11u);
v___x_4020_ = lean_unsigned_to_nat(317u);
v___x_4021_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4022_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4023_ = l_mkPanicMessageWithDecl(v___x_4022_, v___x_4021_, v___x_4020_, v___x_4019_, v___x_4018_);
return v___x_4023_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; 
v___x_4025_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3));
v___x_4026_ = lean_unsigned_to_nat(6u);
v___x_4027_ = lean_unsigned_to_nat(305u);
v___x_4028_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4029_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4030_ = l_mkPanicMessageWithDecl(v___x_4029_, v___x_4028_, v___x_4027_, v___x_4026_, v___x_4025_);
return v___x_4030_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(uint8_t v___x_4031_, lean_object* v_val_4032_, lean_object* v_as_x27_4033_, lean_object* v_b_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
if (lean_obj_tag(v_as_x27_4033_) == 0)
{
lean_object* v___x_4038_; lean_object* v___x_4039_; 
v___x_4038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4038_, 0, v_b_4034_);
lean_ctor_set(v___x_4038_, 1, v___y_4036_);
v___x_4039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4039_, 0, v___x_4038_);
return v___x_4039_;
}
else
{
lean_object* v_head_4040_; lean_object* v_tail_4041_; lean_object* v___y_4043_; lean_object* v_snd_4074_; lean_object* v_fst_4075_; lean_object* v_fst_4076_; lean_object* v_snd_4077_; lean_object* v___y_4079_; lean_object* v_toConstantVal_4080_; lean_object* v_ctors_4081_; uint8_t v___y_4082_; lean_object* v___y_4161_; lean_object* v_env_4172_; lean_object* v___x_4173_; 
v_head_4040_ = lean_ctor_get(v_as_x27_4033_, 0);
v_tail_4041_ = lean_ctor_get(v_as_x27_4033_, 1);
v_snd_4074_ = lean_ctor_get(v_b_4034_, 1);
lean_inc(v_snd_4074_);
v_fst_4075_ = lean_ctor_get(v_b_4034_, 0);
lean_inc(v_fst_4075_);
lean_dec_ref(v_b_4034_);
v_fst_4076_ = lean_ctor_get(v_snd_4074_, 0);
lean_inc(v_fst_4076_);
v_snd_4077_ = lean_ctor_get(v_snd_4074_, 1);
lean_inc(v_snd_4077_);
lean_dec(v_snd_4074_);
v_env_4172_ = lean_ctor_get(v___y_4035_, 0);
lean_inc(v_head_4040_);
lean_inc_ref(v_env_4172_);
v___x_4173_ = l_Lean_Environment_find_x3f(v_env_4172_, v_head_4040_, v___x_4031_);
if (lean_obj_tag(v___x_4173_) == 0)
{
lean_object* v___x_4174_; lean_object* v___x_4175_; 
v___x_4174_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_4175_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_4174_);
v___y_4161_ = v___x_4175_;
goto v___jp_4160_;
}
else
{
lean_object* v_val_4176_; 
v_val_4176_ = lean_ctor_get(v___x_4173_, 0);
lean_inc(v_val_4176_);
lean_dec_ref_known(v___x_4173_, 1);
v___y_4161_ = v_val_4176_;
goto v___jp_4160_;
}
v___jp_4042_:
{
if (lean_obj_tag(v___y_4043_) == 0)
{
lean_object* v_a_4044_; lean_object* v___x_4046_; uint8_t v_isShared_4047_; uint8_t v_isSharedCheck_4065_; 
v_a_4044_ = lean_ctor_get(v___y_4043_, 0);
v_isSharedCheck_4065_ = !lean_is_exclusive(v___y_4043_);
if (v_isSharedCheck_4065_ == 0)
{
v___x_4046_ = v___y_4043_;
v_isShared_4047_ = v_isSharedCheck_4065_;
goto v_resetjp_4045_;
}
else
{
lean_inc(v_a_4044_);
lean_dec(v___y_4043_);
v___x_4046_ = lean_box(0);
v_isShared_4047_ = v_isSharedCheck_4065_;
goto v_resetjp_4045_;
}
v_resetjp_4045_:
{
lean_object* v_fst_4048_; 
v_fst_4048_ = lean_ctor_get(v_a_4044_, 0);
lean_inc(v_fst_4048_);
if (lean_obj_tag(v_fst_4048_) == 0)
{
lean_object* v_snd_4049_; lean_object* v___x_4051_; uint8_t v_isShared_4052_; uint8_t v_isSharedCheck_4060_; 
v_snd_4049_ = lean_ctor_get(v_a_4044_, 1);
v_isSharedCheck_4060_ = !lean_is_exclusive(v_a_4044_);
if (v_isSharedCheck_4060_ == 0)
{
lean_object* v_unused_4061_; 
v_unused_4061_ = lean_ctor_get(v_a_4044_, 0);
lean_dec(v_unused_4061_);
v___x_4051_ = v_a_4044_;
v_isShared_4052_ = v_isSharedCheck_4060_;
goto v_resetjp_4050_;
}
else
{
lean_inc(v_snd_4049_);
lean_dec(v_a_4044_);
v___x_4051_ = lean_box(0);
v_isShared_4052_ = v_isSharedCheck_4060_;
goto v_resetjp_4050_;
}
v_resetjp_4050_:
{
lean_object* v_a_4053_; lean_object* v___x_4055_; 
v_a_4053_ = lean_ctor_get(v_fst_4048_, 0);
lean_inc(v_a_4053_);
lean_dec_ref_known(v_fst_4048_, 1);
if (v_isShared_4052_ == 0)
{
lean_ctor_set(v___x_4051_, 0, v_a_4053_);
v___x_4055_ = v___x_4051_;
goto v_reusejp_4054_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_a_4053_);
lean_ctor_set(v_reuseFailAlloc_4059_, 1, v_snd_4049_);
v___x_4055_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4054_;
}
v_reusejp_4054_:
{
lean_object* v___x_4057_; 
if (v_isShared_4047_ == 0)
{
lean_ctor_set(v___x_4046_, 0, v___x_4055_);
v___x_4057_ = v___x_4046_;
goto v_reusejp_4056_;
}
else
{
lean_object* v_reuseFailAlloc_4058_; 
v_reuseFailAlloc_4058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4058_, 0, v___x_4055_);
v___x_4057_ = v_reuseFailAlloc_4058_;
goto v_reusejp_4056_;
}
v_reusejp_4056_:
{
return v___x_4057_;
}
}
}
}
else
{
lean_object* v_snd_4062_; lean_object* v_a_4063_; 
lean_del_object(v___x_4046_);
v_snd_4062_ = lean_ctor_get(v_a_4044_, 1);
lean_inc(v_snd_4062_);
lean_dec(v_a_4044_);
v_a_4063_ = lean_ctor_get(v_fst_4048_, 0);
lean_inc(v_a_4063_);
lean_dec_ref_known(v_fst_4048_, 1);
v_as_x27_4033_ = v_tail_4041_;
v_b_4034_ = v_a_4063_;
v___y_4036_ = v_snd_4062_;
goto _start;
}
}
}
else
{
lean_object* v_a_4066_; lean_object* v___x_4068_; uint8_t v_isShared_4069_; uint8_t v_isSharedCheck_4073_; 
v_a_4066_ = lean_ctor_get(v___y_4043_, 0);
v_isSharedCheck_4073_ = !lean_is_exclusive(v___y_4043_);
if (v_isSharedCheck_4073_ == 0)
{
v___x_4068_ = v___y_4043_;
v_isShared_4069_ = v_isSharedCheck_4073_;
goto v_resetjp_4067_;
}
else
{
lean_inc(v_a_4066_);
lean_dec(v___y_4043_);
v___x_4068_ = lean_box(0);
v_isShared_4069_ = v_isSharedCheck_4073_;
goto v_resetjp_4067_;
}
v_resetjp_4067_:
{
lean_object* v___x_4071_; 
if (v_isShared_4069_ == 0)
{
v___x_4071_ = v___x_4068_;
goto v_reusejp_4070_;
}
else
{
lean_object* v_reuseFailAlloc_4072_; 
v_reuseFailAlloc_4072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4072_, 0, v_a_4066_);
v___x_4071_ = v_reuseFailAlloc_4072_;
goto v_reusejp_4070_;
}
v_reusejp_4070_:
{
return v___x_4071_;
}
}
}
}
v___jp_4078_:
{
lean_object* v___x_4083_; lean_object* v___x_4084_; 
v___x_4083_ = lean_array_push(v_fst_4075_, v___y_4079_);
v___x_4084_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_4082_, v___x_4031_, v_ctors_4081_, v_fst_4076_, v___y_4035_, v___y_4036_);
lean_dec(v_ctors_4081_);
if (lean_obj_tag(v___x_4084_) == 0)
{
lean_object* v_a_4085_; lean_object* v_snd_4086_; lean_object* v_fst_4087_; lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4151_; 
v_a_4085_ = lean_ctor_get(v___x_4084_, 0);
lean_inc(v_a_4085_);
lean_dec_ref_known(v___x_4084_, 1);
v_snd_4086_ = lean_ctor_get(v_a_4085_, 1);
v_fst_4087_ = lean_ctor_get(v_a_4085_, 0);
v_isSharedCheck_4151_ = !lean_is_exclusive(v_a_4085_);
if (v_isSharedCheck_4151_ == 0)
{
v___x_4089_ = v_a_4085_;
v_isShared_4090_ = v_isSharedCheck_4151_;
goto v_resetjp_4088_;
}
else
{
lean_inc(v_snd_4086_);
lean_inc(v_fst_4087_);
lean_dec(v_a_4085_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4151_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
lean_object* v_visitedNames_4091_; lean_object* v_visitedLevels_4092_; lean_object* v_visitedExprs_4093_; lean_object* v_visitedConstants_4094_; lean_object* v_noMDataExprs_4095_; uint8_t v_exportMData_4096_; uint8_t v_exportUnsafe_4097_; uint8_t v_ignoreMissing_4098_; lean_object* v_recursorMap_4099_; lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4150_; 
v_visitedNames_4091_ = lean_ctor_get(v_snd_4086_, 0);
v_visitedLevels_4092_ = lean_ctor_get(v_snd_4086_, 1);
v_visitedExprs_4093_ = lean_ctor_get(v_snd_4086_, 2);
v_visitedConstants_4094_ = lean_ctor_get(v_snd_4086_, 3);
v_noMDataExprs_4095_ = lean_ctor_get(v_snd_4086_, 4);
v_exportMData_4096_ = lean_ctor_get_uint8(v_snd_4086_, sizeof(void*)*6);
v_exportUnsafe_4097_ = lean_ctor_get_uint8(v_snd_4086_, sizeof(void*)*6 + 1);
v_ignoreMissing_4098_ = lean_ctor_get_uint8(v_snd_4086_, sizeof(void*)*6 + 2);
v_recursorMap_4099_ = lean_ctor_get(v_snd_4086_, 5);
v_isSharedCheck_4150_ = !lean_is_exclusive(v_snd_4086_);
if (v_isSharedCheck_4150_ == 0)
{
v___x_4101_ = v_snd_4086_;
v_isShared_4102_ = v_isSharedCheck_4150_;
goto v_resetjp_4100_;
}
else
{
lean_inc(v_recursorMap_4099_);
lean_inc(v_noMDataExprs_4095_);
lean_inc(v_visitedConstants_4094_);
lean_inc(v_visitedExprs_4093_);
lean_inc(v_visitedLevels_4092_);
lean_inc(v_visitedNames_4091_);
lean_dec(v_snd_4086_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4150_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
lean_object* v_type_4103_; lean_object* v___x_4104_; lean_object* v___x_4106_; 
v_type_4103_ = lean_ctor_get(v_toConstantVal_4080_, 2);
lean_inc_ref(v_type_4103_);
lean_dec_ref(v_toConstantVal_4080_);
lean_inc(v_head_4040_);
v___x_4104_ = l_Lean_NameHashSet_insert(v_visitedConstants_4094_, v_head_4040_);
if (v_isShared_4102_ == 0)
{
lean_ctor_set(v___x_4101_, 3, v___x_4104_);
v___x_4106_ = v___x_4101_;
goto v_reusejp_4105_;
}
else
{
lean_object* v_reuseFailAlloc_4149_; 
v_reuseFailAlloc_4149_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4149_, 0, v_visitedNames_4091_);
lean_ctor_set(v_reuseFailAlloc_4149_, 1, v_visitedLevels_4092_);
lean_ctor_set(v_reuseFailAlloc_4149_, 2, v_visitedExprs_4093_);
lean_ctor_set(v_reuseFailAlloc_4149_, 3, v___x_4104_);
lean_ctor_set(v_reuseFailAlloc_4149_, 4, v_noMDataExprs_4095_);
lean_ctor_set(v_reuseFailAlloc_4149_, 5, v_recursorMap_4099_);
lean_ctor_set_uint8(v_reuseFailAlloc_4149_, sizeof(void*)*6, v_exportMData_4096_);
lean_ctor_set_uint8(v_reuseFailAlloc_4149_, sizeof(void*)*6 + 1, v_exportUnsafe_4097_);
lean_ctor_set_uint8(v_reuseFailAlloc_4149_, sizeof(void*)*6 + 2, v_ignoreMissing_4098_);
v___x_4106_ = v_reuseFailAlloc_4149_;
goto v_reusejp_4105_;
}
v_reusejp_4105_:
{
lean_object* v___x_4107_; 
v___x_4107_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4103_, v___y_4035_, v___x_4106_);
if (lean_obj_tag(v___x_4107_) == 0)
{
lean_object* v_a_4108_; lean_object* v_snd_4109_; lean_object* v___x_4111_; uint8_t v_isShared_4112_; uint8_t v_isSharedCheck_4139_; 
v_a_4108_ = lean_ctor_get(v___x_4107_, 0);
lean_inc(v_a_4108_);
lean_dec_ref_known(v___x_4107_, 1);
v_snd_4109_ = lean_ctor_get(v_a_4108_, 1);
v_isSharedCheck_4139_ = !lean_is_exclusive(v_a_4108_);
if (v_isSharedCheck_4139_ == 0)
{
lean_object* v_unused_4140_; 
v_unused_4140_ = lean_ctor_get(v_a_4108_, 0);
lean_dec(v_unused_4140_);
v___x_4111_ = v_a_4108_;
v_isShared_4112_ = v_isSharedCheck_4139_;
goto v_resetjp_4110_;
}
else
{
lean_inc(v_snd_4109_);
lean_dec(v_a_4108_);
v___x_4111_ = lean_box(0);
v_isShared_4112_ = v_isSharedCheck_4139_;
goto v_resetjp_4110_;
}
v_resetjp_4110_:
{
lean_object* v_toConstantVal_4113_; lean_object* v_recursorMap_4114_; lean_object* v_name_4115_; lean_object* v___x_4116_; 
v_toConstantVal_4113_ = lean_ctor_get(v_val_4032_, 0);
v_recursorMap_4114_ = lean_ctor_get(v_snd_4109_, 5);
v_name_4115_ = lean_ctor_get(v_toConstantVal_4113_, 0);
v___x_4116_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_recursorMap_4114_, v_name_4115_);
if (lean_obj_tag(v___x_4116_) == 1)
{
lean_object* v_val_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4121_; 
v_val_4117_ = lean_ctor_get(v___x_4116_, 0);
lean_inc(v_val_4117_);
lean_dec_ref_known(v___x_4116_, 1);
v___x_4118_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__0));
v___x_4119_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___x_4118_, v_snd_4077_, v_val_4117_);
if (v_isShared_4112_ == 0)
{
lean_ctor_set(v___x_4111_, 1, v___x_4119_);
lean_ctor_set(v___x_4111_, 0, v_fst_4087_);
v___x_4121_ = v___x_4111_;
goto v_reusejp_4120_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v_fst_4087_);
lean_ctor_set(v_reuseFailAlloc_4126_, 1, v___x_4119_);
v___x_4121_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4120_;
}
v_reusejp_4120_:
{
lean_object* v___x_4123_; 
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 1, v___x_4121_);
lean_ctor_set(v___x_4089_, 0, v___x_4083_);
v___x_4123_ = v___x_4089_;
goto v_reusejp_4122_;
}
else
{
lean_object* v_reuseFailAlloc_4125_; 
v_reuseFailAlloc_4125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4125_, 0, v___x_4083_);
lean_ctor_set(v_reuseFailAlloc_4125_, 1, v___x_4121_);
v___x_4123_ = v_reuseFailAlloc_4125_;
goto v_reusejp_4122_;
}
v_reusejp_4122_:
{
v_as_x27_4033_ = v_tail_4041_;
v_b_4034_ = v___x_4123_;
v___y_4036_ = v_snd_4109_;
goto _start;
}
}
}
else
{
lean_object* v___x_4127_; lean_object* v___x_4128_; uint8_t v___x_4129_; 
lean_dec(v___x_4116_);
v___x_4127_ = lean_array_get_size(v_fst_4087_);
v___x_4128_ = lean_unsigned_to_nat(0u);
v___x_4129_ = lean_nat_dec_eq(v___x_4127_, v___x_4128_);
if (v___x_4129_ == 0)
{
lean_object* v___x_4130_; lean_object* v___x_4131_; 
lean_del_object(v___x_4111_);
lean_del_object(v___x_4089_);
lean_dec(v_fst_4087_);
lean_dec_ref(v___x_4083_);
lean_dec(v_snd_4077_);
v___x_4130_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2);
v___x_4131_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_4130_, v___y_4035_, v_snd_4109_);
v___y_4043_ = v___x_4131_;
goto v___jp_4042_;
}
else
{
lean_object* v___x_4133_; 
if (v_isShared_4112_ == 0)
{
lean_ctor_set(v___x_4111_, 1, v_snd_4077_);
lean_ctor_set(v___x_4111_, 0, v_fst_4087_);
v___x_4133_ = v___x_4111_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4138_; 
v_reuseFailAlloc_4138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4138_, 0, v_fst_4087_);
lean_ctor_set(v_reuseFailAlloc_4138_, 1, v_snd_4077_);
v___x_4133_ = v_reuseFailAlloc_4138_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
lean_object* v___x_4135_; 
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 1, v___x_4133_);
lean_ctor_set(v___x_4089_, 0, v___x_4083_);
v___x_4135_ = v___x_4089_;
goto v_reusejp_4134_;
}
else
{
lean_object* v_reuseFailAlloc_4137_; 
v_reuseFailAlloc_4137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4137_, 0, v___x_4083_);
lean_ctor_set(v_reuseFailAlloc_4137_, 1, v___x_4133_);
v___x_4135_ = v_reuseFailAlloc_4137_;
goto v_reusejp_4134_;
}
v_reusejp_4134_:
{
v_as_x27_4033_ = v_tail_4041_;
v_b_4034_ = v___x_4135_;
v___y_4036_ = v_snd_4109_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_a_4141_; lean_object* v___x_4143_; uint8_t v_isShared_4144_; uint8_t v_isSharedCheck_4148_; 
lean_del_object(v___x_4089_);
lean_dec(v_fst_4087_);
lean_dec_ref(v___x_4083_);
lean_dec(v_snd_4077_);
v_a_4141_ = lean_ctor_get(v___x_4107_, 0);
v_isSharedCheck_4148_ = !lean_is_exclusive(v___x_4107_);
if (v_isSharedCheck_4148_ == 0)
{
v___x_4143_ = v___x_4107_;
v_isShared_4144_ = v_isSharedCheck_4148_;
goto v_resetjp_4142_;
}
else
{
lean_inc(v_a_4141_);
lean_dec(v___x_4107_);
v___x_4143_ = lean_box(0);
v_isShared_4144_ = v_isSharedCheck_4148_;
goto v_resetjp_4142_;
}
v_resetjp_4142_:
{
lean_object* v___x_4146_; 
if (v_isShared_4144_ == 0)
{
v___x_4146_ = v___x_4143_;
goto v_reusejp_4145_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v_a_4141_);
v___x_4146_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4145_;
}
v_reusejp_4145_:
{
return v___x_4146_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4152_; lean_object* v___x_4154_; uint8_t v_isShared_4155_; uint8_t v_isSharedCheck_4159_; 
lean_dec_ref(v___x_4083_);
lean_dec_ref(v_toConstantVal_4080_);
lean_dec(v_snd_4077_);
v_a_4152_ = lean_ctor_get(v___x_4084_, 0);
v_isSharedCheck_4159_ = !lean_is_exclusive(v___x_4084_);
if (v_isSharedCheck_4159_ == 0)
{
v___x_4154_ = v___x_4084_;
v_isShared_4155_ = v_isSharedCheck_4159_;
goto v_resetjp_4153_;
}
else
{
lean_inc(v_a_4152_);
lean_dec(v___x_4084_);
v___x_4154_ = lean_box(0);
v_isShared_4155_ = v_isSharedCheck_4159_;
goto v_resetjp_4153_;
}
v_resetjp_4153_:
{
lean_object* v___x_4157_; 
if (v_isShared_4155_ == 0)
{
v___x_4157_ = v___x_4154_;
goto v_reusejp_4156_;
}
else
{
lean_object* v_reuseFailAlloc_4158_; 
v_reuseFailAlloc_4158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4158_, 0, v_a_4152_);
v___x_4157_ = v_reuseFailAlloc_4158_;
goto v_reusejp_4156_;
}
v_reusejp_4156_:
{
return v___x_4157_;
}
}
}
}
v___jp_4160_:
{
lean_object* v___x_4162_; uint8_t v_isUnsafe_4163_; 
v___x_4162_ = l_Lean_ConstantInfo_inductiveVal_x21(v___y_4161_);
lean_dec_ref(v___y_4161_);
v_isUnsafe_4163_ = lean_ctor_get_uint8(v___x_4162_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4163_ == 0)
{
lean_object* v_toConstantVal_4164_; lean_object* v_ctors_4165_; uint8_t v___x_4166_; 
v_toConstantVal_4164_ = lean_ctor_get(v___x_4162_, 0);
lean_inc_ref(v_toConstantVal_4164_);
v_ctors_4165_ = lean_ctor_get(v___x_4162_, 4);
lean_inc(v_ctors_4165_);
v___x_4166_ = 1;
v___y_4079_ = v___x_4162_;
v_toConstantVal_4080_ = v_toConstantVal_4164_;
v_ctors_4081_ = v_ctors_4165_;
v___y_4082_ = v___x_4166_;
goto v___jp_4078_;
}
else
{
uint8_t v_exportUnsafe_4167_; 
v_exportUnsafe_4167_ = lean_ctor_get_uint8(v___y_4036_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_4167_ == 0)
{
lean_object* v___x_4168_; lean_object* v___x_4169_; 
lean_dec_ref(v___x_4162_);
lean_dec(v_snd_4077_);
lean_dec(v_fst_4076_);
lean_dec(v_fst_4075_);
v___x_4168_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4);
v___x_4169_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_4168_, v___y_4035_, v___y_4036_);
v___y_4043_ = v___x_4169_;
goto v___jp_4042_;
}
else
{
lean_object* v_toConstantVal_4170_; lean_object* v_ctors_4171_; 
v_toConstantVal_4170_ = lean_ctor_get(v___x_4162_, 0);
lean_inc_ref(v_toConstantVal_4170_);
v_ctors_4171_ = lean_ctor_get(v___x_4162_, 4);
lean_inc(v_ctors_4171_);
v___y_4079_ = v___x_4162_;
v_toConstantVal_4080_ = v_toConstantVal_4170_;
v_ctors_4081_ = v_ctors_4171_;
v___y_4082_ = v_exportUnsafe_4167_;
goto v___jp_4078_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(lean_object* v_as_4177_, size_t v_sz_4178_, size_t v_i_4179_, lean_object* v_b_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_){
_start:
{
uint8_t v___x_4184_; 
v___x_4184_ = lean_usize_dec_lt(v_i_4179_, v_sz_4178_);
if (v___x_4184_ == 0)
{
lean_object* v___x_4185_; lean_object* v___x_4186_; 
v___x_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4185_, 0, v_b_4180_);
lean_ctor_set(v___x_4185_, 1, v___y_4182_);
v___x_4186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4186_, 0, v___x_4185_);
return v___x_4186_;
}
else
{
lean_object* v_visitedNames_4187_; lean_object* v_visitedLevels_4188_; lean_object* v_visitedExprs_4189_; lean_object* v_visitedConstants_4190_; lean_object* v_noMDataExprs_4191_; uint8_t v_exportMData_4192_; uint8_t v_exportUnsafe_4193_; uint8_t v_ignoreMissing_4194_; lean_object* v_recursorMap_4195_; lean_object* v___x_4197_; uint8_t v_isShared_4198_; uint8_t v_isSharedCheck_4214_; 
v_visitedNames_4187_ = lean_ctor_get(v___y_4182_, 0);
v_visitedLevels_4188_ = lean_ctor_get(v___y_4182_, 1);
v_visitedExprs_4189_ = lean_ctor_get(v___y_4182_, 2);
v_visitedConstants_4190_ = lean_ctor_get(v___y_4182_, 3);
v_noMDataExprs_4191_ = lean_ctor_get(v___y_4182_, 4);
v_exportMData_4192_ = lean_ctor_get_uint8(v___y_4182_, sizeof(void*)*6);
v_exportUnsafe_4193_ = lean_ctor_get_uint8(v___y_4182_, sizeof(void*)*6 + 1);
v_ignoreMissing_4194_ = lean_ctor_get_uint8(v___y_4182_, sizeof(void*)*6 + 2);
v_recursorMap_4195_ = lean_ctor_get(v___y_4182_, 5);
v_isSharedCheck_4214_ = !lean_is_exclusive(v___y_4182_);
if (v_isSharedCheck_4214_ == 0)
{
v___x_4197_ = v___y_4182_;
v_isShared_4198_ = v_isSharedCheck_4214_;
goto v_resetjp_4196_;
}
else
{
lean_inc(v_recursorMap_4195_);
lean_inc(v_noMDataExprs_4191_);
lean_inc(v_visitedConstants_4190_);
lean_inc(v_visitedExprs_4189_);
lean_inc(v_visitedLevels_4188_);
lean_inc(v_visitedNames_4187_);
lean_dec(v___y_4182_);
v___x_4197_ = lean_box(0);
v_isShared_4198_ = v_isSharedCheck_4214_;
goto v_resetjp_4196_;
}
v_resetjp_4196_:
{
lean_object* v_a_4199_; lean_object* v_toConstantVal_4200_; lean_object* v_name_4201_; lean_object* v_type_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4206_; 
v_a_4199_ = lean_array_uget_borrowed(v_as_4177_, v_i_4179_);
v_toConstantVal_4200_ = lean_ctor_get(v_a_4199_, 0);
v_name_4201_ = lean_ctor_get(v_toConstantVal_4200_, 0);
v_type_4202_ = lean_ctor_get(v_toConstantVal_4200_, 2);
v___x_4203_ = lean_box(0);
lean_inc(v_name_4201_);
v___x_4204_ = l_Lean_NameHashSet_insert(v_visitedConstants_4190_, v_name_4201_);
if (v_isShared_4198_ == 0)
{
lean_ctor_set(v___x_4197_, 3, v___x_4204_);
v___x_4206_ = v___x_4197_;
goto v_reusejp_4205_;
}
else
{
lean_object* v_reuseFailAlloc_4213_; 
v_reuseFailAlloc_4213_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4213_, 0, v_visitedNames_4187_);
lean_ctor_set(v_reuseFailAlloc_4213_, 1, v_visitedLevels_4188_);
lean_ctor_set(v_reuseFailAlloc_4213_, 2, v_visitedExprs_4189_);
lean_ctor_set(v_reuseFailAlloc_4213_, 3, v___x_4204_);
lean_ctor_set(v_reuseFailAlloc_4213_, 4, v_noMDataExprs_4191_);
lean_ctor_set(v_reuseFailAlloc_4213_, 5, v_recursorMap_4195_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, sizeof(void*)*6, v_exportMData_4192_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, sizeof(void*)*6 + 1, v_exportUnsafe_4193_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, sizeof(void*)*6 + 2, v_ignoreMissing_4194_);
v___x_4206_ = v_reuseFailAlloc_4213_;
goto v_reusejp_4205_;
}
v_reusejp_4205_:
{
lean_object* v___x_4207_; 
lean_inc_ref(v_type_4202_);
v___x_4207_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4202_, v___y_4181_, v___x_4206_);
if (lean_obj_tag(v___x_4207_) == 0)
{
lean_object* v_a_4208_; lean_object* v_snd_4209_; size_t v___x_4210_; size_t v___x_4211_; 
v_a_4208_ = lean_ctor_get(v___x_4207_, 0);
lean_inc(v_a_4208_);
lean_dec_ref_known(v___x_4207_, 1);
v_snd_4209_ = lean_ctor_get(v_a_4208_, 1);
lean_inc(v_snd_4209_);
lean_dec(v_a_4208_);
v___x_4210_ = ((size_t)1ULL);
v___x_4211_ = lean_usize_add(v_i_4179_, v___x_4210_);
v_i_4179_ = v___x_4211_;
v_b_4180_ = v___x_4203_;
v___y_4182_ = v_snd_4209_;
goto _start;
}
else
{
return v___x_4207_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(lean_object* v_as_x27_4215_, lean_object* v_b_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_){
_start:
{
if (lean_obj_tag(v_as_x27_4215_) == 0)
{
lean_object* v___x_4220_; lean_object* v___x_4221_; 
v___x_4220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4220_, 0, v_b_4216_);
lean_ctor_set(v___x_4220_, 1, v___y_4218_);
v___x_4221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4221_, 0, v___x_4220_);
return v___x_4221_;
}
else
{
lean_object* v_head_4222_; lean_object* v_tail_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; 
v_head_4222_ = lean_ctor_get(v_as_x27_4215_, 0);
v_tail_4223_ = lean_ctor_get(v_as_x27_4215_, 1);
v___x_4224_ = lean_box(0);
lean_inc(v_head_4222_);
v___x_4225_ = l_LeanExport_dumpConstant(v_head_4222_, v___y_4217_, v___y_4218_);
if (lean_obj_tag(v___x_4225_) == 0)
{
lean_object* v_a_4226_; lean_object* v_snd_4227_; 
v_a_4226_ = lean_ctor_get(v___x_4225_, 0);
lean_inc(v_a_4226_);
lean_dec_ref_known(v___x_4225_, 1);
v_snd_4227_ = lean_ctor_get(v_a_4226_, 1);
lean_inc(v_snd_4227_);
lean_dec(v_a_4226_);
v_as_x27_4215_ = v_tail_4223_;
v_b_4216_ = v___x_4224_;
v___y_4218_ = v_snd_4227_;
goto _start;
}
else
{
return v___x_4225_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant(lean_object* v_c_4229_, lean_object* v_a_4230_, lean_object* v_a_4231_){
_start:
{
lean_object* v___y_4238_; lean_object* v___y_4239_; lean_object* v___y_4240_; lean_object* v_fst_4241_; lean_object* v_snd_4242_; lean_object* v_env_4293_; uint8_t v___x_4294_; lean_object* v___x_4295_; 
v_env_4293_ = lean_ctor_get(v_a_4230_, 0);
v___x_4294_ = 0;
lean_inc(v_c_4229_);
lean_inc_ref(v_env_4293_);
v___x_4295_ = l_Lean_Environment_find_x3f(v_env_4293_, v_c_4229_, v___x_4294_);
if (lean_obj_tag(v___x_4295_) == 1)
{
lean_object* v_val_4296_; uint8_t v___x_4621_; 
v_val_4296_ = lean_ctor_get(v___x_4295_, 0);
lean_inc(v_val_4296_);
lean_dec_ref_known(v___x_4295_, 1);
v___x_4621_ = l_Lean_ConstantInfo_isUnsafe(v_val_4296_);
if (v___x_4621_ == 0)
{
uint8_t v___x_4622_; 
v___x_4622_ = l_Lean_ConstantInfo_isPartial(v_val_4296_);
if (v___x_4622_ == 0)
{
goto v___jp_4297_;
}
else
{
goto v___jp_4619_;
}
}
else
{
goto v___jp_4619_;
}
v___jp_4297_:
{
lean_object* v_visitedNames_4298_; lean_object* v_visitedLevels_4299_; lean_object* v_visitedExprs_4300_; lean_object* v_visitedConstants_4301_; lean_object* v_noMDataExprs_4302_; uint8_t v_exportMData_4303_; uint8_t v_exportUnsafe_4304_; uint8_t v_ignoreMissing_4305_; lean_object* v_recursorMap_4306_; uint8_t v___x_4307_; 
v_visitedNames_4298_ = lean_ctor_get(v_a_4231_, 0);
v_visitedLevels_4299_ = lean_ctor_get(v_a_4231_, 1);
v_visitedExprs_4300_ = lean_ctor_get(v_a_4231_, 2);
v_visitedConstants_4301_ = lean_ctor_get(v_a_4231_, 3);
v_noMDataExprs_4302_ = lean_ctor_get(v_a_4231_, 4);
v_exportMData_4303_ = lean_ctor_get_uint8(v_a_4231_, sizeof(void*)*6);
v_exportUnsafe_4304_ = lean_ctor_get_uint8(v_a_4231_, sizeof(void*)*6 + 1);
v_ignoreMissing_4305_ = lean_ctor_get_uint8(v_a_4231_, sizeof(void*)*6 + 2);
v_recursorMap_4306_ = lean_ctor_get(v_a_4231_, 5);
v___x_4307_ = l_Lean_NameHashSet_contains(v_visitedConstants_4301_, v_c_4229_);
if (v___x_4307_ == 0)
{
lean_object* v___x_4309_; uint8_t v_isShared_4310_; uint8_t v_isSharedCheck_4612_; 
lean_inc(v_recursorMap_4306_);
lean_inc_ref(v_noMDataExprs_4302_);
lean_inc_ref(v_visitedConstants_4301_);
lean_inc_ref(v_visitedExprs_4300_);
lean_inc_ref(v_visitedLevels_4299_);
lean_inc_ref(v_visitedNames_4298_);
v_isSharedCheck_4612_ = !lean_is_exclusive(v_a_4231_);
if (v_isSharedCheck_4612_ == 0)
{
lean_object* v_unused_4613_; lean_object* v_unused_4614_; lean_object* v_unused_4615_; lean_object* v_unused_4616_; lean_object* v_unused_4617_; lean_object* v_unused_4618_; 
v_unused_4613_ = lean_ctor_get(v_a_4231_, 5);
lean_dec(v_unused_4613_);
v_unused_4614_ = lean_ctor_get(v_a_4231_, 4);
lean_dec(v_unused_4614_);
v_unused_4615_ = lean_ctor_get(v_a_4231_, 3);
lean_dec(v_unused_4615_);
v_unused_4616_ = lean_ctor_get(v_a_4231_, 2);
lean_dec(v_unused_4616_);
v_unused_4617_ = lean_ctor_get(v_a_4231_, 1);
lean_dec(v_unused_4617_);
v_unused_4618_ = lean_ctor_get(v_a_4231_, 0);
lean_dec(v_unused_4618_);
v___x_4309_ = v_a_4231_;
v_isShared_4310_ = v_isSharedCheck_4612_;
goto v_resetjp_4308_;
}
else
{
lean_dec(v_a_4231_);
v___x_4309_ = lean_box(0);
v_isShared_4310_ = v_isSharedCheck_4612_;
goto v_resetjp_4308_;
}
v_resetjp_4308_:
{
lean_object* v___x_4311_; lean_object* v___x_4313_; 
v___x_4311_ = l_Lean_NameHashSet_insert(v_visitedConstants_4301_, v_c_4229_);
if (v_isShared_4310_ == 0)
{
lean_ctor_set(v___x_4309_, 3, v___x_4311_);
v___x_4313_ = v___x_4309_;
goto v_reusejp_4312_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v_visitedNames_4298_);
lean_ctor_set(v_reuseFailAlloc_4611_, 1, v_visitedLevels_4299_);
lean_ctor_set(v_reuseFailAlloc_4611_, 2, v_visitedExprs_4300_);
lean_ctor_set(v_reuseFailAlloc_4611_, 3, v___x_4311_);
lean_ctor_set(v_reuseFailAlloc_4611_, 4, v_noMDataExprs_4302_);
lean_ctor_set(v_reuseFailAlloc_4611_, 5, v_recursorMap_4306_);
lean_ctor_set_uint8(v_reuseFailAlloc_4611_, sizeof(void*)*6, v_exportMData_4303_);
lean_ctor_set_uint8(v_reuseFailAlloc_4611_, sizeof(void*)*6 + 1, v_exportUnsafe_4304_);
lean_ctor_set_uint8(v_reuseFailAlloc_4611_, sizeof(void*)*6 + 2, v_ignoreMissing_4305_);
v___x_4313_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4312_;
}
v_reusejp_4312_:
{
switch(lean_obj_tag(v_val_4296_))
{
case 0:
{
lean_object* v_val_4314_; lean_object* v_toConstantVal_4315_; uint8_t v_isUnsafe_4316_; lean_object* v___x_4318_; uint8_t v_isShared_4319_; uint8_t v_isSharedCheck_4340_; 
v_val_4314_ = lean_ctor_get(v_val_4296_, 0);
lean_inc_ref(v_val_4314_);
lean_dec_ref_known(v_val_4296_, 1);
v_toConstantVal_4315_ = lean_ctor_get(v_val_4314_, 0);
v_isUnsafe_4316_ = lean_ctor_get_uint8(v_val_4314_, sizeof(void*)*1);
v_isSharedCheck_4340_ = !lean_is_exclusive(v_val_4314_);
if (v_isSharedCheck_4340_ == 0)
{
v___x_4318_ = v_val_4314_;
v_isShared_4319_ = v_isSharedCheck_4340_;
goto v_resetjp_4317_;
}
else
{
lean_inc(v_toConstantVal_4315_);
lean_dec(v_val_4314_);
v___x_4318_ = lean_box(0);
v_isShared_4319_ = v_isSharedCheck_4340_;
goto v_resetjp_4317_;
}
v_resetjp_4317_:
{
lean_object* v_type_4320_; lean_object* v___x_4321_; 
v_type_4320_ = lean_ctor_get(v_toConstantVal_4315_, 2);
lean_inc_ref(v_type_4320_);
v___x_4321_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4320_, v_a_4230_, v___x_4313_);
if (lean_obj_tag(v___x_4321_) == 0)
{
lean_object* v_a_4322_; lean_object* v_snd_4323_; lean_object* v___x_4324_; 
v_a_4322_ = lean_ctor_get(v___x_4321_, 0);
lean_inc(v_a_4322_);
lean_dec_ref_known(v___x_4321_, 1);
v_snd_4323_ = lean_ctor_get(v_a_4322_, 1);
lean_inc(v_snd_4323_);
lean_dec(v_a_4322_);
v___x_4324_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4315_, v_a_4230_, v_snd_4323_);
if (lean_obj_tag(v___x_4324_) == 0)
{
lean_object* v_a_4325_; lean_object* v_fst_4326_; lean_object* v_snd_4327_; lean_object* v___x_4329_; 
v_a_4325_ = lean_ctor_get(v___x_4324_, 0);
lean_inc(v_a_4325_);
lean_dec_ref_known(v___x_4324_, 1);
v_fst_4326_ = lean_ctor_get(v_a_4325_, 0);
lean_inc(v_fst_4326_);
v_snd_4327_ = lean_ctor_get(v_a_4325_, 1);
lean_inc(v_snd_4327_);
lean_dec(v_a_4325_);
if (v_isShared_4319_ == 0)
{
lean_ctor_set(v___x_4318_, 0, v_fst_4326_);
v___x_4329_ = v___x_4318_;
goto v_reusejp_4328_;
}
else
{
lean_object* v_reuseFailAlloc_4331_; 
v_reuseFailAlloc_4331_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4331_, 0, v_fst_4326_);
lean_ctor_set_uint8(v_reuseFailAlloc_4331_, sizeof(void*)*1, v_isUnsafe_4316_);
v___x_4329_ = v_reuseFailAlloc_4331_;
goto v_reusejp_4328_;
}
v_reusejp_4328_:
{
lean_object* v___x_4330_; 
v___x_4330_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4329_, v_a_4230_, v_snd_4327_);
return v___x_4330_;
}
}
else
{
lean_object* v_a_4332_; lean_object* v___x_4334_; uint8_t v_isShared_4335_; uint8_t v_isSharedCheck_4339_; 
lean_del_object(v___x_4318_);
v_a_4332_ = lean_ctor_get(v___x_4324_, 0);
v_isSharedCheck_4339_ = !lean_is_exclusive(v___x_4324_);
if (v_isSharedCheck_4339_ == 0)
{
v___x_4334_ = v___x_4324_;
v_isShared_4335_ = v_isSharedCheck_4339_;
goto v_resetjp_4333_;
}
else
{
lean_inc(v_a_4332_);
lean_dec(v___x_4324_);
v___x_4334_ = lean_box(0);
v_isShared_4335_ = v_isSharedCheck_4339_;
goto v_resetjp_4333_;
}
v_resetjp_4333_:
{
lean_object* v___x_4337_; 
if (v_isShared_4335_ == 0)
{
v___x_4337_ = v___x_4334_;
goto v_reusejp_4336_;
}
else
{
lean_object* v_reuseFailAlloc_4338_; 
v_reuseFailAlloc_4338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4338_, 0, v_a_4332_);
v___x_4337_ = v_reuseFailAlloc_4338_;
goto v_reusejp_4336_;
}
v_reusejp_4336_:
{
return v___x_4337_;
}
}
}
}
else
{
lean_del_object(v___x_4318_);
lean_dec_ref(v_toConstantVal_4315_);
return v___x_4321_;
}
}
}
case 1:
{
lean_object* v_val_4341_; lean_object* v_toConstantVal_4342_; lean_object* v_value_4343_; lean_object* v_hints_4344_; uint8_t v_safety_4345_; lean_object* v_all_4346_; lean_object* v_type_4347_; lean_object* v___x_4348_; 
v_val_4341_ = lean_ctor_get(v_val_4296_, 0);
lean_inc_ref(v_val_4341_);
lean_dec_ref_known(v_val_4296_, 1);
v_toConstantVal_4342_ = lean_ctor_get(v_val_4341_, 0);
lean_inc_ref(v_toConstantVal_4342_);
v_value_4343_ = lean_ctor_get(v_val_4341_, 1);
lean_inc_ref(v_value_4343_);
v_hints_4344_ = lean_ctor_get(v_val_4341_, 2);
lean_inc(v_hints_4344_);
v_safety_4345_ = lean_ctor_get_uint8(v_val_4341_, sizeof(void*)*4);
v_all_4346_ = lean_ctor_get(v_val_4341_, 3);
lean_inc(v_all_4346_);
lean_dec_ref(v_val_4341_);
v_type_4347_ = lean_ctor_get(v_toConstantVal_4342_, 2);
lean_inc_ref(v_type_4347_);
v___x_4348_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4347_, v_a_4230_, v___x_4313_);
if (lean_obj_tag(v___x_4348_) == 0)
{
lean_object* v_a_4349_; lean_object* v_snd_4350_; lean_object* v___x_4351_; 
v_a_4349_ = lean_ctor_get(v___x_4348_, 0);
lean_inc(v_a_4349_);
lean_dec_ref_known(v___x_4348_, 1);
v_snd_4350_ = lean_ctor_get(v_a_4349_, 1);
lean_inc(v_snd_4350_);
lean_dec(v_a_4349_);
lean_inc_ref(v_value_4343_);
v___x_4351_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4343_, v_a_4230_, v_snd_4350_);
if (lean_obj_tag(v___x_4351_) == 0)
{
lean_object* v_a_4352_; lean_object* v_snd_4353_; lean_object* v___x_4354_; 
v_a_4352_ = lean_ctor_get(v___x_4351_, 0);
lean_inc(v_a_4352_);
lean_dec_ref_known(v___x_4351_, 1);
v_snd_4353_ = lean_ctor_get(v_a_4352_, 1);
lean_inc(v_snd_4353_);
lean_dec(v_a_4352_);
v___x_4354_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4342_, v_a_4230_, v_snd_4353_);
if (lean_obj_tag(v___x_4354_) == 0)
{
lean_object* v_a_4355_; lean_object* v_fst_4356_; lean_object* v_snd_4357_; lean_object* v___x_4358_; 
v_a_4355_ = lean_ctor_get(v___x_4354_, 0);
lean_inc(v_a_4355_);
lean_dec_ref_known(v___x_4354_, 1);
v_fst_4356_ = lean_ctor_get(v_a_4355_, 0);
lean_inc(v_fst_4356_);
v_snd_4357_ = lean_ctor_get(v_a_4355_, 1);
lean_inc(v_snd_4357_);
lean_dec(v_a_4355_);
v___x_4358_ = l_LeanExport_dumpExpr(v_value_4343_, v_a_4230_, v_snd_4357_);
if (lean_obj_tag(v___x_4358_) == 0)
{
lean_object* v_a_4359_; lean_object* v_fst_4360_; lean_object* v_snd_4361_; lean_object* v___x_4362_; 
v_a_4359_ = lean_ctor_get(v___x_4358_, 0);
lean_inc(v_a_4359_);
lean_dec_ref_known(v___x_4358_, 1);
v_fst_4360_ = lean_ctor_get(v_a_4359_, 0);
lean_inc(v_fst_4360_);
v_snd_4361_ = lean_ctor_get(v_a_4359_, 1);
lean_inc(v_snd_4361_);
lean_dec(v_a_4359_);
v___x_4362_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4346_, v_a_4230_, v_snd_4361_);
if (lean_obj_tag(v___x_4362_) == 0)
{
lean_object* v_a_4363_; lean_object* v_fst_4364_; lean_object* v_snd_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4369_; 
v_a_4363_ = lean_ctor_get(v___x_4362_, 0);
lean_inc(v_a_4363_);
lean_dec_ref_known(v___x_4362_, 1);
v_fst_4364_ = lean_ctor_get(v_a_4363_, 0);
lean_inc(v_fst_4364_);
v_snd_4365_ = lean_ctor_get(v_a_4363_, 1);
lean_inc(v_snd_4365_);
lean_dec(v_a_4363_);
v___x_4366_ = l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec(v_hints_4344_);
lean_dec(v_hints_4344_);
v___x_4367_ = l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling(v_safety_4345_);
v___x_4368_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_4368_, 0, v_fst_4356_);
lean_ctor_set(v___x_4368_, 1, v_fst_4360_);
lean_ctor_set(v___x_4368_, 2, v___x_4366_);
lean_ctor_set(v___x_4368_, 3, v___x_4367_);
lean_ctor_set(v___x_4368_, 4, v_fst_4364_);
v___x_4369_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4368_, v_a_4230_, v_snd_4365_);
return v___x_4369_;
}
else
{
lean_object* v_a_4370_; lean_object* v___x_4372_; uint8_t v_isShared_4373_; uint8_t v_isSharedCheck_4377_; 
lean_dec(v_fst_4360_);
lean_dec(v_fst_4356_);
lean_dec(v_hints_4344_);
v_a_4370_ = lean_ctor_get(v___x_4362_, 0);
v_isSharedCheck_4377_ = !lean_is_exclusive(v___x_4362_);
if (v_isSharedCheck_4377_ == 0)
{
v___x_4372_ = v___x_4362_;
v_isShared_4373_ = v_isSharedCheck_4377_;
goto v_resetjp_4371_;
}
else
{
lean_inc(v_a_4370_);
lean_dec(v___x_4362_);
v___x_4372_ = lean_box(0);
v_isShared_4373_ = v_isSharedCheck_4377_;
goto v_resetjp_4371_;
}
v_resetjp_4371_:
{
lean_object* v___x_4375_; 
if (v_isShared_4373_ == 0)
{
v___x_4375_ = v___x_4372_;
goto v_reusejp_4374_;
}
else
{
lean_object* v_reuseFailAlloc_4376_; 
v_reuseFailAlloc_4376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4376_, 0, v_a_4370_);
v___x_4375_ = v_reuseFailAlloc_4376_;
goto v_reusejp_4374_;
}
v_reusejp_4374_:
{
return v___x_4375_;
}
}
}
}
else
{
lean_object* v_a_4378_; lean_object* v___x_4380_; uint8_t v_isShared_4381_; uint8_t v_isSharedCheck_4385_; 
lean_dec(v_fst_4356_);
lean_dec(v_all_4346_);
lean_dec(v_hints_4344_);
v_a_4378_ = lean_ctor_get(v___x_4358_, 0);
v_isSharedCheck_4385_ = !lean_is_exclusive(v___x_4358_);
if (v_isSharedCheck_4385_ == 0)
{
v___x_4380_ = v___x_4358_;
v_isShared_4381_ = v_isSharedCheck_4385_;
goto v_resetjp_4379_;
}
else
{
lean_inc(v_a_4378_);
lean_dec(v___x_4358_);
v___x_4380_ = lean_box(0);
v_isShared_4381_ = v_isSharedCheck_4385_;
goto v_resetjp_4379_;
}
v_resetjp_4379_:
{
lean_object* v___x_4383_; 
if (v_isShared_4381_ == 0)
{
v___x_4383_ = v___x_4380_;
goto v_reusejp_4382_;
}
else
{
lean_object* v_reuseFailAlloc_4384_; 
v_reuseFailAlloc_4384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4384_, 0, v_a_4378_);
v___x_4383_ = v_reuseFailAlloc_4384_;
goto v_reusejp_4382_;
}
v_reusejp_4382_:
{
return v___x_4383_;
}
}
}
}
else
{
lean_object* v_a_4386_; lean_object* v___x_4388_; uint8_t v_isShared_4389_; uint8_t v_isSharedCheck_4393_; 
lean_dec(v_all_4346_);
lean_dec(v_hints_4344_);
lean_dec_ref(v_value_4343_);
v_a_4386_ = lean_ctor_get(v___x_4354_, 0);
v_isSharedCheck_4393_ = !lean_is_exclusive(v___x_4354_);
if (v_isSharedCheck_4393_ == 0)
{
v___x_4388_ = v___x_4354_;
v_isShared_4389_ = v_isSharedCheck_4393_;
goto v_resetjp_4387_;
}
else
{
lean_inc(v_a_4386_);
lean_dec(v___x_4354_);
v___x_4388_ = lean_box(0);
v_isShared_4389_ = v_isSharedCheck_4393_;
goto v_resetjp_4387_;
}
v_resetjp_4387_:
{
lean_object* v___x_4391_; 
if (v_isShared_4389_ == 0)
{
v___x_4391_ = v___x_4388_;
goto v_reusejp_4390_;
}
else
{
lean_object* v_reuseFailAlloc_4392_; 
v_reuseFailAlloc_4392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4392_, 0, v_a_4386_);
v___x_4391_ = v_reuseFailAlloc_4392_;
goto v_reusejp_4390_;
}
v_reusejp_4390_:
{
return v___x_4391_;
}
}
}
}
else
{
lean_dec(v_all_4346_);
lean_dec(v_hints_4344_);
lean_dec_ref(v_value_4343_);
lean_dec_ref(v_toConstantVal_4342_);
return v___x_4351_;
}
}
else
{
lean_dec(v_all_4346_);
lean_dec(v_hints_4344_);
lean_dec_ref(v_value_4343_);
lean_dec_ref(v_toConstantVal_4342_);
return v___x_4348_;
}
}
case 2:
{
lean_object* v_val_4394_; lean_object* v_toConstantVal_4395_; lean_object* v_value_4396_; lean_object* v_all_4397_; lean_object* v___x_4399_; uint8_t v_isShared_4400_; uint8_t v_isSharedCheck_4448_; 
v_val_4394_ = lean_ctor_get(v_val_4296_, 0);
lean_inc_ref(v_val_4394_);
lean_dec_ref_known(v_val_4296_, 1);
v_toConstantVal_4395_ = lean_ctor_get(v_val_4394_, 0);
v_value_4396_ = lean_ctor_get(v_val_4394_, 1);
v_all_4397_ = lean_ctor_get(v_val_4394_, 2);
v_isSharedCheck_4448_ = !lean_is_exclusive(v_val_4394_);
if (v_isSharedCheck_4448_ == 0)
{
v___x_4399_ = v_val_4394_;
v_isShared_4400_ = v_isSharedCheck_4448_;
goto v_resetjp_4398_;
}
else
{
lean_inc(v_all_4397_);
lean_inc(v_value_4396_);
lean_inc(v_toConstantVal_4395_);
lean_dec(v_val_4394_);
v___x_4399_ = lean_box(0);
v_isShared_4400_ = v_isSharedCheck_4448_;
goto v_resetjp_4398_;
}
v_resetjp_4398_:
{
lean_object* v_type_4401_; lean_object* v___x_4402_; 
v_type_4401_ = lean_ctor_get(v_toConstantVal_4395_, 2);
lean_inc_ref(v_type_4401_);
v___x_4402_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4401_, v_a_4230_, v___x_4313_);
if (lean_obj_tag(v___x_4402_) == 0)
{
lean_object* v_a_4403_; lean_object* v_snd_4404_; lean_object* v___x_4405_; 
v_a_4403_ = lean_ctor_get(v___x_4402_, 0);
lean_inc(v_a_4403_);
lean_dec_ref_known(v___x_4402_, 1);
v_snd_4404_ = lean_ctor_get(v_a_4403_, 1);
lean_inc(v_snd_4404_);
lean_dec(v_a_4403_);
lean_inc_ref(v_value_4396_);
v___x_4405_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4396_, v_a_4230_, v_snd_4404_);
if (lean_obj_tag(v___x_4405_) == 0)
{
lean_object* v_a_4406_; lean_object* v_snd_4407_; lean_object* v___x_4408_; 
v_a_4406_ = lean_ctor_get(v___x_4405_, 0);
lean_inc(v_a_4406_);
lean_dec_ref_known(v___x_4405_, 1);
v_snd_4407_ = lean_ctor_get(v_a_4406_, 1);
lean_inc(v_snd_4407_);
lean_dec(v_a_4406_);
v___x_4408_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4395_, v_a_4230_, v_snd_4407_);
if (lean_obj_tag(v___x_4408_) == 0)
{
lean_object* v_a_4409_; lean_object* v_fst_4410_; lean_object* v_snd_4411_; lean_object* v___x_4412_; 
v_a_4409_ = lean_ctor_get(v___x_4408_, 0);
lean_inc(v_a_4409_);
lean_dec_ref_known(v___x_4408_, 1);
v_fst_4410_ = lean_ctor_get(v_a_4409_, 0);
lean_inc(v_fst_4410_);
v_snd_4411_ = lean_ctor_get(v_a_4409_, 1);
lean_inc(v_snd_4411_);
lean_dec(v_a_4409_);
v___x_4412_ = l_LeanExport_dumpExpr(v_value_4396_, v_a_4230_, v_snd_4411_);
if (lean_obj_tag(v___x_4412_) == 0)
{
lean_object* v_a_4413_; lean_object* v_fst_4414_; lean_object* v_snd_4415_; lean_object* v___x_4416_; 
v_a_4413_ = lean_ctor_get(v___x_4412_, 0);
lean_inc(v_a_4413_);
lean_dec_ref_known(v___x_4412_, 1);
v_fst_4414_ = lean_ctor_get(v_a_4413_, 0);
lean_inc(v_fst_4414_);
v_snd_4415_ = lean_ctor_get(v_a_4413_, 1);
lean_inc(v_snd_4415_);
lean_dec(v_a_4413_);
v___x_4416_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4397_, v_a_4230_, v_snd_4415_);
if (lean_obj_tag(v___x_4416_) == 0)
{
lean_object* v_a_4417_; lean_object* v_fst_4418_; lean_object* v_snd_4419_; lean_object* v___x_4421_; 
v_a_4417_ = lean_ctor_get(v___x_4416_, 0);
lean_inc(v_a_4417_);
lean_dec_ref_known(v___x_4416_, 1);
v_fst_4418_ = lean_ctor_get(v_a_4417_, 0);
lean_inc(v_fst_4418_);
v_snd_4419_ = lean_ctor_get(v_a_4417_, 1);
lean_inc(v_snd_4419_);
lean_dec(v_a_4417_);
if (v_isShared_4400_ == 0)
{
lean_ctor_set_tag(v___x_4399_, 2);
lean_ctor_set(v___x_4399_, 2, v_fst_4418_);
lean_ctor_set(v___x_4399_, 1, v_fst_4414_);
lean_ctor_set(v___x_4399_, 0, v_fst_4410_);
v___x_4421_ = v___x_4399_;
goto v_reusejp_4420_;
}
else
{
lean_object* v_reuseFailAlloc_4423_; 
v_reuseFailAlloc_4423_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4423_, 0, v_fst_4410_);
lean_ctor_set(v_reuseFailAlloc_4423_, 1, v_fst_4414_);
lean_ctor_set(v_reuseFailAlloc_4423_, 2, v_fst_4418_);
v___x_4421_ = v_reuseFailAlloc_4423_;
goto v_reusejp_4420_;
}
v_reusejp_4420_:
{
lean_object* v___x_4422_; 
v___x_4422_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4421_, v_a_4230_, v_snd_4419_);
return v___x_4422_;
}
}
else
{
lean_object* v_a_4424_; lean_object* v___x_4426_; uint8_t v_isShared_4427_; uint8_t v_isSharedCheck_4431_; 
lean_dec(v_fst_4414_);
lean_dec(v_fst_4410_);
lean_del_object(v___x_4399_);
v_a_4424_ = lean_ctor_get(v___x_4416_, 0);
v_isSharedCheck_4431_ = !lean_is_exclusive(v___x_4416_);
if (v_isSharedCheck_4431_ == 0)
{
v___x_4426_ = v___x_4416_;
v_isShared_4427_ = v_isSharedCheck_4431_;
goto v_resetjp_4425_;
}
else
{
lean_inc(v_a_4424_);
lean_dec(v___x_4416_);
v___x_4426_ = lean_box(0);
v_isShared_4427_ = v_isSharedCheck_4431_;
goto v_resetjp_4425_;
}
v_resetjp_4425_:
{
lean_object* v___x_4429_; 
if (v_isShared_4427_ == 0)
{
v___x_4429_ = v___x_4426_;
goto v_reusejp_4428_;
}
else
{
lean_object* v_reuseFailAlloc_4430_; 
v_reuseFailAlloc_4430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4430_, 0, v_a_4424_);
v___x_4429_ = v_reuseFailAlloc_4430_;
goto v_reusejp_4428_;
}
v_reusejp_4428_:
{
return v___x_4429_;
}
}
}
}
else
{
lean_object* v_a_4432_; lean_object* v___x_4434_; uint8_t v_isShared_4435_; uint8_t v_isSharedCheck_4439_; 
lean_dec(v_fst_4410_);
lean_del_object(v___x_4399_);
lean_dec(v_all_4397_);
v_a_4432_ = lean_ctor_get(v___x_4412_, 0);
v_isSharedCheck_4439_ = !lean_is_exclusive(v___x_4412_);
if (v_isSharedCheck_4439_ == 0)
{
v___x_4434_ = v___x_4412_;
v_isShared_4435_ = v_isSharedCheck_4439_;
goto v_resetjp_4433_;
}
else
{
lean_inc(v_a_4432_);
lean_dec(v___x_4412_);
v___x_4434_ = lean_box(0);
v_isShared_4435_ = v_isSharedCheck_4439_;
goto v_resetjp_4433_;
}
v_resetjp_4433_:
{
lean_object* v___x_4437_; 
if (v_isShared_4435_ == 0)
{
v___x_4437_ = v___x_4434_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v_a_4432_);
v___x_4437_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
return v___x_4437_;
}
}
}
}
else
{
lean_object* v_a_4440_; lean_object* v___x_4442_; uint8_t v_isShared_4443_; uint8_t v_isSharedCheck_4447_; 
lean_del_object(v___x_4399_);
lean_dec(v_all_4397_);
lean_dec_ref(v_value_4396_);
v_a_4440_ = lean_ctor_get(v___x_4408_, 0);
v_isSharedCheck_4447_ = !lean_is_exclusive(v___x_4408_);
if (v_isSharedCheck_4447_ == 0)
{
v___x_4442_ = v___x_4408_;
v_isShared_4443_ = v_isSharedCheck_4447_;
goto v_resetjp_4441_;
}
else
{
lean_inc(v_a_4440_);
lean_dec(v___x_4408_);
v___x_4442_ = lean_box(0);
v_isShared_4443_ = v_isSharedCheck_4447_;
goto v_resetjp_4441_;
}
v_resetjp_4441_:
{
lean_object* v___x_4445_; 
if (v_isShared_4443_ == 0)
{
v___x_4445_ = v___x_4442_;
goto v_reusejp_4444_;
}
else
{
lean_object* v_reuseFailAlloc_4446_; 
v_reuseFailAlloc_4446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4446_, 0, v_a_4440_);
v___x_4445_ = v_reuseFailAlloc_4446_;
goto v_reusejp_4444_;
}
v_reusejp_4444_:
{
return v___x_4445_;
}
}
}
}
else
{
lean_del_object(v___x_4399_);
lean_dec(v_all_4397_);
lean_dec_ref(v_value_4396_);
lean_dec_ref(v_toConstantVal_4395_);
return v___x_4405_;
}
}
else
{
lean_del_object(v___x_4399_);
lean_dec(v_all_4397_);
lean_dec_ref(v_value_4396_);
lean_dec_ref(v_toConstantVal_4395_);
return v___x_4402_;
}
}
}
case 3:
{
lean_object* v_val_4449_; lean_object* v_toConstantVal_4450_; lean_object* v_value_4451_; uint8_t v_isUnsafe_4452_; lean_object* v_all_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4504_; 
v_val_4449_ = lean_ctor_get(v_val_4296_, 0);
lean_inc_ref(v_val_4449_);
lean_dec_ref_known(v_val_4296_, 1);
v_toConstantVal_4450_ = lean_ctor_get(v_val_4449_, 0);
v_value_4451_ = lean_ctor_get(v_val_4449_, 1);
v_isUnsafe_4452_ = lean_ctor_get_uint8(v_val_4449_, sizeof(void*)*3);
v_all_4453_ = lean_ctor_get(v_val_4449_, 2);
v_isSharedCheck_4504_ = !lean_is_exclusive(v_val_4449_);
if (v_isSharedCheck_4504_ == 0)
{
v___x_4455_ = v_val_4449_;
v_isShared_4456_ = v_isSharedCheck_4504_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_all_4453_);
lean_inc(v_value_4451_);
lean_inc(v_toConstantVal_4450_);
lean_dec(v_val_4449_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4504_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
lean_object* v_type_4457_; lean_object* v___x_4458_; 
v_type_4457_ = lean_ctor_get(v_toConstantVal_4450_, 2);
lean_inc_ref(v_type_4457_);
v___x_4458_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4457_, v_a_4230_, v___x_4313_);
if (lean_obj_tag(v___x_4458_) == 0)
{
lean_object* v_a_4459_; lean_object* v_snd_4460_; lean_object* v___x_4461_; 
v_a_4459_ = lean_ctor_get(v___x_4458_, 0);
lean_inc(v_a_4459_);
lean_dec_ref_known(v___x_4458_, 1);
v_snd_4460_ = lean_ctor_get(v_a_4459_, 1);
lean_inc(v_snd_4460_);
lean_dec(v_a_4459_);
lean_inc_ref(v_value_4451_);
v___x_4461_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4451_, v_a_4230_, v_snd_4460_);
if (lean_obj_tag(v___x_4461_) == 0)
{
lean_object* v_a_4462_; lean_object* v_snd_4463_; lean_object* v___x_4464_; 
v_a_4462_ = lean_ctor_get(v___x_4461_, 0);
lean_inc(v_a_4462_);
lean_dec_ref_known(v___x_4461_, 1);
v_snd_4463_ = lean_ctor_get(v_a_4462_, 1);
lean_inc(v_snd_4463_);
lean_dec(v_a_4462_);
v___x_4464_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4450_, v_a_4230_, v_snd_4463_);
if (lean_obj_tag(v___x_4464_) == 0)
{
lean_object* v_a_4465_; lean_object* v_fst_4466_; lean_object* v_snd_4467_; lean_object* v___x_4468_; 
v_a_4465_ = lean_ctor_get(v___x_4464_, 0);
lean_inc(v_a_4465_);
lean_dec_ref_known(v___x_4464_, 1);
v_fst_4466_ = lean_ctor_get(v_a_4465_, 0);
lean_inc(v_fst_4466_);
v_snd_4467_ = lean_ctor_get(v_a_4465_, 1);
lean_inc(v_snd_4467_);
lean_dec(v_a_4465_);
v___x_4468_ = l_LeanExport_dumpExpr(v_value_4451_, v_a_4230_, v_snd_4467_);
if (lean_obj_tag(v___x_4468_) == 0)
{
lean_object* v_a_4469_; lean_object* v_fst_4470_; lean_object* v_snd_4471_; lean_object* v___x_4472_; 
v_a_4469_ = lean_ctor_get(v___x_4468_, 0);
lean_inc(v_a_4469_);
lean_dec_ref_known(v___x_4468_, 1);
v_fst_4470_ = lean_ctor_get(v_a_4469_, 0);
lean_inc(v_fst_4470_);
v_snd_4471_ = lean_ctor_get(v_a_4469_, 1);
lean_inc(v_snd_4471_);
lean_dec(v_a_4469_);
v___x_4472_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4453_, v_a_4230_, v_snd_4471_);
if (lean_obj_tag(v___x_4472_) == 0)
{
lean_object* v_a_4473_; lean_object* v_fst_4474_; lean_object* v_snd_4475_; lean_object* v___x_4477_; 
v_a_4473_ = lean_ctor_get(v___x_4472_, 0);
lean_inc(v_a_4473_);
lean_dec_ref_known(v___x_4472_, 1);
v_fst_4474_ = lean_ctor_get(v_a_4473_, 0);
lean_inc(v_fst_4474_);
v_snd_4475_ = lean_ctor_get(v_a_4473_, 1);
lean_inc(v_snd_4475_);
lean_dec(v_a_4473_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set_tag(v___x_4455_, 3);
lean_ctor_set(v___x_4455_, 2, v_fst_4474_);
lean_ctor_set(v___x_4455_, 1, v_fst_4470_);
lean_ctor_set(v___x_4455_, 0, v_fst_4466_);
v___x_4477_ = v___x_4455_;
goto v_reusejp_4476_;
}
else
{
lean_object* v_reuseFailAlloc_4479_; 
v_reuseFailAlloc_4479_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4479_, 0, v_fst_4466_);
lean_ctor_set(v_reuseFailAlloc_4479_, 1, v_fst_4470_);
lean_ctor_set(v_reuseFailAlloc_4479_, 2, v_fst_4474_);
lean_ctor_set_uint8(v_reuseFailAlloc_4479_, sizeof(void*)*3, v_isUnsafe_4452_);
v___x_4477_ = v_reuseFailAlloc_4479_;
goto v_reusejp_4476_;
}
v_reusejp_4476_:
{
lean_object* v___x_4478_; 
v___x_4478_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4477_, v_a_4230_, v_snd_4475_);
return v___x_4478_;
}
}
else
{
lean_object* v_a_4480_; lean_object* v___x_4482_; uint8_t v_isShared_4483_; uint8_t v_isSharedCheck_4487_; 
lean_dec(v_fst_4470_);
lean_dec(v_fst_4466_);
lean_del_object(v___x_4455_);
v_a_4480_ = lean_ctor_get(v___x_4472_, 0);
v_isSharedCheck_4487_ = !lean_is_exclusive(v___x_4472_);
if (v_isSharedCheck_4487_ == 0)
{
v___x_4482_ = v___x_4472_;
v_isShared_4483_ = v_isSharedCheck_4487_;
goto v_resetjp_4481_;
}
else
{
lean_inc(v_a_4480_);
lean_dec(v___x_4472_);
v___x_4482_ = lean_box(0);
v_isShared_4483_ = v_isSharedCheck_4487_;
goto v_resetjp_4481_;
}
v_resetjp_4481_:
{
lean_object* v___x_4485_; 
if (v_isShared_4483_ == 0)
{
v___x_4485_ = v___x_4482_;
goto v_reusejp_4484_;
}
else
{
lean_object* v_reuseFailAlloc_4486_; 
v_reuseFailAlloc_4486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4486_, 0, v_a_4480_);
v___x_4485_ = v_reuseFailAlloc_4486_;
goto v_reusejp_4484_;
}
v_reusejp_4484_:
{
return v___x_4485_;
}
}
}
}
else
{
lean_object* v_a_4488_; lean_object* v___x_4490_; uint8_t v_isShared_4491_; uint8_t v_isSharedCheck_4495_; 
lean_dec(v_fst_4466_);
lean_del_object(v___x_4455_);
lean_dec(v_all_4453_);
v_a_4488_ = lean_ctor_get(v___x_4468_, 0);
v_isSharedCheck_4495_ = !lean_is_exclusive(v___x_4468_);
if (v_isSharedCheck_4495_ == 0)
{
v___x_4490_ = v___x_4468_;
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
else
{
lean_inc(v_a_4488_);
lean_dec(v___x_4468_);
v___x_4490_ = lean_box(0);
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
v_resetjp_4489_:
{
lean_object* v___x_4493_; 
if (v_isShared_4491_ == 0)
{
v___x_4493_ = v___x_4490_;
goto v_reusejp_4492_;
}
else
{
lean_object* v_reuseFailAlloc_4494_; 
v_reuseFailAlloc_4494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4494_, 0, v_a_4488_);
v___x_4493_ = v_reuseFailAlloc_4494_;
goto v_reusejp_4492_;
}
v_reusejp_4492_:
{
return v___x_4493_;
}
}
}
}
else
{
lean_object* v_a_4496_; lean_object* v___x_4498_; uint8_t v_isShared_4499_; uint8_t v_isSharedCheck_4503_; 
lean_del_object(v___x_4455_);
lean_dec(v_all_4453_);
lean_dec_ref(v_value_4451_);
v_a_4496_ = lean_ctor_get(v___x_4464_, 0);
v_isSharedCheck_4503_ = !lean_is_exclusive(v___x_4464_);
if (v_isSharedCheck_4503_ == 0)
{
v___x_4498_ = v___x_4464_;
v_isShared_4499_ = v_isSharedCheck_4503_;
goto v_resetjp_4497_;
}
else
{
lean_inc(v_a_4496_);
lean_dec(v___x_4464_);
v___x_4498_ = lean_box(0);
v_isShared_4499_ = v_isSharedCheck_4503_;
goto v_resetjp_4497_;
}
v_resetjp_4497_:
{
lean_object* v___x_4501_; 
if (v_isShared_4499_ == 0)
{
v___x_4501_ = v___x_4498_;
goto v_reusejp_4500_;
}
else
{
lean_object* v_reuseFailAlloc_4502_; 
v_reuseFailAlloc_4502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4502_, 0, v_a_4496_);
v___x_4501_ = v_reuseFailAlloc_4502_;
goto v_reusejp_4500_;
}
v_reusejp_4500_:
{
return v___x_4501_;
}
}
}
}
else
{
lean_del_object(v___x_4455_);
lean_dec(v_all_4453_);
lean_dec_ref(v_value_4451_);
lean_dec_ref(v_toConstantVal_4450_);
return v___x_4461_;
}
}
else
{
lean_del_object(v___x_4455_);
lean_dec(v_all_4453_);
lean_dec_ref(v_value_4451_);
lean_dec_ref(v_toConstantVal_4450_);
return v___x_4458_;
}
}
}
case 4:
{
lean_object* v___x_4505_; lean_object* v___x_4506_; 
lean_dec_ref_known(v_val_4296_, 1);
v___x_4505_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__1));
v___x_4506_ = l_LeanExport_dumpConstant(v___x_4505_, v_a_4230_, v___x_4313_);
if (lean_obj_tag(v___x_4506_) == 0)
{
lean_object* v_a_4507_; lean_object* v_snd_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; 
v_a_4507_ = lean_ctor_get(v___x_4506_, 0);
lean_inc(v_a_4507_);
lean_dec_ref_known(v___x_4506_, 1);
v_snd_4508_ = lean_ctor_get(v_a_4507_, 1);
lean_inc(v_snd_4508_);
lean_dec(v_a_4507_);
v___x_4509_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__11));
v___x_4510_ = lean_box(0);
v___x_4511_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
v___x_4512_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_4307_, v___x_4509_, v___x_4511_, v_a_4230_, v_snd_4508_);
if (lean_obj_tag(v___x_4512_) == 0)
{
lean_object* v_a_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4539_; 
v_a_4513_ = lean_ctor_get(v___x_4512_, 0);
v_isSharedCheck_4539_ = !lean_is_exclusive(v___x_4512_);
if (v_isSharedCheck_4539_ == 0)
{
v___x_4515_ = v___x_4512_;
v_isShared_4516_ = v_isSharedCheck_4539_;
goto v_resetjp_4514_;
}
else
{
lean_inc(v_a_4513_);
lean_dec(v___x_4512_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4539_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
lean_object* v_fst_4517_; lean_object* v_fst_4518_; lean_object* v___x_4520_; uint8_t v_isShared_4521_; uint8_t v_isSharedCheck_4537_; 
v_fst_4517_ = lean_ctor_get(v_a_4513_, 0);
lean_inc(v_fst_4517_);
v_fst_4518_ = lean_ctor_get(v_fst_4517_, 0);
v_isSharedCheck_4537_ = !lean_is_exclusive(v_fst_4517_);
if (v_isSharedCheck_4537_ == 0)
{
lean_object* v_unused_4538_; 
v_unused_4538_ = lean_ctor_get(v_fst_4517_, 1);
lean_dec(v_unused_4538_);
v___x_4520_ = v_fst_4517_;
v_isShared_4521_ = v_isSharedCheck_4537_;
goto v_resetjp_4519_;
}
else
{
lean_inc(v_fst_4518_);
lean_dec(v_fst_4517_);
v___x_4520_ = lean_box(0);
v_isShared_4521_ = v_isSharedCheck_4537_;
goto v_resetjp_4519_;
}
v_resetjp_4519_:
{
if (lean_obj_tag(v_fst_4518_) == 0)
{
lean_object* v_snd_4522_; lean_object* v___x_4524_; 
v_snd_4522_ = lean_ctor_get(v_a_4513_, 1);
lean_inc(v_snd_4522_);
lean_dec(v_a_4513_);
if (v_isShared_4521_ == 0)
{
lean_ctor_set(v___x_4520_, 1, v_snd_4522_);
lean_ctor_set(v___x_4520_, 0, v___x_4510_);
v___x_4524_ = v___x_4520_;
goto v_reusejp_4523_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v___x_4510_);
lean_ctor_set(v_reuseFailAlloc_4528_, 1, v_snd_4522_);
v___x_4524_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4523_;
}
v_reusejp_4523_:
{
lean_object* v___x_4526_; 
if (v_isShared_4516_ == 0)
{
lean_ctor_set(v___x_4515_, 0, v___x_4524_);
v___x_4526_ = v___x_4515_;
goto v_reusejp_4525_;
}
else
{
lean_object* v_reuseFailAlloc_4527_; 
v_reuseFailAlloc_4527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4527_, 0, v___x_4524_);
v___x_4526_ = v_reuseFailAlloc_4527_;
goto v_reusejp_4525_;
}
v_reusejp_4525_:
{
return v___x_4526_;
}
}
}
else
{
lean_object* v_snd_4529_; lean_object* v_val_4530_; lean_object* v___x_4532_; 
v_snd_4529_ = lean_ctor_get(v_a_4513_, 1);
lean_inc(v_snd_4529_);
lean_dec(v_a_4513_);
v_val_4530_ = lean_ctor_get(v_fst_4518_, 0);
lean_inc(v_val_4530_);
lean_dec_ref_known(v_fst_4518_, 1);
if (v_isShared_4521_ == 0)
{
lean_ctor_set(v___x_4520_, 1, v_snd_4529_);
lean_ctor_set(v___x_4520_, 0, v_val_4530_);
v___x_4532_ = v___x_4520_;
goto v_reusejp_4531_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v_val_4530_);
lean_ctor_set(v_reuseFailAlloc_4536_, 1, v_snd_4529_);
v___x_4532_ = v_reuseFailAlloc_4536_;
goto v_reusejp_4531_;
}
v_reusejp_4531_:
{
lean_object* v___x_4534_; 
if (v_isShared_4516_ == 0)
{
lean_ctor_set(v___x_4515_, 0, v___x_4532_);
v___x_4534_ = v___x_4515_;
goto v_reusejp_4533_;
}
else
{
lean_object* v_reuseFailAlloc_4535_; 
v_reuseFailAlloc_4535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4535_, 0, v___x_4532_);
v___x_4534_ = v_reuseFailAlloc_4535_;
goto v_reusejp_4533_;
}
v_reusejp_4533_:
{
return v___x_4534_;
}
}
}
}
}
}
else
{
lean_object* v_a_4540_; lean_object* v___x_4542_; uint8_t v_isShared_4543_; uint8_t v_isSharedCheck_4547_; 
v_a_4540_ = lean_ctor_get(v___x_4512_, 0);
v_isSharedCheck_4547_ = !lean_is_exclusive(v___x_4512_);
if (v_isSharedCheck_4547_ == 0)
{
v___x_4542_ = v___x_4512_;
v_isShared_4543_ = v_isSharedCheck_4547_;
goto v_resetjp_4541_;
}
else
{
lean_inc(v_a_4540_);
lean_dec(v___x_4512_);
v___x_4542_ = lean_box(0);
v_isShared_4543_ = v_isSharedCheck_4547_;
goto v_resetjp_4541_;
}
v_resetjp_4541_:
{
lean_object* v___x_4545_; 
if (v_isShared_4543_ == 0)
{
v___x_4545_ = v___x_4542_;
goto v_reusejp_4544_;
}
else
{
lean_object* v_reuseFailAlloc_4546_; 
v_reuseFailAlloc_4546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4546_, 0, v_a_4540_);
v___x_4545_ = v_reuseFailAlloc_4546_;
goto v_reusejp_4544_;
}
v_reusejp_4544_:
{
return v___x_4545_;
}
}
}
}
else
{
return v___x_4506_;
}
}
case 5:
{
lean_object* v_val_4548_; lean_object* v_all_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; 
v_val_4548_ = lean_ctor_get(v_val_4296_, 0);
lean_inc_ref(v_val_4548_);
lean_dec_ref_known(v_val_4296_, 1);
v_all_4549_ = lean_ctor_get(v_val_4548_, 3);
lean_inc(v_all_4549_);
v___x_4550_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4551_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__14, &l_LeanExport_dumpConstant___closed__14_once, _init_l_LeanExport_dumpConstant___closed__14);
v___x_4552_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_4307_, v_val_4548_, v_all_4549_, v___x_4551_, v_a_4230_, v___x_4313_);
lean_dec(v_all_4549_);
lean_dec_ref(v_val_4548_);
if (lean_obj_tag(v___x_4552_) == 0)
{
lean_object* v_a_4553_; lean_object* v_fst_4554_; lean_object* v_snd_4555_; lean_object* v_snd_4556_; lean_object* v_fst_4557_; lean_object* v_fst_4558_; lean_object* v_snd_4559_; lean_object* v___x_4560_; size_t v_sz_4561_; size_t v___x_4562_; lean_object* v___x_4563_; 
v_a_4553_ = lean_ctor_get(v___x_4552_, 0);
lean_inc(v_a_4553_);
lean_dec_ref_known(v___x_4552_, 1);
v_fst_4554_ = lean_ctor_get(v_a_4553_, 0);
lean_inc(v_fst_4554_);
v_snd_4555_ = lean_ctor_get(v_fst_4554_, 1);
lean_inc(v_snd_4555_);
v_snd_4556_ = lean_ctor_get(v_a_4553_, 1);
lean_inc(v_snd_4556_);
lean_dec(v_a_4553_);
v_fst_4557_ = lean_ctor_get(v_fst_4554_, 0);
lean_inc(v_fst_4557_);
lean_dec(v_fst_4554_);
v_fst_4558_ = lean_ctor_get(v_snd_4555_, 0);
lean_inc(v_fst_4558_);
v_snd_4559_ = lean_ctor_get(v_snd_4555_, 1);
lean_inc(v_snd_4559_);
lean_dec(v_snd_4555_);
v___x_4560_ = lean_box(0);
v_sz_4561_ = lean_array_size(v_fst_4558_);
v___x_4562_ = ((size_t)0ULL);
v___x_4563_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_fst_4558_, v_sz_4561_, v___x_4562_, v___x_4560_, v_a_4230_, v_snd_4556_);
if (lean_obj_tag(v___x_4563_) == 0)
{
lean_object* v_a_4564_; lean_object* v_snd_4565_; lean_object* v___x_4566_; 
v_a_4564_ = lean_ctor_get(v___x_4563_, 0);
lean_inc(v_a_4564_);
lean_dec_ref_known(v___x_4563_, 1);
v_snd_4565_ = lean_ctor_get(v_a_4564_, 1);
lean_inc(v_snd_4565_);
lean_dec(v_a_4564_);
v___x_4566_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_4307_, v___x_4550_, v_snd_4559_, v_a_4230_, v_snd_4565_);
if (lean_obj_tag(v___x_4566_) == 0)
{
lean_object* v_a_4567_; lean_object* v_fst_4568_; lean_object* v_snd_4569_; lean_object* v_a_4570_; 
v_a_4567_ = lean_ctor_get(v___x_4566_, 0);
lean_inc(v_a_4567_);
lean_dec_ref_known(v___x_4566_, 1);
v_fst_4568_ = lean_ctor_get(v_a_4567_, 0);
lean_inc(v_fst_4568_);
v_snd_4569_ = lean_ctor_get(v_a_4567_, 1);
lean_inc(v_snd_4569_);
lean_dec(v_a_4567_);
v_a_4570_ = lean_ctor_get(v_fst_4568_, 0);
lean_inc(v_a_4570_);
lean_dec(v_fst_4568_);
v___y_4238_ = v_fst_4558_;
v___y_4239_ = v_fst_4557_;
v___y_4240_ = v___x_4560_;
v_fst_4241_ = v_a_4570_;
v_snd_4242_ = v_snd_4569_;
goto v___jp_4237_;
}
else
{
lean_object* v_a_4571_; lean_object* v___x_4573_; uint8_t v_isShared_4574_; uint8_t v_isSharedCheck_4578_; 
lean_dec(v_fst_4558_);
lean_dec(v_fst_4557_);
v_a_4571_ = lean_ctor_get(v___x_4566_, 0);
v_isSharedCheck_4578_ = !lean_is_exclusive(v___x_4566_);
if (v_isSharedCheck_4578_ == 0)
{
v___x_4573_ = v___x_4566_;
v_isShared_4574_ = v_isSharedCheck_4578_;
goto v_resetjp_4572_;
}
else
{
lean_inc(v_a_4571_);
lean_dec(v___x_4566_);
v___x_4573_ = lean_box(0);
v_isShared_4574_ = v_isSharedCheck_4578_;
goto v_resetjp_4572_;
}
v_resetjp_4572_:
{
lean_object* v___x_4576_; 
if (v_isShared_4574_ == 0)
{
v___x_4576_ = v___x_4573_;
goto v_reusejp_4575_;
}
else
{
lean_object* v_reuseFailAlloc_4577_; 
v_reuseFailAlloc_4577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4577_, 0, v_a_4571_);
v___x_4576_ = v_reuseFailAlloc_4577_;
goto v_reusejp_4575_;
}
v_reusejp_4575_:
{
return v___x_4576_;
}
}
}
}
else
{
lean_dec(v_snd_4559_);
lean_dec(v_fst_4558_);
lean_dec(v_fst_4557_);
return v___x_4563_;
}
}
else
{
lean_object* v_a_4579_; lean_object* v___x_4581_; uint8_t v_isShared_4582_; uint8_t v_isSharedCheck_4586_; 
v_a_4579_ = lean_ctor_get(v___x_4552_, 0);
v_isSharedCheck_4586_ = !lean_is_exclusive(v___x_4552_);
if (v_isSharedCheck_4586_ == 0)
{
v___x_4581_ = v___x_4552_;
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
else
{
lean_inc(v_a_4579_);
lean_dec(v___x_4552_);
v___x_4581_ = lean_box(0);
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
v_resetjp_4580_:
{
lean_object* v___x_4584_; 
if (v_isShared_4582_ == 0)
{
v___x_4584_ = v___x_4581_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v_a_4579_);
v___x_4584_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
return v___x_4584_;
}
}
}
}
case 6:
{
lean_object* v_val_4587_; lean_object* v_induct_4588_; 
v_val_4587_ = lean_ctor_get(v_val_4296_, 0);
lean_inc_ref(v_val_4587_);
lean_dec_ref_known(v_val_4296_, 1);
v_induct_4588_ = lean_ctor_get(v_val_4587_, 1);
lean_inc(v_induct_4588_);
lean_dec_ref(v_val_4587_);
v_c_4229_ = v_induct_4588_;
v_a_4231_ = v___x_4313_;
goto _start;
}
default: 
{
lean_object* v_val_4590_; lean_object* v_all_4591_; lean_object* v___x_4592_; lean_object* v___x_4593_; 
v_val_4590_ = lean_ctor_get(v_val_4296_, 0);
lean_inc_ref(v_val_4590_);
lean_dec_ref_known(v_val_4296_, 1);
v_all_4591_ = lean_ctor_get(v_val_4590_, 1);
lean_inc(v_all_4591_);
lean_dec_ref(v_val_4590_);
v___x_4592_ = lean_box(0);
v___x_4593_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_all_4591_, v___x_4592_, v_a_4230_, v___x_4313_);
lean_dec(v_all_4591_);
if (lean_obj_tag(v___x_4593_) == 0)
{
lean_object* v_a_4594_; lean_object* v___x_4596_; uint8_t v_isShared_4597_; uint8_t v_isSharedCheck_4610_; 
v_a_4594_ = lean_ctor_get(v___x_4593_, 0);
v_isSharedCheck_4610_ = !lean_is_exclusive(v___x_4593_);
if (v_isSharedCheck_4610_ == 0)
{
v___x_4596_ = v___x_4593_;
v_isShared_4597_ = v_isSharedCheck_4610_;
goto v_resetjp_4595_;
}
else
{
lean_inc(v_a_4594_);
lean_dec(v___x_4593_);
v___x_4596_ = lean_box(0);
v_isShared_4597_ = v_isSharedCheck_4610_;
goto v_resetjp_4595_;
}
v_resetjp_4595_:
{
lean_object* v_snd_4598_; lean_object* v___x_4600_; uint8_t v_isShared_4601_; uint8_t v_isSharedCheck_4608_; 
v_snd_4598_ = lean_ctor_get(v_a_4594_, 1);
v_isSharedCheck_4608_ = !lean_is_exclusive(v_a_4594_);
if (v_isSharedCheck_4608_ == 0)
{
lean_object* v_unused_4609_; 
v_unused_4609_ = lean_ctor_get(v_a_4594_, 0);
lean_dec(v_unused_4609_);
v___x_4600_ = v_a_4594_;
v_isShared_4601_ = v_isSharedCheck_4608_;
goto v_resetjp_4599_;
}
else
{
lean_inc(v_snd_4598_);
lean_dec(v_a_4594_);
v___x_4600_ = lean_box(0);
v_isShared_4601_ = v_isSharedCheck_4608_;
goto v_resetjp_4599_;
}
v_resetjp_4599_:
{
lean_object* v___x_4603_; 
if (v_isShared_4601_ == 0)
{
lean_ctor_set(v___x_4600_, 0, v___x_4592_);
v___x_4603_ = v___x_4600_;
goto v_reusejp_4602_;
}
else
{
lean_object* v_reuseFailAlloc_4607_; 
v_reuseFailAlloc_4607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4607_, 0, v___x_4592_);
lean_ctor_set(v_reuseFailAlloc_4607_, 1, v_snd_4598_);
v___x_4603_ = v_reuseFailAlloc_4607_;
goto v_reusejp_4602_;
}
v_reusejp_4602_:
{
lean_object* v___x_4605_; 
if (v_isShared_4597_ == 0)
{
lean_ctor_set(v___x_4596_, 0, v___x_4603_);
v___x_4605_ = v___x_4596_;
goto v_reusejp_4604_;
}
else
{
lean_object* v_reuseFailAlloc_4606_; 
v_reuseFailAlloc_4606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4606_, 0, v___x_4603_);
v___x_4605_ = v_reuseFailAlloc_4606_;
goto v_reusejp_4604_;
}
v_reusejp_4604_:
{
return v___x_4605_;
}
}
}
}
}
else
{
return v___x_4593_;
}
}
}
}
}
}
else
{
lean_dec(v_val_4296_);
lean_dec(v_c_4229_);
goto v___jp_4233_;
}
}
v___jp_4619_:
{
uint8_t v_exportUnsafe_4620_; 
v_exportUnsafe_4620_ = lean_ctor_get_uint8(v_a_4231_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_4620_ == 0)
{
lean_dec(v_val_4296_);
lean_dec(v_c_4229_);
goto v___jp_4233_;
}
else
{
goto v___jp_4297_;
}
}
}
else
{
uint8_t v_ignoreMissing_4623_; 
lean_dec(v___x_4295_);
v_ignoreMissing_4623_ = lean_ctor_get_uint8(v_a_4231_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_4623_ == 0)
{
lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; uint8_t v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; 
v___x_4624_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4625_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4626_ = lean_unsigned_to_nat(264u);
v___x_4627_ = lean_unsigned_to_nat(48u);
v___x_4628_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_4629_ = 1;
v___x_4630_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_4229_, v___x_4629_);
v___x_4631_ = lean_string_append(v___x_4628_, v___x_4630_);
lean_dec_ref(v___x_4630_);
v___x_4632_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2));
v___x_4633_ = lean_string_append(v___x_4631_, v___x_4632_);
v___x_4634_ = l_mkPanicMessageWithDecl(v___x_4624_, v___x_4625_, v___x_4626_, v___x_4627_, v___x_4633_);
lean_dec_ref(v___x_4633_);
v___x_4635_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_4634_, v_a_4230_, v_a_4231_);
return v___x_4635_;
}
else
{
lean_object* v___x_4636_; lean_object* v___x_4637_; lean_object* v___x_4638_; 
lean_dec(v_c_4229_);
v___x_4636_ = lean_box(0);
v___x_4637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4637_, 0, v___x_4636_);
lean_ctor_set(v___x_4637_, 1, v_a_4231_);
v___x_4638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4638_, 0, v___x_4637_);
return v___x_4638_;
}
}
v___jp_4233_:
{
lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; 
v___x_4234_ = lean_box(0);
v___x_4235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4235_, 0, v___x_4234_);
lean_ctor_set(v___x_4235_, 1, v_a_4231_);
v___x_4236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4235_);
return v___x_4236_;
}
v___jp_4237_:
{
size_t v_sz_4243_; size_t v___x_4244_; lean_object* v___x_4245_; 
v_sz_4243_ = lean_array_size(v_fst_4241_);
v___x_4244_ = ((size_t)0ULL);
v___x_4245_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_fst_4241_, v_sz_4243_, v___x_4244_, v___y_4240_, v_a_4230_, v_snd_4242_);
if (lean_obj_tag(v___x_4245_) == 0)
{
lean_object* v_a_4246_; lean_object* v_snd_4247_; lean_object* v___x_4248_; 
v_a_4246_ = lean_ctor_get(v___x_4245_, 0);
lean_inc(v_a_4246_);
lean_dec_ref_known(v___x_4245_, 1);
v_snd_4247_ = lean_ctor_get(v_a_4246_, 1);
lean_inc(v_snd_4247_);
lean_dec(v_a_4246_);
v___x_4248_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_fst_4241_, v_sz_4243_, v___x_4244_, v___y_4240_, v_a_4230_, v_snd_4247_);
if (lean_obj_tag(v___x_4248_) == 0)
{
lean_object* v_a_4249_; lean_object* v_snd_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; 
v_a_4249_ = lean_ctor_get(v___x_4248_, 0);
lean_inc(v_a_4249_);
lean_dec_ref_known(v___x_4248_, 1);
v_snd_4250_ = lean_ctor_get(v_a_4249_, 1);
lean_inc(v_snd_4250_);
lean_dec(v_a_4249_);
v___x_4251_ = lean_array_to_list(v___y_4239_);
v___x_4252_ = lean_box(0);
v___x_4253_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v___x_4251_, v___x_4252_, v_a_4230_, v_snd_4250_);
if (lean_obj_tag(v___x_4253_) == 0)
{
lean_object* v_a_4254_; lean_object* v_fst_4255_; lean_object* v_snd_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; 
v_a_4254_ = lean_ctor_get(v___x_4253_, 0);
lean_inc(v_a_4254_);
lean_dec_ref_known(v___x_4253_, 1);
v_fst_4255_ = lean_ctor_get(v_a_4254_, 0);
lean_inc(v_fst_4255_);
v_snd_4256_ = lean_ctor_get(v_a_4254_, 1);
lean_inc(v_snd_4256_);
lean_dec(v_a_4254_);
v___x_4257_ = lean_array_to_list(v___y_4238_);
v___x_4258_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v___x_4257_, v___x_4252_, v_a_4230_, v_snd_4256_);
if (lean_obj_tag(v___x_4258_) == 0)
{
lean_object* v_a_4259_; lean_object* v_fst_4260_; lean_object* v_snd_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; 
v_a_4259_ = lean_ctor_get(v___x_4258_, 0);
lean_inc(v_a_4259_);
lean_dec_ref_known(v___x_4258_, 1);
v_fst_4260_ = lean_ctor_get(v_a_4259_, 0);
lean_inc(v_fst_4260_);
v_snd_4261_ = lean_ctor_get(v_a_4259_, 1);
lean_inc(v_snd_4261_);
lean_dec(v_a_4259_);
v___x_4262_ = lean_array_to_list(v_fst_4241_);
v___x_4263_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v___x_4262_, v___x_4252_, v_a_4230_, v_snd_4261_);
if (lean_obj_tag(v___x_4263_) == 0)
{
lean_object* v_a_4264_; lean_object* v_fst_4265_; lean_object* v_snd_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; 
v_a_4264_ = lean_ctor_get(v___x_4263_, 0);
lean_inc(v_a_4264_);
lean_dec_ref_known(v___x_4263_, 1);
v_fst_4265_ = lean_ctor_get(v_a_4264_, 0);
lean_inc(v_fst_4265_);
v_snd_4266_ = lean_ctor_get(v_a_4264_, 1);
lean_inc(v_snd_4266_);
lean_dec(v_a_4264_);
v___x_4267_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_4267_, 0, v_fst_4255_);
lean_ctor_set(v___x_4267_, 1, v_fst_4260_);
lean_ctor_set(v___x_4267_, 2, v_fst_4265_);
v___x_4268_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4267_, v_a_4230_, v_snd_4266_);
return v___x_4268_;
}
else
{
lean_object* v_a_4269_; lean_object* v___x_4271_; uint8_t v_isShared_4272_; uint8_t v_isSharedCheck_4276_; 
lean_dec(v_fst_4260_);
lean_dec(v_fst_4255_);
v_a_4269_ = lean_ctor_get(v___x_4263_, 0);
v_isSharedCheck_4276_ = !lean_is_exclusive(v___x_4263_);
if (v_isSharedCheck_4276_ == 0)
{
v___x_4271_ = v___x_4263_;
v_isShared_4272_ = v_isSharedCheck_4276_;
goto v_resetjp_4270_;
}
else
{
lean_inc(v_a_4269_);
lean_dec(v___x_4263_);
v___x_4271_ = lean_box(0);
v_isShared_4272_ = v_isSharedCheck_4276_;
goto v_resetjp_4270_;
}
v_resetjp_4270_:
{
lean_object* v___x_4274_; 
if (v_isShared_4272_ == 0)
{
v___x_4274_ = v___x_4271_;
goto v_reusejp_4273_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v_a_4269_);
v___x_4274_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4273_;
}
v_reusejp_4273_:
{
return v___x_4274_;
}
}
}
}
else
{
lean_object* v_a_4277_; lean_object* v___x_4279_; uint8_t v_isShared_4280_; uint8_t v_isSharedCheck_4284_; 
lean_dec(v_fst_4255_);
lean_dec_ref(v_fst_4241_);
v_a_4277_ = lean_ctor_get(v___x_4258_, 0);
v_isSharedCheck_4284_ = !lean_is_exclusive(v___x_4258_);
if (v_isSharedCheck_4284_ == 0)
{
v___x_4279_ = v___x_4258_;
v_isShared_4280_ = v_isSharedCheck_4284_;
goto v_resetjp_4278_;
}
else
{
lean_inc(v_a_4277_);
lean_dec(v___x_4258_);
v___x_4279_ = lean_box(0);
v_isShared_4280_ = v_isSharedCheck_4284_;
goto v_resetjp_4278_;
}
v_resetjp_4278_:
{
lean_object* v___x_4282_; 
if (v_isShared_4280_ == 0)
{
v___x_4282_ = v___x_4279_;
goto v_reusejp_4281_;
}
else
{
lean_object* v_reuseFailAlloc_4283_; 
v_reuseFailAlloc_4283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4283_, 0, v_a_4277_);
v___x_4282_ = v_reuseFailAlloc_4283_;
goto v_reusejp_4281_;
}
v_reusejp_4281_:
{
return v___x_4282_;
}
}
}
}
else
{
lean_object* v_a_4285_; lean_object* v___x_4287_; uint8_t v_isShared_4288_; uint8_t v_isSharedCheck_4292_; 
lean_dec_ref(v_fst_4241_);
lean_dec(v___y_4238_);
v_a_4285_ = lean_ctor_get(v___x_4253_, 0);
v_isSharedCheck_4292_ = !lean_is_exclusive(v___x_4253_);
if (v_isSharedCheck_4292_ == 0)
{
v___x_4287_ = v___x_4253_;
v_isShared_4288_ = v_isSharedCheck_4292_;
goto v_resetjp_4286_;
}
else
{
lean_inc(v_a_4285_);
lean_dec(v___x_4253_);
v___x_4287_ = lean_box(0);
v_isShared_4288_ = v_isSharedCheck_4292_;
goto v_resetjp_4286_;
}
v_resetjp_4286_:
{
lean_object* v___x_4290_; 
if (v_isShared_4288_ == 0)
{
v___x_4290_ = v___x_4287_;
goto v_reusejp_4289_;
}
else
{
lean_object* v_reuseFailAlloc_4291_; 
v_reuseFailAlloc_4291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4291_, 0, v_a_4285_);
v___x_4290_ = v_reuseFailAlloc_4291_;
goto v_reusejp_4289_;
}
v_reusejp_4289_:
{
return v___x_4290_;
}
}
}
}
else
{
lean_dec_ref(v_fst_4241_);
lean_dec(v___y_4239_);
lean_dec(v___y_4238_);
return v___x_4248_;
}
}
else
{
lean_dec_ref(v_fst_4241_);
lean_dec(v___y_4239_);
lean_dec(v___y_4238_);
return v___x_4245_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(lean_object* v_as_x27_4639_, lean_object* v_b_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_){
_start:
{
if (lean_obj_tag(v_as_x27_4639_) == 0)
{
lean_object* v___x_4644_; lean_object* v___x_4645_; 
v___x_4644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4644_, 0, v_b_4640_);
lean_ctor_set(v___x_4644_, 1, v___y_4642_);
v___x_4645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4645_, 0, v___x_4644_);
return v___x_4645_;
}
else
{
lean_object* v_head_4646_; lean_object* v_tail_4647_; lean_object* v_visitedConstants_4648_; lean_object* v___x_4649_; uint8_t v___x_4650_; 
v_head_4646_ = lean_ctor_get(v_as_x27_4639_, 0);
v_tail_4647_ = lean_ctor_get(v_as_x27_4639_, 1);
v_visitedConstants_4648_ = lean_ctor_get(v___y_4642_, 3);
v___x_4649_ = lean_box(0);
v___x_4650_ = l_Lean_NameHashSet_contains(v_visitedConstants_4648_, v_head_4646_);
if (v___x_4650_ == 0)
{
lean_object* v_env_4651_; lean_object* v___x_4652_; 
v_env_4651_ = lean_ctor_get(v___y_4641_, 0);
lean_inc(v_head_4646_);
lean_inc_ref(v_env_4651_);
v___x_4652_ = l_Lean_Environment_find_x3f(v_env_4651_, v_head_4646_, v___x_4650_);
if (lean_obj_tag(v___x_4652_) == 0)
{
v_as_x27_4639_ = v_tail_4647_;
v_b_4640_ = v___x_4649_;
goto _start;
}
else
{
lean_object* v___x_4654_; 
lean_dec_ref_known(v___x_4652_, 1);
lean_inc(v_head_4646_);
v___x_4654_ = l_LeanExport_dumpConstant(v_head_4646_, v___y_4641_, v___y_4642_);
if (lean_obj_tag(v___x_4654_) == 0)
{
lean_object* v_a_4655_; lean_object* v_snd_4656_; 
v_a_4655_ = lean_ctor_get(v___x_4654_, 0);
lean_inc(v_a_4655_);
lean_dec_ref_known(v___x_4654_, 1);
v_snd_4656_ = lean_ctor_get(v_a_4655_, 1);
lean_inc(v_snd_4656_);
lean_dec(v_a_4655_);
v_as_x27_4639_ = v_tail_4647_;
v_b_4640_ = v___x_4649_;
v___y_4642_ = v_snd_4656_;
goto _start;
}
else
{
return v___x_4654_;
}
}
}
else
{
v_as_x27_4639_ = v_tail_4647_;
v_b_4640_ = v___x_4649_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(lean_object* v_names_4659_, lean_object* v_a_4660_, lean_object* v_a_4661_){
_start:
{
lean_object* v___x_4663_; lean_object* v___x_4664_; 
v___x_4663_ = lean_box(0);
v___x_4664_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_names_4659_, v___x_4663_, v_a_4660_, v_a_4661_);
if (lean_obj_tag(v___x_4664_) == 0)
{
lean_object* v_a_4665_; lean_object* v___x_4667_; uint8_t v_isShared_4668_; uint8_t v_isSharedCheck_4681_; 
v_a_4665_ = lean_ctor_get(v___x_4664_, 0);
v_isSharedCheck_4681_ = !lean_is_exclusive(v___x_4664_);
if (v_isSharedCheck_4681_ == 0)
{
v___x_4667_ = v___x_4664_;
v_isShared_4668_ = v_isSharedCheck_4681_;
goto v_resetjp_4666_;
}
else
{
lean_inc(v_a_4665_);
lean_dec(v___x_4664_);
v___x_4667_ = lean_box(0);
v_isShared_4668_ = v_isSharedCheck_4681_;
goto v_resetjp_4666_;
}
v_resetjp_4666_:
{
lean_object* v_snd_4669_; lean_object* v___x_4671_; uint8_t v_isShared_4672_; uint8_t v_isSharedCheck_4679_; 
v_snd_4669_ = lean_ctor_get(v_a_4665_, 1);
v_isSharedCheck_4679_ = !lean_is_exclusive(v_a_4665_);
if (v_isSharedCheck_4679_ == 0)
{
lean_object* v_unused_4680_; 
v_unused_4680_ = lean_ctor_get(v_a_4665_, 0);
lean_dec(v_unused_4680_);
v___x_4671_ = v_a_4665_;
v_isShared_4672_ = v_isSharedCheck_4679_;
goto v_resetjp_4670_;
}
else
{
lean_inc(v_snd_4669_);
lean_dec(v_a_4665_);
v___x_4671_ = lean_box(0);
v_isShared_4672_ = v_isSharedCheck_4679_;
goto v_resetjp_4670_;
}
v_resetjp_4670_:
{
lean_object* v___x_4674_; 
if (v_isShared_4672_ == 0)
{
lean_ctor_set(v___x_4671_, 0, v___x_4663_);
v___x_4674_ = v___x_4671_;
goto v_reusejp_4673_;
}
else
{
lean_object* v_reuseFailAlloc_4678_; 
v_reuseFailAlloc_4678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4678_, 0, v___x_4663_);
lean_ctor_set(v_reuseFailAlloc_4678_, 1, v_snd_4669_);
v___x_4674_ = v_reuseFailAlloc_4678_;
goto v_reusejp_4673_;
}
v_reusejp_4673_:
{
lean_object* v___x_4676_; 
if (v_isShared_4668_ == 0)
{
lean_ctor_set(v___x_4667_, 0, v___x_4674_);
v___x_4676_ = v___x_4667_;
goto v_reusejp_4675_;
}
else
{
lean_object* v_reuseFailAlloc_4677_; 
v_reuseFailAlloc_4677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4677_, 0, v___x_4674_);
v___x_4676_ = v_reuseFailAlloc_4677_;
goto v_reusejp_4675_;
}
v_reusejp_4675_:
{
return v___x_4676_;
}
}
}
}
}
else
{
return v___x_4664_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(lean_object* v_a_4682_, lean_object* v_a_4683_){
_start:
{
lean_object* v___x_4685_; lean_object* v___x_4686_; 
v___x_4685_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__6));
v___x_4686_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_4685_, v_a_4682_, v_a_4683_);
return v___x_4686_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___boxed(lean_object* v_a_4687_, lean_object* v_a_4688_, lean_object* v_a_4689_){
_start:
{
lean_object* v_res_4690_; 
v_res_4690_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_4687_, v_a_4688_);
lean_dec_ref(v_a_4687_);
return v_res_4690_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps___boxed(lean_object* v_names_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_, lean_object* v_a_4694_){
_start:
{
lean_object* v_res_4695_; 
v_res_4695_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v_names_4691_, v_a_4692_, v_a_4693_);
lean_dec_ref(v_a_4692_);
lean_dec(v_names_4691_);
return v_res_4695_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps___boxed(lean_object* v_e_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_){
_start:
{
lean_object* v_res_4700_; 
v_res_4700_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_e_4696_, v_a_4697_, v_a_4698_);
lean_dec_ref(v_a_4697_);
return v_res_4700_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg___boxed(lean_object* v_as_x27_4701_, lean_object* v_b_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_){
_start:
{
lean_object* v_res_4706_; 
v_res_4706_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4701_, v_b_4702_, v___y_4703_, v___y_4704_);
lean_dec_ref(v___y_4703_);
lean_dec(v_as_x27_4701_);
return v_res_4706_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg___boxed(lean_object* v_as_x27_4707_, lean_object* v_b_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_, lean_object* v___y_4711_){
_start:
{
lean_object* v_res_4712_; 
v_res_4712_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4707_, v_b_4708_, v___y_4709_, v___y_4710_);
lean_dec_ref(v___y_4709_);
lean_dec(v_as_x27_4707_);
return v_res_4712_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2___boxed(lean_object* v_x_4713_, lean_object* v_x_4714_, lean_object* v___y_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_){
_start:
{
lean_object* v_res_4718_; 
v_res_4718_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_x_4713_, v_x_4714_, v___y_4715_, v___y_4716_);
lean_dec_ref(v___y_4715_);
return v_res_4718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0___boxed(lean_object* v_as_4719_, lean_object* v_sz_4720_, lean_object* v_i_4721_, lean_object* v_b_4722_, lean_object* v___y_4723_, lean_object* v___y_4724_, lean_object* v___y_4725_){
_start:
{
size_t v_sz_boxed_4726_; size_t v_i_boxed_4727_; lean_object* v_res_4728_; 
v_sz_boxed_4726_ = lean_unbox_usize(v_sz_4720_);
lean_dec(v_sz_4720_);
v_i_boxed_4727_ = lean_unbox_usize(v_i_4721_);
lean_dec(v_i_4721_);
v_res_4728_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v_as_4719_, v_sz_boxed_4726_, v_i_boxed_4727_, v_b_4722_, v___y_4723_, v___y_4724_);
lean_dec_ref(v___y_4723_);
lean_dec_ref(v_as_4719_);
return v_res_4728_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___boxed(lean_object* v_a_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_){
_start:
{
lean_object* v_res_4732_; 
v_res_4732_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_4729_, v_a_4730_);
lean_dec_ref(v_a_4729_);
return v_res_4732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14___boxed(lean_object* v_as_4733_, lean_object* v_sz_4734_, lean_object* v_i_4735_, lean_object* v_b_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_){
_start:
{
size_t v_sz_boxed_4740_; size_t v_i_boxed_4741_; lean_object* v_res_4742_; 
v_sz_boxed_4740_ = lean_unbox_usize(v_sz_4734_);
lean_dec(v_sz_4734_);
v_i_boxed_4741_ = lean_unbox_usize(v_i_4735_);
lean_dec(v_i_4735_);
v_res_4742_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_as_4733_, v_sz_boxed_4740_, v_i_boxed_4741_, v_b_4736_, v___y_4737_, v___y_4738_);
lean_dec_ref(v___y_4737_);
lean_dec_ref(v_as_4733_);
return v_res_4742_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule___boxed(lean_object* v_rule_4743_, lean_object* v_a_4744_, lean_object* v_a_4745_, lean_object* v_a_4746_){
_start:
{
lean_object* v_res_4747_; 
v_res_4747_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_rule_4743_, v_a_4744_, v_a_4745_);
lean_dec_ref(v_a_4744_);
return v_res_4747_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr___boxed(lean_object* v_e_4748_, lean_object* v_a_4749_, lean_object* v_a_4750_, lean_object* v_a_4751_){
_start:
{
lean_object* v_res_4752_; 
v_res_4752_ = l_LeanExport_dumpExpr(v_e_4748_, v_a_4749_, v_a_4750_);
lean_dec_ref(v_a_4749_);
return v_res_4752_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___boxed(lean_object* v_a_4753_, lean_object* v_a_4754_, lean_object* v_a_4755_){
_start:
{
lean_object* v_res_4756_; 
v_res_4756_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_4753_, v_a_4754_);
lean_dec_ref(v_a_4753_);
return v_res_4756_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16___boxed(lean_object* v_x_4757_, lean_object* v_x_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_){
_start:
{
lean_object* v_res_4762_; 
v_res_4762_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v_x_4757_, v_x_4758_, v___y_4759_, v___y_4760_);
lean_dec_ref(v___y_4759_);
return v_res_4762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13___boxed(lean_object* v_as_4763_, lean_object* v_sz_4764_, lean_object* v_i_4765_, lean_object* v_b_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_){
_start:
{
size_t v_sz_boxed_4770_; size_t v_i_boxed_4771_; lean_object* v_res_4772_; 
v_sz_boxed_4770_ = lean_unbox_usize(v_sz_4764_);
lean_dec(v_sz_4764_);
v_i_boxed_4771_ = lean_unbox_usize(v_i_4765_);
lean_dec(v_i_4765_);
v_res_4772_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_as_4763_, v_sz_boxed_4770_, v_i_boxed_4771_, v_b_4766_, v___y_4767_, v___y_4768_);
lean_dec_ref(v___y_4767_);
lean_dec_ref(v_as_4763_);
return v_res_4772_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18___boxed(lean_object* v_as_4773_, lean_object* v_sz_4774_, lean_object* v_i_4775_, lean_object* v_b_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_){
_start:
{
size_t v_sz_boxed_4780_; size_t v_i_boxed_4781_; lean_object* v_res_4782_; 
v_sz_boxed_4780_ = lean_unbox_usize(v_sz_4774_);
lean_dec(v_sz_4774_);
v_i_boxed_4781_ = lean_unbox_usize(v_i_4775_);
lean_dec(v_i_4775_);
v_res_4782_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_as_4773_, v_sz_boxed_4780_, v_i_boxed_4781_, v_b_4776_, v___y_4777_, v___y_4778_);
lean_dec_ref(v___y_4777_);
lean_dec_ref(v_as_4773_);
return v_res_4782_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV___boxed(lean_object* v_cv_4783_, lean_object* v_a_4784_, lean_object* v_a_4785_, lean_object* v_a_4786_){
_start:
{
lean_object* v_res_4787_; 
v_res_4787_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_cv_4783_, v_a_4784_, v_a_4785_);
lean_dec_ref(v_a_4784_);
return v_res_4787_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg___boxed(lean_object* v_as_x27_4788_, lean_object* v_b_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_){
_start:
{
lean_object* v_res_4793_; 
v_res_4793_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4788_, v_b_4789_, v___y_4790_, v___y_4791_);
lean_dec_ref(v___y_4790_);
lean_dec(v_as_x27_4788_);
return v_res_4793_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15___boxed(lean_object* v_x_4794_, lean_object* v_x_4795_, lean_object* v___y_4796_, lean_object* v___y_4797_, lean_object* v___y_4798_){
_start:
{
lean_object* v_res_4799_; 
v_res_4799_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v_x_4794_, v_x_4795_, v___y_4796_, v___y_4797_);
lean_dec_ref(v___y_4796_);
return v_res_4799_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17___boxed(lean_object* v_x_4800_, lean_object* v_x_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_){
_start:
{
lean_object* v_res_4805_; 
v_res_4805_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v_x_4800_, v_x_4801_, v___y_4802_, v___y_4803_);
lean_dec_ref(v___y_4802_);
return v_res_4805_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___boxed(lean_object* v___x_4806_, lean_object* v_as_x27_4807_, lean_object* v_b_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_){
_start:
{
uint8_t v___x_119540__boxed_4812_; lean_object* v_res_4813_; 
v___x_119540__boxed_4812_ = lean_unbox(v___x_4806_);
v_res_4813_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_119540__boxed_4812_, v_as_x27_4807_, v_b_4808_, v___y_4809_, v___y_4810_);
lean_dec_ref(v___y_4809_);
lean_dec(v_as_x27_4807_);
return v_res_4813_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___boxed(lean_object* v___x_4814_, lean_object* v_val_4815_, lean_object* v_as_x27_4816_, lean_object* v_b_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_){
_start:
{
uint8_t v___x_119608__boxed_4821_; lean_object* v_res_4822_; 
v___x_119608__boxed_4821_ = lean_unbox(v___x_4814_);
v_res_4822_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_119608__boxed_4821_, v_val_4815_, v_as_x27_4816_, v_b_4817_, v___y_4818_, v___y_4819_);
lean_dec_ref(v___y_4818_);
lean_dec(v_as_x27_4816_);
lean_dec_ref(v_val_4815_);
return v_res_4822_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux___boxed(lean_object* v_e_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_){
_start:
{
lean_object* v_res_4827_; 
v_res_4827_ = l_LeanExport_dumpExprAux(v_e_4823_, v_a_4824_, v_a_4825_);
lean_dec_ref(v_a_4824_);
return v_res_4827_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant___boxed(lean_object* v_c_4828_, lean_object* v_a_4829_, lean_object* v_a_4830_, lean_object* v_a_4831_){
_start:
{
lean_object* v_res_4832_; 
v_res_4832_ = l_LeanExport_dumpConstant(v_c_4828_, v_a_4829_, v_a_4830_);
lean_dec_ref(v_a_4829_);
return v_res_4832_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(uint8_t v___x_4833_, lean_object* v_as_4834_, lean_object* v_as_x27_4835_, lean_object* v_b_4836_, lean_object* v_a_4837_, lean_object* v___y_4838_, lean_object* v___y_4839_){
_start:
{
lean_object* v___x_4841_; 
v___x_4841_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_4833_, v_as_x27_4835_, v_b_4836_, v___y_4838_, v___y_4839_);
return v___x_4841_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___boxed(lean_object* v___x_4842_, lean_object* v_as_4843_, lean_object* v_as_x27_4844_, lean_object* v_b_4845_, lean_object* v_a_4846_, lean_object* v___y_4847_, lean_object* v___y_4848_, lean_object* v___y_4849_){
_start:
{
uint8_t v___x_122297__boxed_4850_; lean_object* v_res_4851_; 
v___x_122297__boxed_4850_ = lean_unbox(v___x_4842_);
v_res_4851_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(v___x_122297__boxed_4850_, v_as_4843_, v_as_x27_4844_, v_b_4845_, v_a_4846_, v___y_4847_, v___y_4848_);
lean_dec_ref(v___y_4847_);
lean_dec(v_as_x27_4844_);
lean_dec(v_as_4843_);
return v_res_4851_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(uint8_t v___y_4852_, uint8_t v___x_4853_, lean_object* v_as_4854_, lean_object* v_as_x27_4855_, lean_object* v_b_4856_, lean_object* v_a_4857_, lean_object* v___y_4858_, lean_object* v___y_4859_){
_start:
{
lean_object* v___x_4861_; 
v___x_4861_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_4852_, v___x_4853_, v_as_x27_4855_, v_b_4856_, v___y_4858_, v___y_4859_);
return v___x_4861_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___boxed(lean_object* v___y_4862_, lean_object* v___x_4863_, lean_object* v_as_4864_, lean_object* v_as_x27_4865_, lean_object* v_b_4866_, lean_object* v_a_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_, lean_object* v___y_4870_){
_start:
{
uint8_t v___y_122314__boxed_4871_; uint8_t v___x_122315__boxed_4872_; lean_object* v_res_4873_; 
v___y_122314__boxed_4871_ = lean_unbox(v___y_4862_);
v___x_122315__boxed_4872_ = lean_unbox(v___x_4863_);
v_res_4873_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(v___y_122314__boxed_4871_, v___x_122315__boxed_4872_, v_as_4864_, v_as_x27_4865_, v_b_4866_, v_a_4867_, v___y_4868_, v___y_4869_);
lean_dec_ref(v___y_4868_);
lean_dec(v_as_x27_4865_);
lean_dec(v_as_4864_);
return v_res_4873_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(lean_object* v_00_u03b4_4874_, lean_object* v_t_4875_, lean_object* v_k_4876_){
_start:
{
lean_object* v___x_4877_; 
v___x_4877_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_4875_, v_k_4876_);
return v___x_4877_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___boxed(lean_object* v_00_u03b4_4878_, lean_object* v_t_4879_, lean_object* v_k_4880_){
_start:
{
lean_object* v_res_4881_; 
v_res_4881_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(v_00_u03b4_4878_, v_t_4879_, v_k_4880_);
lean_dec(v_k_4880_);
lean_dec(v_t_4879_);
return v_res_4881_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(uint8_t v___x_4882_, lean_object* v_val_4883_, lean_object* v_as_4884_, lean_object* v_as_x27_4885_, lean_object* v_b_4886_, lean_object* v_a_4887_, lean_object* v___y_4888_, lean_object* v___y_4889_){
_start:
{
lean_object* v___x_4891_; 
v___x_4891_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_4882_, v_val_4883_, v_as_x27_4885_, v_b_4886_, v___y_4888_, v___y_4889_);
return v___x_4891_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___boxed(lean_object* v___x_4892_, lean_object* v_val_4893_, lean_object* v_as_4894_, lean_object* v_as_x27_4895_, lean_object* v_b_4896_, lean_object* v_a_4897_, lean_object* v___y_4898_, lean_object* v___y_4899_, lean_object* v___y_4900_){
_start:
{
uint8_t v___x_122336__boxed_4901_; lean_object* v_res_4902_; 
v___x_122336__boxed_4901_ = lean_unbox(v___x_4892_);
v_res_4902_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(v___x_122336__boxed_4901_, v_val_4893_, v_as_4894_, v_as_x27_4895_, v_b_4896_, v_a_4897_, v___y_4898_, v___y_4899_);
lean_dec_ref(v___y_4898_);
lean_dec(v_as_x27_4895_);
lean_dec(v_as_4894_);
lean_dec_ref(v_val_4893_);
return v_res_4902_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(lean_object* v_as_4903_, lean_object* v_as_x27_4904_, lean_object* v_b_4905_, lean_object* v_a_4906_, lean_object* v___y_4907_, lean_object* v___y_4908_){
_start:
{
lean_object* v___x_4910_; 
v___x_4910_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4904_, v_b_4905_, v___y_4907_, v___y_4908_);
return v___x_4910_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___boxed(lean_object* v_as_4911_, lean_object* v_as_x27_4912_, lean_object* v_b_4913_, lean_object* v_a_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_){
_start:
{
lean_object* v_res_4918_; 
v_res_4918_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(v_as_4911_, v_as_x27_4912_, v_b_4913_, v_a_4914_, v___y_4915_, v___y_4916_);
lean_dec_ref(v___y_4915_);
lean_dec(v_as_x27_4912_);
lean_dec(v_as_4911_);
return v_res_4918_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(lean_object* v_as_4919_, lean_object* v_as_x27_4920_, lean_object* v_b_4921_, lean_object* v_a_4922_, lean_object* v___y_4923_, lean_object* v___y_4924_){
_start:
{
lean_object* v___x_4926_; 
v___x_4926_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4920_, v_b_4921_, v___y_4923_, v___y_4924_);
return v___x_4926_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___boxed(lean_object* v_as_4927_, lean_object* v_as_x27_4928_, lean_object* v_b_4929_, lean_object* v_a_4930_, lean_object* v___y_4931_, lean_object* v___y_4932_, lean_object* v___y_4933_){
_start:
{
lean_object* v_res_4934_; 
v_res_4934_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(v_as_4927_, v_as_x27_4928_, v_b_4929_, v_a_4930_, v___y_4931_, v___y_4932_);
lean_dec_ref(v___y_4931_);
lean_dec(v_as_x27_4928_);
lean_dec(v_as_4927_);
return v_res_4934_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(lean_object* v_as_4935_, lean_object* v_as_x27_4936_, lean_object* v_b_4937_, lean_object* v_a_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_){
_start:
{
lean_object* v___x_4942_; 
v___x_4942_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4936_, v_b_4937_, v___y_4939_, v___y_4940_);
return v___x_4942_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___boxed(lean_object* v_as_4943_, lean_object* v_as_x27_4944_, lean_object* v_b_4945_, lean_object* v_a_4946_, lean_object* v___y_4947_, lean_object* v___y_4948_, lean_object* v___y_4949_){
_start:
{
lean_object* v_res_4950_; 
v_res_4950_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(v_as_4943_, v_as_x27_4944_, v_b_4945_, v_a_4946_, v___y_4947_, v___y_4948_);
lean_dec_ref(v___y_4947_);
lean_dec(v_as_x27_4944_);
lean_dec(v_as_4943_);
return v_res_4950_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1(void){
_start:
{
lean_object* v___x_4952_; lean_object* v___x_4953_; 
v___x_4952_ = l_Lean_versionString;
v___x_4953_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4953_, 0, v___x_4952_);
return v___x_4953_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2(void){
_start:
{
lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; 
v___x_4954_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1);
v___x_4955_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0));
v___x_4956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4956_, 0, v___x_4955_);
lean_ctor_set(v___x_4956_, 1, v___x_4954_);
return v___x_4956_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4(void){
_start:
{
lean_object* v___x_4958_; lean_object* v___x_4959_; 
v___x_4958_ = l_Lean_githash;
v___x_4959_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4959_, 0, v___x_4958_);
return v___x_4959_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5(void){
_start:
{
lean_object* v___x_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; 
v___x_4960_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4);
v___x_4961_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__3));
v___x_4962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4962_, 0, v___x_4961_);
lean_ctor_set(v___x_4962_, 1, v___x_4960_);
return v___x_4962_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6(void){
_start:
{
lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; 
v___x_4963_ = lean_box(0);
v___x_4964_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5);
v___x_4965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4965_, 0, v___x_4964_);
lean_ctor_set(v___x_4965_, 1, v___x_4963_);
return v___x_4965_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7(void){
_start:
{
lean_object* v___x_4966_; lean_object* v___x_4967_; lean_object* v___x_4968_; 
v___x_4966_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6);
v___x_4967_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2);
v___x_4968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4968_, 0, v___x_4967_);
lean_ctor_set(v___x_4968_, 1, v___x_4966_);
return v___x_4968_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8(void){
_start:
{
lean_object* v___x_4969_; lean_object* v_leanMeta_4970_; 
v___x_4969_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7);
v_leanMeta_4970_ = l_Lean_Json_mkObj(v___x_4969_);
return v_leanMeta_4970_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18(void){
_start:
{
lean_object* v___x_4990_; lean_object* v_exporterMeta_4991_; 
v___x_4990_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__17));
v_exporterMeta_4991_ = l_Lean_Json_mkObj(v___x_4990_);
return v_exporterMeta_4991_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19(void){
_start:
{
lean_object* v___x_4992_; lean_object* v_formatMeta_4993_; 
v___x_4992_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16));
v_formatMeta_4993_ = l_Lean_Json_mkObj(v___x_4992_);
return v_formatMeta_4993_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22(void){
_start:
{
lean_object* v_exporterMeta_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; 
v_exporterMeta_4996_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18);
v___x_4997_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__21));
v___x_4998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4998_, 0, v___x_4997_);
lean_ctor_set(v___x_4998_, 1, v_exporterMeta_4996_);
return v___x_4998_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24(void){
_start:
{
lean_object* v_leanMeta_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; 
v_leanMeta_5000_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8);
v___x_5001_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__23));
v___x_5002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5002_, 0, v___x_5001_);
lean_ctor_set(v___x_5002_, 1, v_leanMeta_5000_);
return v___x_5002_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26(void){
_start:
{
lean_object* v_formatMeta_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; 
v_formatMeta_5004_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19);
v___x_5005_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__25));
v___x_5006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5006_, 0, v___x_5005_);
lean_ctor_set(v___x_5006_, 1, v_formatMeta_5004_);
return v___x_5006_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27(void){
_start:
{
lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5007_ = lean_box(0);
v___x_5008_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26);
v___x_5009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5009_, 0, v___x_5008_);
lean_ctor_set(v___x_5009_, 1, v___x_5007_);
return v___x_5009_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28(void){
_start:
{
lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; 
v___x_5010_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27);
v___x_5011_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24);
v___x_5012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5012_, 0, v___x_5011_);
lean_ctor_set(v___x_5012_, 1, v___x_5010_);
return v___x_5012_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29(void){
_start:
{
lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; 
v___x_5013_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28);
v___x_5014_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22);
v___x_5015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5015_, 0, v___x_5014_);
lean_ctor_set(v___x_5015_, 1, v___x_5013_);
return v___x_5015_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30(void){
_start:
{
lean_object* v___x_5016_; lean_object* v___x_5017_; 
v___x_5016_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29);
v___x_5017_ = l_Lean_Json_mkObj(v___x_5016_);
return v___x_5017_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31(void){
_start:
{
lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; 
v___x_5018_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30);
v___x_5019_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_5020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5020_, 0, v___x_5019_);
lean_ctor_set(v___x_5020_, 1, v___x_5018_);
return v___x_5020_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32(void){
_start:
{
lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; 
v___x_5021_ = lean_box(0);
v___x_5022_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31);
v___x_5023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5023_, 0, v___x_5022_);
lean_ctor_set(v___x_5023_, 1, v___x_5021_);
return v___x_5023_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33(void){
_start:
{
lean_object* v___x_5024_; lean_object* v___x_5025_; 
v___x_5024_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32);
v___x_5025_ = l_Lean_Json_mkObj(v___x_5024_);
return v___x_5025_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata(void){
_start:
{
lean_object* v___x_5026_; 
v___x_5026_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33);
return v___x_5026_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__0(void){
_start:
{
lean_object* v___x_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; 
v___x_5027_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_5028_ = l___private_LeanExport_Basic_0__LeanExport_exportMetadata;
v___x_5029_ = l_Lean_Json_getObjVal_x3f(v___x_5028_, v___x_5027_);
return v___x_5029_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__2(void){
_start:
{
lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; lean_object* v___x_5036_; 
v___x_5031_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_5032_ = lean_unsigned_to_nat(63u);
v___x_5033_ = lean_unsigned_to_nat(428u);
v___x_5034_ = ((lean_object*)(l_LeanExport_dumpMetadata___closed__1));
v___x_5035_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_5036_ = l_mkPanicMessageWithDecl(v___x_5035_, v___x_5034_, v___x_5033_, v___x_5032_, v___x_5031_);
return v___x_5036_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata(lean_object* v_a_5037_, lean_object* v_a_5038_){
_start:
{
lean_object* v___x_5040_; 
v___x_5040_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__0, &l_LeanExport_dumpMetadata___closed__0_once, _init_l_LeanExport_dumpMetadata___closed__0);
if (lean_obj_tag(v___x_5040_) == 0)
{
lean_object* v___x_5041_; lean_object* v___x_5042_; 
v___x_5041_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__2, &l_LeanExport_dumpMetadata___closed__2_once, _init_l_LeanExport_dumpMetadata___closed__2);
v___x_5042_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_5041_, v_a_5037_, v_a_5038_);
return v___x_5042_;
}
else
{
lean_object* v_a_5043_; lean_object* v_out_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; uint8_t v___x_5052_; 
v_a_5043_ = lean_ctor_get(v___x_5040_, 0);
v_out_5044_ = lean_ctor_get(v_a_5037_, 1);
lean_inc(v_a_5043_);
v___x_5045_ = l_Lean_Json_compress(v_a_5043_);
v___x_5046_ = lean_st_ref_take(v_out_5044_);
v___x_5047_ = l_LeanExport_Scan_writeHeaderLine(v___x_5045_, v___x_5046_);
lean_dec_ref(v___x_5045_);
v___x_5048_ = lean_st_ref_put(v_out_5044_, v___x_5047_);
v___x_5049_ = lean_st_ref_get(v_out_5044_);
v___x_5050_ = lean_unsigned_to_nat(1048576u);
v___x_5051_ = lean_byte_array_size(v___x_5049_);
lean_dec(v___x_5049_);
v___x_5052_ = lean_nat_dec_le(v___x_5050_, v___x_5051_);
if (v___x_5052_ == 0)
{
lean_object* v___x_5053_; lean_object* v___x_5054_; lean_object* v___x_5055_; 
v___x_5053_ = lean_box(0);
v___x_5054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5054_, 0, v___x_5053_);
lean_ctor_set(v___x_5054_, 1, v_a_5038_);
v___x_5055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5055_, 0, v___x_5054_);
return v___x_5055_;
}
else
{
lean_object* v___x_5056_; 
v___x_5056_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_5044_);
if (lean_obj_tag(v___x_5056_) == 0)
{
lean_object* v_a_5057_; lean_object* v___x_5059_; uint8_t v_isShared_5060_; uint8_t v_isSharedCheck_5065_; 
v_a_5057_ = lean_ctor_get(v___x_5056_, 0);
v_isSharedCheck_5065_ = !lean_is_exclusive(v___x_5056_);
if (v_isSharedCheck_5065_ == 0)
{
v___x_5059_ = v___x_5056_;
v_isShared_5060_ = v_isSharedCheck_5065_;
goto v_resetjp_5058_;
}
else
{
lean_inc(v_a_5057_);
lean_dec(v___x_5056_);
v___x_5059_ = lean_box(0);
v_isShared_5060_ = v_isSharedCheck_5065_;
goto v_resetjp_5058_;
}
v_resetjp_5058_:
{
lean_object* v___x_5061_; lean_object* v___x_5063_; 
v___x_5061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5061_, 0, v_a_5057_);
lean_ctor_set(v___x_5061_, 1, v_a_5038_);
if (v_isShared_5060_ == 0)
{
lean_ctor_set(v___x_5059_, 0, v___x_5061_);
v___x_5063_ = v___x_5059_;
goto v_reusejp_5062_;
}
else
{
lean_object* v_reuseFailAlloc_5064_; 
v_reuseFailAlloc_5064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5064_, 0, v___x_5061_);
v___x_5063_ = v_reuseFailAlloc_5064_;
goto v_reusejp_5062_;
}
v_reusejp_5062_:
{
return v___x_5063_;
}
}
}
else
{
lean_object* v_a_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5073_; 
lean_dec_ref(v_a_5038_);
v_a_5066_ = lean_ctor_get(v___x_5056_, 0);
v_isSharedCheck_5073_ = !lean_is_exclusive(v___x_5056_);
if (v_isSharedCheck_5073_ == 0)
{
v___x_5068_ = v___x_5056_;
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_a_5066_);
lean_dec(v___x_5056_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
lean_object* v___x_5071_; 
if (v_isShared_5069_ == 0)
{
v___x_5071_ = v___x_5068_;
goto v_reusejp_5070_;
}
else
{
lean_object* v_reuseFailAlloc_5072_; 
v_reuseFailAlloc_5072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5072_, 0, v_a_5066_);
v___x_5071_ = v_reuseFailAlloc_5072_;
goto v_reusejp_5070_;
}
v_reusejp_5070_:
{
return v___x_5071_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata___boxed(lean_object* v_a_5074_, lean_object* v_a_5075_, lean_object* v_a_5076_){
_start:
{
lean_object* v_res_5077_; 
v_res_5077_ = l_LeanExport_dumpMetadata(v_a_5074_, v_a_5075_);
lean_dec_ref(v_a_5074_);
return v_res_5077_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(lean_object* v_as_x27_5078_, lean_object* v_b_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_){
_start:
{
if (lean_obj_tag(v_as_x27_5078_) == 0)
{
lean_object* v___x_5083_; lean_object* v___x_5084_; 
v___x_5083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5083_, 0, v_b_5079_);
lean_ctor_set(v___x_5083_, 1, v___y_5081_);
v___x_5084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5084_, 0, v___x_5083_);
return v___x_5084_;
}
else
{
lean_object* v_head_5085_; lean_object* v_tail_5086_; lean_object* v_visitedNames_5087_; lean_object* v_visitedLevels_5088_; lean_object* v_visitedExprs_5089_; lean_object* v_visitedConstants_5090_; uint8_t v_exportMData_5091_; uint8_t v_exportUnsafe_5092_; uint8_t v_ignoreMissing_5093_; lean_object* v_recursorMap_5094_; lean_object* v___x_5096_; uint8_t v_isShared_5097_; uint8_t v_isSharedCheck_5107_; 
v_head_5085_ = lean_ctor_get(v_as_x27_5078_, 0);
v_tail_5086_ = lean_ctor_get(v_as_x27_5078_, 1);
v_visitedNames_5087_ = lean_ctor_get(v___y_5081_, 0);
v_visitedLevels_5088_ = lean_ctor_get(v___y_5081_, 1);
v_visitedExprs_5089_ = lean_ctor_get(v___y_5081_, 2);
v_visitedConstants_5090_ = lean_ctor_get(v___y_5081_, 3);
v_exportMData_5091_ = lean_ctor_get_uint8(v___y_5081_, sizeof(void*)*6);
v_exportUnsafe_5092_ = lean_ctor_get_uint8(v___y_5081_, sizeof(void*)*6 + 1);
v_ignoreMissing_5093_ = lean_ctor_get_uint8(v___y_5081_, sizeof(void*)*6 + 2);
v_recursorMap_5094_ = lean_ctor_get(v___y_5081_, 5);
v_isSharedCheck_5107_ = !lean_is_exclusive(v___y_5081_);
if (v_isSharedCheck_5107_ == 0)
{
lean_object* v_unused_5108_; 
v_unused_5108_ = lean_ctor_get(v___y_5081_, 4);
lean_dec(v_unused_5108_);
v___x_5096_ = v___y_5081_;
v_isShared_5097_ = v_isSharedCheck_5107_;
goto v_resetjp_5095_;
}
else
{
lean_inc(v_recursorMap_5094_);
lean_inc(v_visitedConstants_5090_);
lean_inc(v_visitedExprs_5089_);
lean_inc(v_visitedLevels_5088_);
lean_inc(v_visitedNames_5087_);
lean_dec(v___y_5081_);
v___x_5096_ = lean_box(0);
v_isShared_5097_ = v_isSharedCheck_5107_;
goto v_resetjp_5095_;
}
v_resetjp_5095_:
{
lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5101_; 
v___x_5098_ = lean_box(0);
v___x_5099_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_5097_ == 0)
{
lean_ctor_set(v___x_5096_, 4, v___x_5099_);
v___x_5101_ = v___x_5096_;
goto v_reusejp_5100_;
}
else
{
lean_object* v_reuseFailAlloc_5106_; 
v_reuseFailAlloc_5106_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_5106_, 0, v_visitedNames_5087_);
lean_ctor_set(v_reuseFailAlloc_5106_, 1, v_visitedLevels_5088_);
lean_ctor_set(v_reuseFailAlloc_5106_, 2, v_visitedExprs_5089_);
lean_ctor_set(v_reuseFailAlloc_5106_, 3, v_visitedConstants_5090_);
lean_ctor_set(v_reuseFailAlloc_5106_, 4, v___x_5099_);
lean_ctor_set(v_reuseFailAlloc_5106_, 5, v_recursorMap_5094_);
lean_ctor_set_uint8(v_reuseFailAlloc_5106_, sizeof(void*)*6, v_exportMData_5091_);
lean_ctor_set_uint8(v_reuseFailAlloc_5106_, sizeof(void*)*6 + 1, v_exportUnsafe_5092_);
lean_ctor_set_uint8(v_reuseFailAlloc_5106_, sizeof(void*)*6 + 2, v_ignoreMissing_5093_);
v___x_5101_ = v_reuseFailAlloc_5106_;
goto v_reusejp_5100_;
}
v_reusejp_5100_:
{
lean_object* v___x_5102_; 
lean_inc(v_head_5085_);
v___x_5102_ = l_LeanExport_dumpConstant(v_head_5085_, v___y_5080_, v___x_5101_);
if (lean_obj_tag(v___x_5102_) == 0)
{
lean_object* v_a_5103_; lean_object* v_snd_5104_; 
v_a_5103_ = lean_ctor_get(v___x_5102_, 0);
lean_inc(v_a_5103_);
lean_dec_ref_known(v___x_5102_, 1);
v_snd_5104_ = lean_ctor_get(v_a_5103_, 1);
lean_inc(v_snd_5104_);
lean_dec(v_a_5103_);
v_as_x27_5078_ = v_tail_5086_;
v_b_5079_ = v___x_5098_;
v___y_5081_ = v_snd_5104_;
goto _start;
}
else
{
return v___x_5102_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg___boxed(lean_object* v_as_x27_5109_, lean_object* v_b_5110_, lean_object* v___y_5111_, lean_object* v___y_5112_, lean_object* v___y_5113_){
_start:
{
lean_object* v_res_5114_; 
v_res_5114_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_5109_, v_b_5110_, v___y_5111_, v___y_5112_);
lean_dec_ref(v___y_5111_);
lean_dec(v_as_x27_5109_);
return v_res_5114_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0(lean_object* v_env_5115_, lean_object* v_cliOptions_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_, lean_object* v___y_5119_){
_start:
{
lean_object* v___x_5121_; 
v___x_5121_ = l_LeanExport_initState(v_env_5115_, v_cliOptions_5116_, v___y_5118_, v___y_5119_);
if (lean_obj_tag(v___x_5121_) == 0)
{
lean_object* v_a_5122_; lean_object* v_snd_5123_; lean_object* v___x_5124_; 
v_a_5122_ = lean_ctor_get(v___x_5121_, 0);
lean_inc(v_a_5122_);
lean_dec_ref_known(v___x_5121_, 1);
v_snd_5123_ = lean_ctor_get(v_a_5122_, 1);
lean_inc(v_snd_5123_);
lean_dec(v_a_5122_);
v___x_5124_ = l_LeanExport_dumpMetadata(v___y_5118_, v_snd_5123_);
if (lean_obj_tag(v___x_5124_) == 0)
{
lean_object* v_a_5125_; lean_object* v_snd_5126_; lean_object* v___x_5127_; lean_object* v___x_5128_; 
v_a_5125_ = lean_ctor_get(v___x_5124_, 0);
lean_inc(v_a_5125_);
lean_dec_ref_known(v___x_5124_, 1);
v_snd_5126_ = lean_ctor_get(v_a_5125_, 1);
lean_inc(v_snd_5126_);
lean_dec(v_a_5125_);
v___x_5127_ = lean_box(0);
v___x_5128_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v___y_5117_, v___x_5127_, v___y_5118_, v_snd_5126_);
if (lean_obj_tag(v___x_5128_) == 0)
{
lean_object* v_a_5129_; lean_object* v___x_5131_; uint8_t v_isShared_5132_; uint8_t v_isSharedCheck_5145_; 
v_a_5129_ = lean_ctor_get(v___x_5128_, 0);
v_isSharedCheck_5145_ = !lean_is_exclusive(v___x_5128_);
if (v_isSharedCheck_5145_ == 0)
{
v___x_5131_ = v___x_5128_;
v_isShared_5132_ = v_isSharedCheck_5145_;
goto v_resetjp_5130_;
}
else
{
lean_inc(v_a_5129_);
lean_dec(v___x_5128_);
v___x_5131_ = lean_box(0);
v_isShared_5132_ = v_isSharedCheck_5145_;
goto v_resetjp_5130_;
}
v_resetjp_5130_:
{
lean_object* v_snd_5133_; lean_object* v___x_5135_; uint8_t v_isShared_5136_; uint8_t v_isSharedCheck_5143_; 
v_snd_5133_ = lean_ctor_get(v_a_5129_, 1);
v_isSharedCheck_5143_ = !lean_is_exclusive(v_a_5129_);
if (v_isSharedCheck_5143_ == 0)
{
lean_object* v_unused_5144_; 
v_unused_5144_ = lean_ctor_get(v_a_5129_, 0);
lean_dec(v_unused_5144_);
v___x_5135_ = v_a_5129_;
v_isShared_5136_ = v_isSharedCheck_5143_;
goto v_resetjp_5134_;
}
else
{
lean_inc(v_snd_5133_);
lean_dec(v_a_5129_);
v___x_5135_ = lean_box(0);
v_isShared_5136_ = v_isSharedCheck_5143_;
goto v_resetjp_5134_;
}
v_resetjp_5134_:
{
lean_object* v___x_5138_; 
if (v_isShared_5136_ == 0)
{
lean_ctor_set(v___x_5135_, 0, v___x_5127_);
v___x_5138_ = v___x_5135_;
goto v_reusejp_5137_;
}
else
{
lean_object* v_reuseFailAlloc_5142_; 
v_reuseFailAlloc_5142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5142_, 0, v___x_5127_);
lean_ctor_set(v_reuseFailAlloc_5142_, 1, v_snd_5133_);
v___x_5138_ = v_reuseFailAlloc_5142_;
goto v_reusejp_5137_;
}
v_reusejp_5137_:
{
lean_object* v___x_5140_; 
if (v_isShared_5132_ == 0)
{
lean_ctor_set(v___x_5131_, 0, v___x_5138_);
v___x_5140_ = v___x_5131_;
goto v_reusejp_5139_;
}
else
{
lean_object* v_reuseFailAlloc_5141_; 
v_reuseFailAlloc_5141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5141_, 0, v___x_5138_);
v___x_5140_ = v_reuseFailAlloc_5141_;
goto v_reusejp_5139_;
}
v_reusejp_5139_:
{
return v___x_5140_;
}
}
}
}
}
else
{
return v___x_5128_;
}
}
else
{
return v___x_5124_;
}
}
else
{
return v___x_5121_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0___boxed(lean_object* v_env_5146_, lean_object* v_cliOptions_5147_, lean_object* v___y_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_){
_start:
{
lean_object* v_res_5152_; 
v_res_5152_ = l_LeanExport_dumpEnv___lam__0(v_env_5146_, v_cliOptions_5147_, v___y_5148_, v___y_5149_, v___y_5150_);
lean_dec_ref(v___y_5149_);
lean_dec(v___y_5148_);
lean_dec(v_cliOptions_5147_);
lean_dec_ref(v_env_5146_);
return v_res_5152_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(lean_object* v_a_5153_, lean_object* v_a_5154_){
_start:
{
if (lean_obj_tag(v_a_5153_) == 0)
{
lean_object* v___x_5155_; 
v___x_5155_ = l_List_reverse___redArg(v_a_5154_);
return v___x_5155_;
}
else
{
lean_object* v_head_5156_; lean_object* v_tail_5157_; lean_object* v___x_5159_; uint8_t v_isShared_5160_; uint8_t v_isSharedCheck_5166_; 
v_head_5156_ = lean_ctor_get(v_a_5153_, 0);
v_tail_5157_ = lean_ctor_get(v_a_5153_, 1);
v_isSharedCheck_5166_ = !lean_is_exclusive(v_a_5153_);
if (v_isSharedCheck_5166_ == 0)
{
v___x_5159_ = v_a_5153_;
v_isShared_5160_ = v_isSharedCheck_5166_;
goto v_resetjp_5158_;
}
else
{
lean_inc(v_tail_5157_);
lean_inc(v_head_5156_);
lean_dec(v_a_5153_);
v___x_5159_ = lean_box(0);
v_isShared_5160_ = v_isSharedCheck_5166_;
goto v_resetjp_5158_;
}
v_resetjp_5158_:
{
lean_object* v_fst_5161_; lean_object* v___x_5163_; 
v_fst_5161_ = lean_ctor_get(v_head_5156_, 0);
lean_inc(v_fst_5161_);
lean_dec(v_head_5156_);
if (v_isShared_5160_ == 0)
{
lean_ctor_set(v___x_5159_, 1, v_a_5154_);
lean_ctor_set(v___x_5159_, 0, v_fst_5161_);
v___x_5163_ = v___x_5159_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5165_; 
v_reuseFailAlloc_5165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5165_, 0, v_fst_5161_);
lean_ctor_set(v_reuseFailAlloc_5165_, 1, v_a_5154_);
v___x_5163_ = v_reuseFailAlloc_5165_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
v_a_5153_ = v_tail_5157_;
v_a_5154_ = v___x_5163_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv(lean_object* v_env_5167_, lean_object* v_constants_x3f_5168_, lean_object* v_cliOptions_5169_){
_start:
{
lean_object* v___y_5172_; 
if (lean_obj_tag(v_constants_x3f_5168_) == 0)
{
lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v___x_5178_; 
v___x_5175_ = l_Lean_Environment_constants(v_env_5167_);
v___x_5176_ = l_Lean_ConstMap_toList(v___x_5175_);
v___x_5177_ = lean_box(0);
v___x_5178_ = l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(v___x_5176_, v___x_5177_);
v___y_5172_ = v___x_5178_;
goto v___jp_5171_;
}
else
{
lean_object* v_val_5179_; 
v_val_5179_ = lean_ctor_get(v_constants_x3f_5168_, 0);
lean_inc(v_val_5179_);
lean_dec_ref_known(v_constants_x3f_5168_, 1);
v___y_5172_ = v_val_5179_;
goto v___jp_5171_;
}
v___jp_5171_:
{
lean_object* v___f_5173_; lean_object* v___x_5174_; 
lean_inc_ref(v_env_5167_);
v___f_5173_ = lean_alloc_closure((void*)(l_LeanExport_dumpEnv___lam__0___boxed), 6, 3);
lean_closure_set(v___f_5173_, 0, v_env_5167_);
lean_closure_set(v___f_5173_, 1, v_cliOptions_5169_);
lean_closure_set(v___f_5173_, 2, v___y_5172_);
v___x_5174_ = l_LeanExport_M_run___redArg(v_env_5167_, v___f_5173_);
return v___x_5174_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___boxed(lean_object* v_env_5180_, lean_object* v_constants_x3f_5181_, lean_object* v_cliOptions_5182_, lean_object* v_a_5183_){
_start:
{
lean_object* v_res_5184_; 
v_res_5184_ = l_LeanExport_dumpEnv(v_env_5180_, v_constants_x3f_5181_, v_cliOptions_5182_);
return v_res_5184_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(lean_object* v_as_5185_, lean_object* v_as_x27_5186_, lean_object* v_b_5187_, lean_object* v_a_5188_, lean_object* v___y_5189_, lean_object* v___y_5190_){
_start:
{
lean_object* v___x_5192_; 
v___x_5192_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_5186_, v_b_5187_, v___y_5189_, v___y_5190_);
return v___x_5192_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___boxed(lean_object* v_as_5193_, lean_object* v_as_x27_5194_, lean_object* v_b_5195_, lean_object* v_a_5196_, lean_object* v___y_5197_, lean_object* v___y_5198_, lean_object* v___y_5199_){
_start:
{
lean_object* v_res_5200_; 
v_res_5200_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(v_as_5193_, v_as_x27_5194_, v_b_5195_, v_a_5196_, v___y_5197_, v___y_5198_);
lean_dec_ref(v___y_5197_);
lean_dec(v_as_x27_5194_);
lean_dec(v_as_5193_);
return v_res_5200_;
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
