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
uint8_t lean_expr_eqv(lean_object*, lean_object*);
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
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 132, .m_capacity = 132, .m_length = 131, .m_data = "assertion violation: ((!recVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1742.0 ).exportUnsafe)\n        "};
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
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 135, .m_capacity = 135, .m_length = 134, .m_data = "assertion violation: ((!ctorVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1501.0 ).exportUnsafe)\n          "};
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
static const lean_string_object l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 127, .m_capacity = 127, .m_length = 126, .m_data = "assertion violation: ((!val.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1425.0 ).exportUnsafe)\n      "};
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
lean_object* v___x_82_; 
v___x_82_ = lean_unsigned_to_nat(1048576u);
return v___x_82_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = lean_unsigned_to_nat(1310720u);
v___x_84_ = lean_mk_empty_byte_array(v___x_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut(lean_object* v_out_85_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v_write_91_; lean_object* v___x_92_; 
v___x_87_ = lean_st_ref_take(v_out_85_);
v___x_88_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0, &l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0_once, _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0);
v___x_89_ = lean_st_ref_put(v_out_85_, v___x_88_);
v___x_90_ = lean_get_stdout();
v_write_91_ = lean_ctor_get(v___x_90_, 2);
lean_inc_ref(v_write_91_);
lean_dec_ref(v___x_90_);
v___x_92_ = lean_apply_2(v_write_91_, v___x_87_, lean_box(0));
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_flushOut___boxed(lean_object* v_out_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_93_);
lean_dec(v_out_93_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_emit(lean_object* v_f_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_out_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v_out_100_ = lean_ctor_get(v_a_97_, 1);
v___x_101_ = lean_st_ref_take(v_out_100_);
v___x_102_ = lean_apply_1(v_f_96_, v___x_101_);
v___x_103_ = lean_st_ref_put(v_out_100_, v___x_102_);
v___x_104_ = lean_st_ref_get(v_out_100_);
v___x_105_ = lean_unsigned_to_nat(1048576u);
v___x_106_ = lean_byte_array_size(v___x_104_);
lean_dec(v___x_104_);
v___x_107_ = lean_nat_dec_le(v___x_105_, v___x_106_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_108_ = lean_box(0);
v___x_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
lean_ctor_set(v___x_109_, 1, v_a_98_);
v___x_110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
return v___x_110_;
}
else
{
lean_object* v___x_111_; 
v___x_111_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_100_);
if (lean_obj_tag(v___x_111_) == 0)
{
lean_object* v_a_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_120_; 
v_a_112_ = lean_ctor_get(v___x_111_, 0);
v_isSharedCheck_120_ = !lean_is_exclusive(v___x_111_);
if (v_isSharedCheck_120_ == 0)
{
v___x_114_ = v___x_111_;
v_isShared_115_ = v_isSharedCheck_120_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_a_112_);
lean_dec(v___x_111_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_120_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_116_; lean_object* v___x_118_; 
v___x_116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_116_, 0, v_a_112_);
lean_ctor_set(v___x_116_, 1, v_a_98_);
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 0, v___x_116_);
v___x_118_ = v___x_114_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_116_);
v___x_118_ = v_reuseFailAlloc_119_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
return v___x_118_;
}
}
}
else
{
lean_object* v_a_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_128_; 
lean_dec_ref(v_a_98_);
v_a_121_ = lean_ctor_get(v___x_111_, 0);
v_isSharedCheck_128_ = !lean_is_exclusive(v___x_111_);
if (v_isSharedCheck_128_ == 0)
{
v___x_123_ = v___x_111_;
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_a_121_);
lean_dec(v___x_111_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_126_; 
if (v_isShared_124_ == 0)
{
v___x_126_ = v___x_123_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v_a_121_);
v___x_126_ = v_reuseFailAlloc_127_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
return v___x_126_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_emit___boxed(lean_object* v_f_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l___private_LeanExport_Basic_0__LeanExport_emit(v_f_129_, v_a_130_, v_a_131_);
lean_dec_ref(v_a_130_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(lean_object* v_a_134_, lean_object* v_b_135_, lean_object* v_x_136_){
_start:
{
if (lean_obj_tag(v_x_136_) == 0)
{
lean_dec(v_b_135_);
lean_dec(v_a_134_);
return v_x_136_;
}
else
{
lean_object* v_key_137_; lean_object* v_value_138_; lean_object* v_tail_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_151_; 
v_key_137_ = lean_ctor_get(v_x_136_, 0);
v_value_138_ = lean_ctor_get(v_x_136_, 1);
v_tail_139_ = lean_ctor_get(v_x_136_, 2);
v_isSharedCheck_151_ = !lean_is_exclusive(v_x_136_);
if (v_isSharedCheck_151_ == 0)
{
v___x_141_ = v_x_136_;
v_isShared_142_ = v_isSharedCheck_151_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_tail_139_);
lean_inc(v_value_138_);
lean_inc(v_key_137_);
lean_dec(v_x_136_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_151_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
uint8_t v___x_143_; 
v___x_143_ = lean_name_eq(v_key_137_, v_a_134_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_146_; 
v___x_144_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_134_, v_b_135_, v_tail_139_);
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 2, v___x_144_);
v___x_146_ = v___x_141_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_key_137_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_value_138_);
lean_ctor_set(v_reuseFailAlloc_147_, 2, v___x_144_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
else
{
lean_object* v___x_149_; 
lean_dec(v_value_138_);
lean_dec(v_key_137_);
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 1, v_b_135_);
lean_ctor_set(v___x_141_, 0, v_a_134_);
v___x_149_ = v___x_141_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v_a_134_);
lean_ctor_set(v_reuseFailAlloc_150_, 1, v_b_135_);
lean_ctor_set(v_reuseFailAlloc_150_, 2, v_tail_139_);
v___x_149_ = v_reuseFailAlloc_150_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
return v___x_149_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_152_, lean_object* v_x_153_){
_start:
{
if (lean_obj_tag(v_x_153_) == 0)
{
return v_x_152_;
}
else
{
lean_object* v_key_154_; lean_object* v_value_155_; lean_object* v_tail_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_182_; 
v_key_154_ = lean_ctor_get(v_x_153_, 0);
v_value_155_ = lean_ctor_get(v_x_153_, 1);
v_tail_156_ = lean_ctor_get(v_x_153_, 2);
v_isSharedCheck_182_ = !lean_is_exclusive(v_x_153_);
if (v_isSharedCheck_182_ == 0)
{
v___x_158_ = v_x_153_;
v_isShared_159_ = v_isSharedCheck_182_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_tail_156_);
lean_inc(v_value_155_);
lean_inc(v_key_154_);
lean_dec(v_x_153_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_182_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_160_; uint64_t v___y_162_; 
v___x_160_ = lean_array_get_size(v_x_152_);
if (lean_obj_tag(v_key_154_) == 0)
{
uint64_t v___x_180_; 
v___x_180_ = 1723ULL;
v___y_162_ = v___x_180_;
goto v___jp_161_;
}
else
{
uint64_t v_hash_181_; 
v_hash_181_ = lean_ctor_get_uint64(v_key_154_, sizeof(void*)*2);
v___y_162_ = v_hash_181_;
goto v___jp_161_;
}
v___jp_161_:
{
uint64_t v___x_163_; uint64_t v___x_164_; uint64_t v_fold_165_; uint64_t v___x_166_; uint64_t v___x_167_; uint64_t v___x_168_; size_t v___x_169_; size_t v___x_170_; size_t v___x_171_; size_t v___x_172_; size_t v___x_173_; lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_163_ = 32ULL;
v___x_164_ = lean_uint64_shift_right(v___y_162_, v___x_163_);
v_fold_165_ = lean_uint64_xor(v___y_162_, v___x_164_);
v___x_166_ = 16ULL;
v___x_167_ = lean_uint64_shift_right(v_fold_165_, v___x_166_);
v___x_168_ = lean_uint64_xor(v_fold_165_, v___x_167_);
v___x_169_ = lean_uint64_to_usize(v___x_168_);
v___x_170_ = lean_usize_of_nat(v___x_160_);
v___x_171_ = ((size_t)1ULL);
v___x_172_ = lean_usize_sub(v___x_170_, v___x_171_);
v___x_173_ = lean_usize_land(v___x_169_, v___x_172_);
v___x_174_ = lean_array_uget_borrowed(v_x_152_, v___x_173_);
lean_inc(v___x_174_);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 2, v___x_174_);
v___x_176_ = v___x_158_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_key_154_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_value_155_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v___x_174_);
v___x_176_ = v_reuseFailAlloc_179_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_177_; 
v___x_177_ = lean_array_uset(v_x_152_, v___x_173_, v___x_176_);
v_x_152_ = v___x_177_;
v_x_153_ = v_tail_156_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(lean_object* v_i_183_, lean_object* v_source_184_, lean_object* v_target_185_){
_start:
{
lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_186_ = lean_array_get_size(v_source_184_);
v___x_187_ = lean_nat_dec_lt(v_i_183_, v___x_186_);
if (v___x_187_ == 0)
{
lean_dec_ref(v_source_184_);
lean_dec(v_i_183_);
return v_target_185_;
}
else
{
lean_object* v_es_188_; lean_object* v___x_189_; lean_object* v_source_190_; lean_object* v_target_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v_es_188_ = lean_array_fget(v_source_184_, v_i_183_);
v___x_189_ = lean_box(0);
v_source_190_ = lean_array_fset(v_source_184_, v_i_183_, v___x_189_);
v_target_191_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_target_185_, v_es_188_);
v___x_192_ = lean_unsigned_to_nat(1u);
v___x_193_ = lean_nat_add(v_i_183_, v___x_192_);
lean_dec(v_i_183_);
v_i_183_ = v___x_193_;
v_source_184_ = v_source_190_;
v_target_185_ = v_target_191_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(lean_object* v_data_195_){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v_nbuckets_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_196_ = lean_array_get_size(v_data_195_);
v___x_197_ = lean_unsigned_to_nat(2u);
v_nbuckets_198_ = lean_nat_mul(v___x_196_, v___x_197_);
v___x_199_ = lean_unsigned_to_nat(0u);
v___x_200_ = lean_box(0);
v___x_201_ = lean_mk_array(v_nbuckets_198_, v___x_200_);
v___x_202_ = lean_array_propagate_mark(v_data_195_, v___x_201_);
v___x_203_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v___x_199_, v_data_195_, v___x_202_);
return v___x_203_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(lean_object* v_a_204_, lean_object* v_x_205_){
_start:
{
if (lean_obj_tag(v_x_205_) == 0)
{
uint8_t v___x_206_; 
v___x_206_ = 0;
return v___x_206_;
}
else
{
lean_object* v_key_207_; lean_object* v_tail_208_; uint8_t v___x_209_; 
v_key_207_ = lean_ctor_get(v_x_205_, 0);
v_tail_208_ = lean_ctor_get(v_x_205_, 2);
v___x_209_ = lean_name_eq(v_key_207_, v_a_204_);
if (v___x_209_ == 0)
{
v_x_205_ = v_tail_208_;
goto _start;
}
else
{
return v___x_209_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg___boxed(lean_object* v_a_211_, lean_object* v_x_212_){
_start:
{
uint8_t v_res_213_; lean_object* v_r_214_; 
v_res_213_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_211_, v_x_212_);
lean_dec(v_x_212_);
lean_dec(v_a_211_);
v_r_214_ = lean_box(v_res_213_);
return v_r_214_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(lean_object* v_m_215_, lean_object* v_a_216_, lean_object* v_b_217_){
_start:
{
lean_object* v_size_218_; lean_object* v_buckets_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_265_; 
v_size_218_ = lean_ctor_get(v_m_215_, 0);
v_buckets_219_ = lean_ctor_get(v_m_215_, 1);
v_isSharedCheck_265_ = !lean_is_exclusive(v_m_215_);
if (v_isSharedCheck_265_ == 0)
{
v___x_221_ = v_m_215_;
v_isShared_222_ = v_isSharedCheck_265_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_buckets_219_);
lean_inc(v_size_218_);
lean_dec(v_m_215_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_265_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; uint64_t v___y_225_; 
v___x_223_ = lean_array_get_size(v_buckets_219_);
if (lean_obj_tag(v_a_216_) == 0)
{
uint64_t v___x_263_; 
v___x_263_ = 1723ULL;
v___y_225_ = v___x_263_;
goto v___jp_224_;
}
else
{
uint64_t v_hash_264_; 
v_hash_264_ = lean_ctor_get_uint64(v_a_216_, sizeof(void*)*2);
v___y_225_ = v_hash_264_;
goto v___jp_224_;
}
v___jp_224_:
{
uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v_fold_228_; uint64_t v___x_229_; uint64_t v___x_230_; uint64_t v___x_231_; size_t v___x_232_; size_t v___x_233_; size_t v___x_234_; size_t v___x_235_; size_t v___x_236_; lean_object* v_bkt_237_; uint8_t v___x_238_; 
v___x_226_ = 32ULL;
v___x_227_ = lean_uint64_shift_right(v___y_225_, v___x_226_);
v_fold_228_ = lean_uint64_xor(v___y_225_, v___x_227_);
v___x_229_ = 16ULL;
v___x_230_ = lean_uint64_shift_right(v_fold_228_, v___x_229_);
v___x_231_ = lean_uint64_xor(v_fold_228_, v___x_230_);
v___x_232_ = lean_uint64_to_usize(v___x_231_);
v___x_233_ = lean_usize_of_nat(v___x_223_);
v___x_234_ = ((size_t)1ULL);
v___x_235_ = lean_usize_sub(v___x_233_, v___x_234_);
v___x_236_ = lean_usize_land(v___x_232_, v___x_235_);
v_bkt_237_ = lean_array_uget_borrowed(v_buckets_219_, v___x_236_);
v___x_238_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_216_, v_bkt_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; lean_object* v_size_x27_240_; lean_object* v___x_241_; lean_object* v_buckets_x27_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_239_ = lean_unsigned_to_nat(1u);
v_size_x27_240_ = lean_nat_add(v_size_218_, v___x_239_);
lean_dec(v_size_218_);
lean_inc(v_bkt_237_);
v___x_241_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_241_, 0, v_a_216_);
lean_ctor_set(v___x_241_, 1, v_b_217_);
lean_ctor_set(v___x_241_, 2, v_bkt_237_);
v_buckets_x27_242_ = lean_array_uset(v_buckets_219_, v___x_236_, v___x_241_);
v___x_243_ = lean_unsigned_to_nat(4u);
v___x_244_ = lean_nat_mul(v_size_x27_240_, v___x_243_);
v___x_245_ = lean_unsigned_to_nat(3u);
v___x_246_ = lean_nat_div(v___x_244_, v___x_245_);
lean_dec(v___x_244_);
v___x_247_ = lean_array_get_size(v_buckets_x27_242_);
v___x_248_ = lean_nat_dec_le(v___x_246_, v___x_247_);
lean_dec(v___x_246_);
if (v___x_248_ == 0)
{
lean_object* v_val_249_; lean_object* v___x_251_; 
v_val_249_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_buckets_x27_242_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v_val_249_);
lean_ctor_set(v___x_221_, 0, v_size_x27_240_);
v___x_251_ = v___x_221_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_size_x27_240_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_val_249_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
else
{
lean_object* v___x_254_; 
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v_buckets_x27_242_);
lean_ctor_set(v___x_221_, 0, v_size_x27_240_);
v___x_254_ = v___x_221_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_size_x27_240_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_buckets_x27_242_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
else
{
lean_object* v___x_256_; lean_object* v_buckets_x27_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
lean_inc(v_bkt_237_);
v___x_256_ = lean_box(0);
v_buckets_x27_257_ = lean_array_uset(v_buckets_219_, v___x_236_, v___x_256_);
v___x_258_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_216_, v_b_217_, v_bkt_237_);
v___x_259_ = lean_array_uset(v_buckets_x27_257_, v___x_236_, v___x_258_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v___x_259_);
v___x_261_ = v___x_221_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v_size_218_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v___x_259_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(lean_object* v_a_266_, lean_object* v_b_267_, lean_object* v_x_268_){
_start:
{
if (lean_obj_tag(v_x_268_) == 0)
{
lean_dec(v_b_267_);
lean_dec(v_a_266_);
return v_x_268_;
}
else
{
lean_object* v_key_269_; lean_object* v_value_270_; lean_object* v_tail_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_283_; 
v_key_269_ = lean_ctor_get(v_x_268_, 0);
v_value_270_ = lean_ctor_get(v_x_268_, 1);
v_tail_271_ = lean_ctor_get(v_x_268_, 2);
v_isSharedCheck_283_ = !lean_is_exclusive(v_x_268_);
if (v_isSharedCheck_283_ == 0)
{
v___x_273_ = v_x_268_;
v_isShared_274_ = v_isSharedCheck_283_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_tail_271_);
lean_inc(v_value_270_);
lean_inc(v_key_269_);
lean_dec(v_x_268_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_283_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
uint8_t v___x_275_; 
v___x_275_ = lean_level_eq(v_key_269_, v_a_266_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_278_; 
v___x_276_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_266_, v_b_267_, v_tail_271_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 2, v___x_276_);
v___x_278_ = v___x_273_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v_key_269_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_value_270_);
lean_ctor_set(v_reuseFailAlloc_279_, 2, v___x_276_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
else
{
lean_object* v___x_281_; 
lean_dec(v_value_270_);
lean_dec(v_key_269_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 1, v_b_267_);
lean_ctor_set(v___x_273_, 0, v_a_266_);
v___x_281_ = v___x_273_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v_a_266_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v_b_267_);
lean_ctor_set(v_reuseFailAlloc_282_, 2, v_tail_271_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(lean_object* v_x_284_, lean_object* v_x_285_){
_start:
{
if (lean_obj_tag(v_x_285_) == 0)
{
return v_x_284_;
}
else
{
lean_object* v_key_286_; lean_object* v_value_287_; lean_object* v_tail_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_311_; 
v_key_286_ = lean_ctor_get(v_x_285_, 0);
v_value_287_ = lean_ctor_get(v_x_285_, 1);
v_tail_288_ = lean_ctor_get(v_x_285_, 2);
v_isSharedCheck_311_ = !lean_is_exclusive(v_x_285_);
if (v_isSharedCheck_311_ == 0)
{
v___x_290_ = v_x_285_;
v_isShared_291_ = v_isSharedCheck_311_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_tail_288_);
lean_inc(v_value_287_);
lean_inc(v_key_286_);
lean_dec(v_x_285_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_311_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_292_; uint64_t v___x_293_; uint64_t v___x_294_; uint64_t v___x_295_; uint64_t v_fold_296_; uint64_t v___x_297_; uint64_t v___x_298_; uint64_t v___x_299_; size_t v___x_300_; size_t v___x_301_; size_t v___x_302_; size_t v___x_303_; size_t v___x_304_; lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_292_ = lean_array_get_size(v_x_284_);
v___x_293_ = l_Lean_Level_hash(v_key_286_);
v___x_294_ = 32ULL;
v___x_295_ = lean_uint64_shift_right(v___x_293_, v___x_294_);
v_fold_296_ = lean_uint64_xor(v___x_293_, v___x_295_);
v___x_297_ = 16ULL;
v___x_298_ = lean_uint64_shift_right(v_fold_296_, v___x_297_);
v___x_299_ = lean_uint64_xor(v_fold_296_, v___x_298_);
v___x_300_ = lean_uint64_to_usize(v___x_299_);
v___x_301_ = lean_usize_of_nat(v___x_292_);
v___x_302_ = ((size_t)1ULL);
v___x_303_ = lean_usize_sub(v___x_301_, v___x_302_);
v___x_304_ = lean_usize_land(v___x_300_, v___x_303_);
v___x_305_ = lean_array_uget_borrowed(v_x_284_, v___x_304_);
lean_inc(v___x_305_);
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 2, v___x_305_);
v___x_307_ = v___x_290_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_key_286_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v_value_287_);
lean_ctor_set(v_reuseFailAlloc_310_, 2, v___x_305_);
v___x_307_ = v_reuseFailAlloc_310_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; 
v___x_308_ = lean_array_uset(v_x_284_, v___x_304_, v___x_307_);
v_x_284_ = v___x_308_;
v_x_285_ = v_tail_288_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(lean_object* v_i_312_, lean_object* v_source_313_, lean_object* v_target_314_){
_start:
{
lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_315_ = lean_array_get_size(v_source_313_);
v___x_316_ = lean_nat_dec_lt(v_i_312_, v___x_315_);
if (v___x_316_ == 0)
{
lean_dec_ref(v_source_313_);
lean_dec(v_i_312_);
return v_target_314_;
}
else
{
lean_object* v_es_317_; lean_object* v___x_318_; lean_object* v_source_319_; lean_object* v_target_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v_es_317_ = lean_array_fget(v_source_313_, v_i_312_);
v___x_318_ = lean_box(0);
v_source_319_ = lean_array_fset(v_source_313_, v_i_312_, v___x_318_);
v_target_320_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_target_314_, v_es_317_);
v___x_321_ = lean_unsigned_to_nat(1u);
v___x_322_ = lean_nat_add(v_i_312_, v___x_321_);
lean_dec(v_i_312_);
v_i_312_ = v___x_322_;
v_source_313_ = v_source_319_;
v_target_314_ = v_target_320_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(lean_object* v_data_324_){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v_nbuckets_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_325_ = lean_array_get_size(v_data_324_);
v___x_326_ = lean_unsigned_to_nat(2u);
v_nbuckets_327_ = lean_nat_mul(v___x_325_, v___x_326_);
v___x_328_ = lean_unsigned_to_nat(0u);
v___x_329_ = lean_box(0);
v___x_330_ = lean_mk_array(v_nbuckets_327_, v___x_329_);
v___x_331_ = lean_array_propagate_mark(v_data_324_, v___x_330_);
v___x_332_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v___x_328_, v_data_324_, v___x_331_);
return v___x_332_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(lean_object* v_a_333_, lean_object* v_x_334_){
_start:
{
if (lean_obj_tag(v_x_334_) == 0)
{
uint8_t v___x_335_; 
v___x_335_ = 0;
return v___x_335_;
}
else
{
lean_object* v_key_336_; lean_object* v_tail_337_; uint8_t v___x_338_; 
v_key_336_ = lean_ctor_get(v_x_334_, 0);
v_tail_337_ = lean_ctor_get(v_x_334_, 2);
v___x_338_ = lean_level_eq(v_key_336_, v_a_333_);
if (v___x_338_ == 0)
{
v_x_334_ = v_tail_337_;
goto _start;
}
else
{
return v___x_338_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg___boxed(lean_object* v_a_340_, lean_object* v_x_341_){
_start:
{
uint8_t v_res_342_; lean_object* v_r_343_; 
v_res_342_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_340_, v_x_341_);
lean_dec(v_x_341_);
lean_dec(v_a_340_);
v_r_343_ = lean_box(v_res_342_);
return v_r_343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(lean_object* v_m_344_, lean_object* v_a_345_, lean_object* v_b_346_){
_start:
{
lean_object* v_size_347_; lean_object* v_buckets_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_391_; 
v_size_347_ = lean_ctor_get(v_m_344_, 0);
v_buckets_348_ = lean_ctor_get(v_m_344_, 1);
v_isSharedCheck_391_ = !lean_is_exclusive(v_m_344_);
if (v_isSharedCheck_391_ == 0)
{
v___x_350_ = v_m_344_;
v_isShared_351_ = v_isSharedCheck_391_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_buckets_348_);
lean_inc(v_size_347_);
lean_dec(v_m_344_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_391_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_352_; uint64_t v___x_353_; uint64_t v___x_354_; uint64_t v___x_355_; uint64_t v_fold_356_; uint64_t v___x_357_; uint64_t v___x_358_; uint64_t v___x_359_; size_t v___x_360_; size_t v___x_361_; size_t v___x_362_; size_t v___x_363_; size_t v___x_364_; lean_object* v_bkt_365_; uint8_t v___x_366_; 
v___x_352_ = lean_array_get_size(v_buckets_348_);
v___x_353_ = l_Lean_Level_hash(v_a_345_);
v___x_354_ = 32ULL;
v___x_355_ = lean_uint64_shift_right(v___x_353_, v___x_354_);
v_fold_356_ = lean_uint64_xor(v___x_353_, v___x_355_);
v___x_357_ = 16ULL;
v___x_358_ = lean_uint64_shift_right(v_fold_356_, v___x_357_);
v___x_359_ = lean_uint64_xor(v_fold_356_, v___x_358_);
v___x_360_ = lean_uint64_to_usize(v___x_359_);
v___x_361_ = lean_usize_of_nat(v___x_352_);
v___x_362_ = ((size_t)1ULL);
v___x_363_ = lean_usize_sub(v___x_361_, v___x_362_);
v___x_364_ = lean_usize_land(v___x_360_, v___x_363_);
v_bkt_365_ = lean_array_uget_borrowed(v_buckets_348_, v___x_364_);
v___x_366_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_345_, v_bkt_365_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; lean_object* v_size_x27_368_; lean_object* v___x_369_; lean_object* v_buckets_x27_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_367_ = lean_unsigned_to_nat(1u);
v_size_x27_368_ = lean_nat_add(v_size_347_, v___x_367_);
lean_dec(v_size_347_);
lean_inc(v_bkt_365_);
v___x_369_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_369_, 0, v_a_345_);
lean_ctor_set(v___x_369_, 1, v_b_346_);
lean_ctor_set(v___x_369_, 2, v_bkt_365_);
v_buckets_x27_370_ = lean_array_uset(v_buckets_348_, v___x_364_, v___x_369_);
v___x_371_ = lean_unsigned_to_nat(4u);
v___x_372_ = lean_nat_mul(v_size_x27_368_, v___x_371_);
v___x_373_ = lean_unsigned_to_nat(3u);
v___x_374_ = lean_nat_div(v___x_372_, v___x_373_);
lean_dec(v___x_372_);
v___x_375_ = lean_array_get_size(v_buckets_x27_370_);
v___x_376_ = lean_nat_dec_le(v___x_374_, v___x_375_);
lean_dec(v___x_374_);
if (v___x_376_ == 0)
{
lean_object* v_val_377_; lean_object* v___x_379_; 
v_val_377_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_buckets_x27_370_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v_val_377_);
lean_ctor_set(v___x_350_, 0, v_size_x27_368_);
v___x_379_ = v___x_350_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_size_x27_368_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_val_377_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
else
{
lean_object* v___x_382_; 
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v_buckets_x27_370_);
lean_ctor_set(v___x_350_, 0, v_size_x27_368_);
v___x_382_ = v___x_350_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_size_x27_368_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_buckets_x27_370_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
else
{
lean_object* v___x_384_; lean_object* v_buckets_x27_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
lean_inc(v_bkt_365_);
v___x_384_ = lean_box(0);
v_buckets_x27_385_ = lean_array_uset(v_buckets_348_, v___x_364_, v___x_384_);
v___x_386_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_345_, v_b_346_, v_bkt_365_);
v___x_387_ = lean_array_uset(v_buckets_x27_385_, v___x_364_, v___x_386_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v___x_387_);
v___x_389_ = v___x_350_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v_size_347_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v___x_387_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
}
}
}
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_392_ = lean_box(0);
v___x_393_ = lean_unsigned_to_nat(524288u);
v___x_394_ = lean_mk_array(v___x_393_, v___x_392_);
return v___x_394_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_395_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__0, &l_LeanExport_M_run___redArg___closed__0_once, _init_l_LeanExport_M_run___redArg___closed__0);
v___x_396_ = lean_unsigned_to_nat(0u);
v___x_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v___x_395_);
return v___x_397_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_398_ = lean_unsigned_to_nat(0u);
v___x_399_ = lean_box(0);
v___x_400_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__1, &l_LeanExport_M_run___redArg___closed__1_once, _init_l_LeanExport_M_run___redArg___closed__1);
v___x_401_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v___x_400_, v___x_399_, v___x_398_);
return v___x_401_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_402_ = lean_box(0);
v___x_403_ = lean_unsigned_to_nat(2048u);
v___x_404_ = lean_mk_array(v___x_403_, v___x_402_);
return v___x_404_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__4(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__3, &l_LeanExport_M_run___redArg___closed__3_once, _init_l_LeanExport_M_run___redArg___closed__3);
v___x_406_ = lean_unsigned_to_nat(0u);
v___x_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v___x_405_);
return v___x_407_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__5(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_408_ = lean_unsigned_to_nat(0u);
v___x_409_ = lean_box(0);
v___x_410_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__4, &l_LeanExport_M_run___redArg___closed__4_once, _init_l_LeanExport_M_run___redArg___closed__4);
v___x_411_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v___x_410_, v___x_409_, v___x_408_);
return v___x_411_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__6(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_412_ = lean_box(0);
v___x_413_ = lean_unsigned_to_nat(16777216u);
v___x_414_ = lean_mk_array(v___x_413_, v___x_412_);
return v___x_414_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__7(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_415_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__6, &l_LeanExport_M_run___redArg___closed__6_once, _init_l_LeanExport_M_run___redArg___closed__6);
v___x_416_ = lean_unsigned_to_nat(0u);
v___x_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_417_, 0, v___x_416_);
lean_ctor_set(v___x_417_, 1, v___x_415_);
return v___x_417_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__8(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_418_ = lean_box(0);
v___x_419_ = lean_unsigned_to_nat(16u);
v___x_420_ = lean_mk_array(v___x_419_, v___x_418_);
return v___x_420_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__9(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_421_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__8, &l_LeanExport_M_run___redArg___closed__8_once, _init_l_LeanExport_M_run___redArg___closed__8);
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v___x_421_);
return v___x_423_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__10(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_424_ = lean_box(0);
v___x_425_ = lean_unsigned_to_nat(262144u);
v___x_426_ = lean_mk_array(v___x_425_, v___x_424_);
return v___x_426_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__11(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_427_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__10, &l_LeanExport_M_run___redArg___closed__10_once, _init_l_LeanExport_M_run___redArg___closed__10);
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
lean_ctor_set(v___x_429_, 1, v___x_427_);
return v___x_429_;
}
}
static lean_object* _init_l_LeanExport_M_run___redArg___closed__12(void){
_start:
{
lean_object* v___x_430_; uint8_t v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_430_ = lean_box(1);
v___x_431_ = 0;
v___x_432_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__11, &l_LeanExport_M_run___redArg___closed__11_once, _init_l_LeanExport_M_run___redArg___closed__11);
v___x_433_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__9, &l_LeanExport_M_run___redArg___closed__9_once, _init_l_LeanExport_M_run___redArg___closed__9);
v___x_434_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__7, &l_LeanExport_M_run___redArg___closed__7_once, _init_l_LeanExport_M_run___redArg___closed__7);
v___x_435_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__5, &l_LeanExport_M_run___redArg___closed__5_once, _init_l_LeanExport_M_run___redArg___closed__5);
v___x_436_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__2, &l_LeanExport_M_run___redArg___closed__2_once, _init_l_LeanExport_M_run___redArg___closed__2);
v___x_437_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v___x_435_);
lean_ctor_set(v___x_437_, 2, v___x_434_);
lean_ctor_set(v___x_437_, 3, v___x_433_);
lean_ctor_set(v___x_437_, 4, v___x_432_);
lean_ctor_set(v___x_437_, 5, v___x_430_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*6, v___x_431_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*6 + 1, v___x_431_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*6 + 2, v___x_431_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg(lean_object* v_env_438_, lean_object* v_act_439_){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_441_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0, &l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0_once, _init_l___private_LeanExport_Basic_0__LeanExport_flushOut___closed__0);
v___x_442_ = lean_st_mk_ref(v___x_441_);
lean_inc(v___x_442_);
v___x_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_443_, 0, v_env_438_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
v___x_444_ = lean_obj_once(&l_LeanExport_M_run___redArg___closed__12, &l_LeanExport_M_run___redArg___closed__12_once, _init_l_LeanExport_M_run___redArg___closed__12);
v___x_445_ = lean_apply_3(v_act_439_, v___x_443_, v___x_444_, lean_box(0));
if (lean_obj_tag(v___x_445_) == 0)
{
lean_object* v_a_446_; lean_object* v_fst_447_; lean_object* v___x_448_; 
v_a_446_ = lean_ctor_get(v___x_445_, 0);
lean_inc(v_a_446_);
lean_dec_ref_known(v___x_445_, 1);
v_fst_447_ = lean_ctor_get(v_a_446_, 0);
lean_inc(v_fst_447_);
lean_dec(v_a_446_);
v___x_448_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v___x_442_);
lean_dec(v___x_442_);
if (lean_obj_tag(v___x_448_) == 0)
{
lean_object* v___x_449_; lean_object* v_flush_450_; lean_object* v___x_451_; 
lean_dec_ref_known(v___x_448_, 1);
v___x_449_ = lean_get_stdout();
v_flush_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc_ref(v_flush_450_);
lean_dec_ref(v___x_449_);
v___x_451_ = lean_apply_1(v_flush_450_, lean_box(0));
if (lean_obj_tag(v___x_451_) == 0)
{
lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_458_; 
v_isSharedCheck_458_ = !lean_is_exclusive(v___x_451_);
if (v_isSharedCheck_458_ == 0)
{
lean_object* v_unused_459_; 
v_unused_459_ = lean_ctor_get(v___x_451_, 0);
lean_dec(v_unused_459_);
v___x_453_ = v___x_451_;
v_isShared_454_ = v_isSharedCheck_458_;
goto v_resetjp_452_;
}
else
{
lean_dec(v___x_451_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_458_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_456_; 
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 0, v_fst_447_);
v___x_456_ = v___x_453_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v_fst_447_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
else
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_dec(v_fst_447_);
v_a_460_ = lean_ctor_get(v___x_451_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_451_);
if (v_isSharedCheck_467_ == 0)
{
v___x_462_ = v___x_451_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v___x_451_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_460_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
else
{
lean_object* v_a_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_475_; 
lean_dec(v_fst_447_);
v_a_468_ = lean_ctor_get(v___x_448_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_475_ == 0)
{
v___x_470_ = v___x_448_;
v_isShared_471_ = v_isSharedCheck_475_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_a_468_);
lean_dec(v___x_448_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_475_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v___x_473_; 
if (v_isShared_471_ == 0)
{
v___x_473_ = v___x_470_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v_a_468_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
}
else
{
lean_object* v_a_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_483_; 
lean_dec(v___x_442_);
v_a_476_ = lean_ctor_get(v___x_445_, 0);
v_isSharedCheck_483_ = !lean_is_exclusive(v___x_445_);
if (v_isSharedCheck_483_ == 0)
{
v___x_478_ = v___x_445_;
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_a_476_);
lean_dec(v___x_445_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_481_; 
if (v_isShared_479_ == 0)
{
v___x_481_ = v___x_478_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v_a_476_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___redArg___boxed(lean_object* v_env_484_, lean_object* v_act_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_LeanExport_M_run___redArg(v_env_484_, v_act_485_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run(lean_object* v_00_u03b1_488_, lean_object* v_env_489_, lean_object* v_act_490_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_LeanExport_M_run___redArg(v_env_489_, v_act_490_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_M_run___boxed(lean_object* v_00_u03b1_493_, lean_object* v_env_494_, lean_object* v_act_495_, lean_object* v_a_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l_LeanExport_M_run(v_00_u03b1_493_, v_env_494_, v_act_495_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0(lean_object* v_00_u03b2_498_, lean_object* v_m_499_, lean_object* v_a_500_, lean_object* v_b_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_m_499_, v_a_500_, v_b_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1(lean_object* v_00_u03b2_503_, lean_object* v_m_504_, lean_object* v_a_505_, lean_object* v_b_506_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_m_504_, v_a_505_, v_b_506_);
return v___x_507_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(lean_object* v_00_u03b2_508_, lean_object* v_a_509_, lean_object* v_x_510_){
_start:
{
uint8_t v___x_511_; 
v___x_511_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___redArg(v_a_509_, v_x_510_);
return v___x_511_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0___boxed(lean_object* v_00_u03b2_512_, lean_object* v_a_513_, lean_object* v_x_514_){
_start:
{
uint8_t v_res_515_; lean_object* v_r_516_; 
v_res_515_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__0(v_00_u03b2_512_, v_a_513_, v_x_514_);
lean_dec(v_x_514_);
lean_dec(v_a_513_);
v_r_516_ = lean_box(v_res_515_);
return v_r_516_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1(lean_object* v_00_u03b2_517_, lean_object* v_data_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1___redArg(v_data_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2(lean_object* v_00_u03b2_520_, lean_object* v_a_521_, lean_object* v_b_522_, lean_object* v_x_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__2___redArg(v_a_521_, v_b_522_, v_x_523_);
return v___x_524_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(lean_object* v_00_u03b2_525_, lean_object* v_a_526_, lean_object* v_x_527_){
_start:
{
uint8_t v___x_528_; 
v___x_528_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___redArg(v_a_526_, v_x_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4___boxed(lean_object* v_00_u03b2_529_, lean_object* v_a_530_, lean_object* v_x_531_){
_start:
{
uint8_t v_res_532_; lean_object* v_r_533_; 
v_res_532_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__4(v_00_u03b2_529_, v_a_530_, v_x_531_);
lean_dec(v_x_531_);
lean_dec(v_a_530_);
v_r_533_ = lean_box(v_res_532_);
return v_r_533_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5(lean_object* v_00_u03b2_534_, lean_object* v_data_535_){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5___redArg(v_data_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6(lean_object* v_00_u03b2_537_, lean_object* v_a_538_, lean_object* v_b_539_, lean_object* v_x_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__6___redArg(v_a_538_, v_b_539_, v_x_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_542_, lean_object* v_i_543_, lean_object* v_source_544_, lean_object* v_target_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2___redArg(v_i_543_, v_source_544_, v_target_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7(lean_object* v_00_u03b2_547_, lean_object* v_i_548_, lean_object* v_source_549_, lean_object* v_target_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7___redArg(v_i_548_, v_source_549_, v_target_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_552_, lean_object* v_x_553_, lean_object* v_x_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0_spec__1_spec__2_spec__4___redArg(v_x_553_, v_x_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_556_, lean_object* v_x_557_, lean_object* v_x_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1_spec__5_spec__7_spec__9___redArg(v_x_557_, v_x_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(lean_object* v_val_560_, lean_object* v_x_561_){
_start:
{
if (lean_obj_tag(v_x_561_) == 0)
{
lean_object* v_toConstantVal_562_; lean_object* v_name_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v_toConstantVal_562_ = lean_ctor_get(v_val_560_, 0);
lean_inc_ref(v_toConstantVal_562_);
lean_dec_ref(v_val_560_);
v_name_563_ = lean_ctor_get(v_toConstantVal_562_, 0);
lean_inc(v_name_563_);
lean_dec_ref(v_toConstantVal_562_);
v___x_564_ = l_Lean_NameSet_empty;
v___x_565_ = l_Lean_NameSet_insert(v___x_564_, v_name_563_);
v___x_566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_566_, 0, v___x_565_);
return v___x_566_;
}
else
{
lean_object* v_toConstantVal_567_; lean_object* v_val_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_577_; 
v_toConstantVal_567_ = lean_ctor_get(v_val_560_, 0);
lean_inc_ref(v_toConstantVal_567_);
lean_dec_ref(v_val_560_);
v_val_568_ = lean_ctor_get(v_x_561_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v_x_561_);
if (v_isSharedCheck_577_ == 0)
{
v___x_570_ = v_x_561_;
v_isShared_571_ = v_isSharedCheck_577_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_val_568_);
lean_dec(v_x_561_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_577_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v_name_572_; lean_object* v___x_573_; lean_object* v___x_575_; 
v_name_572_ = lean_ctor_get(v_toConstantVal_567_, 0);
lean_inc(v_name_572_);
lean_dec_ref(v_toConstantVal_567_);
v___x_573_ = l_Lean_NameSet_insert(v_val_568_, v_name_572_);
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 0, v___x_573_);
v___x_575_ = v___x_570_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_573_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(lean_object* v_val_578_, lean_object* v_k_579_, lean_object* v_t_580_){
_start:
{
if (lean_obj_tag(v_t_580_) == 0)
{
lean_object* v_size_581_; lean_object* v_k_582_; lean_object* v_v_583_; lean_object* v_l_584_; lean_object* v_r_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_600_; 
v_size_581_ = lean_ctor_get(v_t_580_, 0);
v_k_582_ = lean_ctor_get(v_t_580_, 1);
v_v_583_ = lean_ctor_get(v_t_580_, 2);
v_l_584_ = lean_ctor_get(v_t_580_, 3);
v_r_585_ = lean_ctor_get(v_t_580_, 4);
v_isSharedCheck_600_ = !lean_is_exclusive(v_t_580_);
if (v_isSharedCheck_600_ == 0)
{
v___x_587_ = v_t_580_;
v_isShared_588_ = v_isSharedCheck_600_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_r_585_);
lean_inc(v_l_584_);
lean_inc(v_v_583_);
lean_inc(v_k_582_);
lean_inc(v_size_581_);
lean_dec(v_t_580_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_600_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
uint8_t v___x_589_; 
v___x_589_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_579_, v_k_582_);
switch(v___x_589_)
{
case 0:
{
lean_object* v_impl_590_; lean_object* v___x_591_; 
lean_del_object(v___x_587_);
lean_dec(v_size_581_);
v_impl_590_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_578_, v_k_579_, v_l_584_);
v___x_591_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_582_, v_v_583_, v_impl_590_, v_r_585_);
return v___x_591_;
}
case 1:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v_val_594_; lean_object* v___x_596_; 
lean_dec(v_k_582_);
v___x_592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_592_, 0, v_v_583_);
v___x_593_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_578_, v___x_592_);
v_val_594_ = lean_ctor_get(v___x_593_, 0);
lean_inc(v_val_594_);
lean_dec(v___x_593_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 2, v_val_594_);
lean_ctor_set(v___x_587_, 1, v_k_579_);
v___x_596_ = v___x_587_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_size_581_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_k_579_);
lean_ctor_set(v_reuseFailAlloc_597_, 2, v_val_594_);
lean_ctor_set(v_reuseFailAlloc_597_, 3, v_l_584_);
lean_ctor_set(v_reuseFailAlloc_597_, 4, v_r_585_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
default: 
{
lean_object* v_impl_598_; lean_object* v___x_599_; 
lean_del_object(v___x_587_);
lean_dec(v_size_581_);
v_impl_598_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_578_, v_k_579_, v_r_585_);
v___x_599_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_582_, v_v_583_, v_l_584_, v_impl_598_);
return v___x_599_;
}
}
}
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v_val_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_601_ = lean_box(0);
v___x_602_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg___lam__0(v_val_578_, v___x_601_);
v_val_603_ = lean_ctor_get(v___x_602_, 0);
lean_inc(v_val_603_);
lean_dec(v___x_602_);
v___x_604_ = lean_unsigned_to_nat(1u);
v___x_605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
lean_ctor_set(v___x_605_, 1, v_k_579_);
lean_ctor_set(v___x_605_, 2, v_val_603_);
lean_ctor_set(v___x_605_, 3, v_t_580_);
lean_ctor_set(v___x_605_, 4, v_t_580_);
return v___x_605_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(lean_object* v_val_606_, lean_object* v_as_x27_607_, lean_object* v_b_608_, lean_object* v___y_609_){
_start:
{
if (lean_obj_tag(v_as_x27_607_) == 0)
{
lean_object* v___x_611_; lean_object* v___x_612_; 
lean_dec_ref(v_val_606_);
v___x_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_611_, 0, v_b_608_);
lean_ctor_set(v___x_611_, 1, v___y_609_);
v___x_612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
return v___x_612_;
}
else
{
lean_object* v_head_613_; lean_object* v_tail_614_; lean_object* v___x_615_; 
v_head_613_ = lean_ctor_get(v_as_x27_607_, 0);
v_tail_614_ = lean_ctor_get(v_as_x27_607_, 1);
lean_inc(v_head_613_);
lean_inc_ref(v_val_606_);
v___x_615_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_606_, v_head_613_, v_b_608_);
v_as_x27_607_ = v_tail_614_;
v_b_608_ = v___x_615_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg___boxed(lean_object* v_val_617_, lean_object* v_as_x27_618_, lean_object* v_b_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_617_, v_as_x27_618_, v_b_619_, v___y_620_);
lean_dec(v_as_x27_618_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0(lean_object* v_n_623_, lean_object* v_v_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_){
_start:
{
lean_object* v_a_630_; lean_object* v_snd_631_; 
if (lean_obj_tag(v_v_624_) == 7)
{
lean_object* v_val_637_; lean_object* v_all_638_; lean_object* v___x_639_; lean_object* v_a_640_; lean_object* v_fst_641_; lean_object* v_snd_642_; 
v_val_637_ = lean_ctor_get(v_v_624_, 0);
lean_inc_ref(v_val_637_);
lean_dec_ref_known(v_v_624_, 1);
v_all_638_ = lean_ctor_get(v_val_637_, 1);
lean_inc(v_all_638_);
v___x_639_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_637_, v_all_638_, v___y_625_, v___y_627_);
lean_dec(v_all_638_);
v_a_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_a_640_);
lean_dec_ref(v___x_639_);
v_fst_641_ = lean_ctor_get(v_a_640_, 0);
lean_inc(v_fst_641_);
v_snd_642_ = lean_ctor_get(v_a_640_, 1);
lean_inc(v_snd_642_);
lean_dec(v_a_640_);
v_a_630_ = v_fst_641_;
v_snd_631_ = v_snd_642_;
goto v___jp_629_;
}
else
{
lean_dec_ref(v_v_624_);
v_a_630_ = v___y_625_;
v_snd_631_ = v___y_627_;
goto v___jp_629_;
}
v___jp_629_:
{
lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_632_ = lean_box(0);
v___x_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
lean_ctor_set(v___x_633_, 1, v_a_630_);
v___x_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
v___x_635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
lean_ctor_set(v___x_635_, 1, v_snd_631_);
v___x_636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
return v___x_636_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___lam__0___boxed(lean_object* v_n_643_, lean_object* v_v_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_LeanExport_initState___lam__0(v_n_643_, v_v_644_, v___y_645_, v___y_646_, v___y_647_);
lean_dec_ref(v___y_646_);
lean_dec(v_n_643_);
return v_res_649_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__2(lean_object* v_x_651_){
_start:
{
if (lean_obj_tag(v_x_651_) == 0)
{
uint8_t v___x_652_; 
v___x_652_ = 0;
return v___x_652_;
}
else
{
lean_object* v_head_653_; lean_object* v_tail_654_; lean_object* v___x_655_; uint8_t v___x_656_; 
v_head_653_ = lean_ctor_get(v_x_651_, 0);
v_tail_654_ = lean_ctor_get(v_x_651_, 1);
v___x_655_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__2___closed__0));
v___x_656_ = lean_string_dec_eq(v_head_653_, v___x_655_);
if (v___x_656_ == 0)
{
v_x_651_ = v_tail_654_;
goto _start;
}
else
{
return v___x_656_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__2___boxed(lean_object* v_x_658_){
_start:
{
uint8_t v_res_659_; lean_object* v_r_660_; 
v_res_659_ = l_List_any___at___00LeanExport_initState_spec__2(v_x_658_);
lean_dec(v_x_658_);
v_r_660_ = lean_box(v_res_659_);
return v_r_660_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__0(lean_object* v_x_662_){
_start:
{
if (lean_obj_tag(v_x_662_) == 0)
{
uint8_t v___x_663_; 
v___x_663_ = 0;
return v___x_663_;
}
else
{
lean_object* v_head_664_; lean_object* v_tail_665_; lean_object* v___x_666_; uint8_t v___x_667_; 
v_head_664_ = lean_ctor_get(v_x_662_, 0);
v_tail_665_ = lean_ctor_get(v_x_662_, 1);
v___x_666_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__0___closed__0));
v___x_667_ = lean_string_dec_eq(v_head_664_, v___x_666_);
if (v___x_667_ == 0)
{
v_x_662_ = v_tail_665_;
goto _start;
}
else
{
return v___x_667_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__0___boxed(lean_object* v_x_669_){
_start:
{
uint8_t v_res_670_; lean_object* v_r_671_; 
v_res_670_ = l_List_any___at___00LeanExport_initState_spec__0(v_x_669_);
lean_dec(v_x_669_);
v_r_671_ = lean_box(v_res_670_);
return v_r_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(lean_object* v_t_672_, lean_object* v_f_673_, lean_object* v_init_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
switch(lean_obj_tag(v_t_672_))
{
case 0:
{
lean_object* v_key_679_; lean_object* v_val_680_; lean_object* v___x_681_; 
v_key_679_ = lean_ctor_get(v_t_672_, 0);
lean_inc(v_key_679_);
v_val_680_ = lean_ctor_get(v_t_672_, 1);
lean_inc(v_val_680_);
lean_dec_ref_known(v_t_672_, 2);
lean_inc_ref(v___y_676_);
v___x_681_ = lean_apply_7(v_f_673_, v_init_674_, v_key_679_, v_val_680_, v___y_675_, v___y_676_, v___y_677_, lean_box(0));
return v___x_681_;
}
case 1:
{
lean_object* v_children_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_698_; 
v_children_682_ = lean_ctor_get(v_t_672_, 1);
v_isSharedCheck_698_ = !lean_is_exclusive(v_t_672_);
if (v_isSharedCheck_698_ == 0)
{
lean_object* v_unused_699_; 
v_unused_699_ = lean_ctor_get(v_t_672_, 0);
lean_dec(v_unused_699_);
v___x_684_ = v_t_672_;
v_isShared_685_ = v_isSharedCheck_698_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_children_682_);
lean_dec(v_t_672_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_698_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_686_ = lean_unsigned_to_nat(0u);
v___x_687_ = lean_array_get_size(v_children_682_);
v___x_688_ = lean_nat_dec_lt(v___x_686_, v___x_687_);
if (v___x_688_ == 0)
{
lean_object* v___x_690_; 
lean_dec_ref(v_children_682_);
lean_dec_ref(v_f_673_);
if (v_isShared_685_ == 0)
{
lean_ctor_set_tag(v___x_684_, 0);
lean_ctor_set(v___x_684_, 1, v___y_675_);
lean_ctor_set(v___x_684_, 0, v_init_674_);
v___x_690_ = v___x_684_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_init_674_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v___y_675_);
v___x_690_ = v_reuseFailAlloc_694_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_691_, 0, v___x_690_);
v___x_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_692_, 0, v___x_691_);
lean_ctor_set(v___x_692_, 1, v___y_677_);
v___x_693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
return v___x_693_;
}
}
else
{
size_t v___x_695_; size_t v___x_696_; lean_object* v___x_697_; 
lean_del_object(v___x_684_);
v___x_695_ = ((size_t)0ULL);
v___x_696_ = lean_usize_of_nat(v___x_687_);
v___x_697_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_673_, v_children_682_, v___x_695_, v___x_696_, v_init_674_, v___y_675_, v___y_676_, v___y_677_);
lean_dec_ref(v_children_682_);
return v___x_697_;
}
}
}
default: 
{
lean_object* v_key_700_; lean_object* v_val_701_; lean_object* v_children_702_; lean_object* v___x_703_; 
v_key_700_ = lean_ctor_get(v_t_672_, 0);
lean_inc(v_key_700_);
v_val_701_ = lean_ctor_get(v_t_672_, 1);
lean_inc(v_val_701_);
v_children_702_ = lean_ctor_get(v_t_672_, 2);
lean_inc_ref(v_children_702_);
lean_dec_ref_known(v_t_672_, 3);
lean_inc_ref(v_f_673_);
lean_inc_ref(v___y_676_);
v___x_703_ = lean_apply_7(v_f_673_, v_init_674_, v_key_700_, v_val_701_, v___y_675_, v___y_676_, v___y_677_, lean_box(0));
if (lean_obj_tag(v___x_703_) == 0)
{
lean_object* v_a_704_; lean_object* v_fst_705_; 
v_a_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc(v_a_704_);
v_fst_705_ = lean_ctor_get(v_a_704_, 0);
if (lean_obj_tag(v_fst_705_) == 0)
{
lean_dec(v_a_704_);
lean_dec_ref(v_children_702_);
lean_dec_ref(v_f_673_);
return v___x_703_;
}
else
{
lean_object* v_a_706_; lean_object* v_snd_707_; lean_object* v_fst_708_; lean_object* v_snd_709_; lean_object* v___x_710_; lean_object* v___x_711_; uint8_t v___x_712_; 
v_a_706_ = lean_ctor_get(v_fst_705_, 0);
lean_inc(v_a_706_);
v_snd_707_ = lean_ctor_get(v_a_704_, 1);
lean_inc(v_snd_707_);
lean_dec(v_a_704_);
v_fst_708_ = lean_ctor_get(v_a_706_, 0);
lean_inc(v_fst_708_);
v_snd_709_ = lean_ctor_get(v_a_706_, 1);
lean_inc(v_snd_709_);
lean_dec(v_a_706_);
v___x_710_ = lean_unsigned_to_nat(0u);
v___x_711_ = lean_array_get_size(v_children_702_);
v___x_712_ = lean_nat_dec_lt(v___x_710_, v___x_711_);
if (v___x_712_ == 0)
{
lean_dec(v_snd_709_);
lean_dec(v_fst_708_);
lean_dec(v_snd_707_);
lean_dec_ref(v_children_702_);
lean_dec_ref(v_f_673_);
return v___x_703_;
}
else
{
size_t v___x_713_; size_t v___x_714_; lean_object* v___x_715_; 
lean_dec_ref_known(v___x_703_, 1);
v___x_713_ = ((size_t)0ULL);
v___x_714_ = lean_usize_of_nat(v___x_711_);
v___x_715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_673_, v_children_702_, v___x_713_, v___x_714_, v_fst_708_, v_snd_709_, v___y_676_, v_snd_707_);
lean_dec_ref(v_children_702_);
return v___x_715_;
}
}
}
else
{
lean_dec_ref(v_children_702_);
lean_dec_ref(v_f_673_);
return v___x_703_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(lean_object* v_f_716_, lean_object* v_as_717_, size_t v_i_718_, size_t v_stop_719_, lean_object* v_b_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
uint8_t v___x_725_; 
v___x_725_ = lean_usize_dec_eq(v_i_718_, v_stop_719_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_726_ = lean_array_uget_borrowed(v_as_717_, v_i_718_);
lean_inc_ref(v_f_716_);
lean_inc(v___x_726_);
v___x_727_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v___x_726_, v_f_716_, v_b_720_, v___y_721_, v___y_722_, v___y_723_);
if (lean_obj_tag(v___x_727_) == 0)
{
lean_object* v_a_728_; lean_object* v_fst_729_; 
v_a_728_ = lean_ctor_get(v___x_727_, 0);
v_fst_729_ = lean_ctor_get(v_a_728_, 0);
if (lean_obj_tag(v_fst_729_) == 0)
{
lean_dec_ref(v_f_716_);
return v___x_727_;
}
else
{
lean_object* v_a_730_; lean_object* v_snd_731_; lean_object* v_fst_732_; lean_object* v_snd_733_; size_t v___x_734_; size_t v___x_735_; 
lean_inc(v_a_728_);
lean_dec_ref_known(v___x_727_, 1);
v_a_730_ = lean_ctor_get(v_fst_729_, 0);
lean_inc(v_a_730_);
v_snd_731_ = lean_ctor_get(v_a_728_, 1);
lean_inc(v_snd_731_);
lean_dec(v_a_728_);
v_fst_732_ = lean_ctor_get(v_a_730_, 0);
lean_inc(v_fst_732_);
v_snd_733_ = lean_ctor_get(v_a_730_, 1);
lean_inc(v_snd_733_);
lean_dec(v_a_730_);
v___x_734_ = ((size_t)1ULL);
v___x_735_ = lean_usize_add(v_i_718_, v___x_734_);
v_i_718_ = v___x_735_;
v_b_720_ = v_fst_732_;
v___y_721_ = v_snd_733_;
v___y_723_ = v_snd_731_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_716_);
return v___x_727_;
}
}
else
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
lean_dec_ref(v_f_716_);
v___x_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_737_, 0, v_b_720_);
lean_ctor_set(v___x_737_, 1, v___y_721_);
v___x_738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_738_, 0, v___x_737_);
v___x_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
lean_ctor_set(v___x_739_, 1, v___y_723_);
v___x_740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_740_, 0, v___x_739_);
return v___x_740_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_f_741_, lean_object* v_as_742_, lean_object* v_i_743_, lean_object* v_stop_744_, lean_object* v_b_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_){
_start:
{
size_t v_i_boxed_750_; size_t v_stop_boxed_751_; lean_object* v_res_752_; 
v_i_boxed_750_ = lean_unbox_usize(v_i_743_);
lean_dec(v_i_743_);
v_stop_boxed_751_ = lean_unbox_usize(v_stop_744_);
lean_dec(v_stop_744_);
v_res_752_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_741_, v_as_742_, v_i_boxed_750_, v_stop_boxed_751_, v_b_745_, v___y_746_, v___y_747_, v___y_748_);
lean_dec_ref(v___y_747_);
lean_dec_ref(v_as_742_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg___boxed(lean_object* v_t_753_, lean_object* v_f_754_, lean_object* v_init_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_753_, v_f_754_, v_init_755_, v___y_756_, v___y_757_, v___y_758_);
lean_dec_ref(v___y_757_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(lean_object* v_t_761_, lean_object* v_f_762_, lean_object* v_init_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_){
_start:
{
switch(lean_obj_tag(v_t_761_))
{
case 0:
{
lean_object* v_tree_768_; lean_object* v___x_769_; 
v_tree_768_ = lean_ctor_get(v_t_761_, 1);
lean_inc_ref(v_tree_768_);
lean_dec_ref_known(v_t_761_, 2);
v___x_769_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_tree_768_, v_f_762_, v_init_763_, v___y_764_, v___y_765_, v___y_766_);
return v___x_769_;
}
case 1:
{
lean_object* v_key_770_; lean_object* v_entry_x3f_771_; lean_object* v_children_772_; lean_object* v_s_774_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_777_; 
v_key_770_ = lean_ctor_get(v_t_761_, 0);
lean_inc(v_key_770_);
v_entry_x3f_771_ = lean_ctor_get(v_t_761_, 1);
lean_inc(v_entry_x3f_771_);
v_children_772_ = lean_ctor_get(v_t_761_, 2);
lean_inc_ref(v_children_772_);
lean_dec_ref_known(v_t_761_, 3);
if (lean_obj_tag(v_entry_x3f_771_) == 1)
{
lean_object* v_val_788_; lean_object* v_fst_789_; lean_object* v___x_790_; 
v_val_788_ = lean_ctor_get(v_entry_x3f_771_, 0);
lean_inc(v_val_788_);
lean_dec_ref_known(v_entry_x3f_771_, 1);
v_fst_789_ = lean_ctor_get(v_val_788_, 0);
lean_inc(v_fst_789_);
lean_dec(v_val_788_);
lean_inc_ref(v_f_762_);
lean_inc_ref(v___y_765_);
v___x_790_ = lean_apply_7(v_f_762_, v_init_763_, v_key_770_, v_fst_789_, v___y_764_, v___y_765_, v___y_766_, lean_box(0));
if (lean_obj_tag(v___x_790_) == 0)
{
lean_object* v_a_791_; lean_object* v_fst_792_; 
v_a_791_ = lean_ctor_get(v___x_790_, 0);
lean_inc(v_a_791_);
v_fst_792_ = lean_ctor_get(v_a_791_, 0);
if (lean_obj_tag(v_fst_792_) == 0)
{
lean_dec(v_a_791_);
lean_dec_ref(v_children_772_);
lean_dec_ref(v_f_762_);
return v___x_790_;
}
else
{
lean_object* v_a_793_; lean_object* v_snd_794_; lean_object* v_fst_795_; lean_object* v_snd_796_; 
lean_dec_ref_known(v___x_790_, 1);
v_a_793_ = lean_ctor_get(v_fst_792_, 0);
lean_inc(v_a_793_);
v_snd_794_ = lean_ctor_get(v_a_791_, 1);
lean_inc(v_snd_794_);
lean_dec(v_a_791_);
v_fst_795_ = lean_ctor_get(v_a_793_, 0);
lean_inc(v_fst_795_);
v_snd_796_ = lean_ctor_get(v_a_793_, 1);
lean_inc(v_snd_796_);
lean_dec(v_a_793_);
v_s_774_ = v_fst_795_;
v___y_775_ = v_snd_796_;
v___y_776_ = v___y_765_;
v___y_777_ = v_snd_794_;
goto v___jp_773_;
}
}
else
{
lean_dec_ref(v_children_772_);
lean_dec_ref(v_f_762_);
return v___x_790_;
}
}
else
{
lean_dec(v_entry_x3f_771_);
lean_dec(v_key_770_);
v_s_774_ = v_init_763_;
v___y_775_ = v___y_764_;
v___y_776_ = v___y_765_;
v___y_777_ = v___y_766_;
goto v___jp_773_;
}
v___jp_773_:
{
lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_778_ = lean_unsigned_to_nat(0u);
v___x_779_ = lean_array_get_size(v_children_772_);
v___x_780_ = lean_nat_dec_lt(v___x_778_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
lean_dec_ref(v_children_772_);
lean_dec_ref(v_f_762_);
v___x_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_781_, 0, v_s_774_);
lean_ctor_set(v___x_781_, 1, v___y_775_);
v___x_782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
v___x_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
lean_ctor_set(v___x_783_, 1, v___y_777_);
v___x_784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
return v___x_784_;
}
else
{
size_t v___x_785_; size_t v___x_786_; lean_object* v___x_787_; 
v___x_785_ = ((size_t)0ULL);
v___x_786_ = lean_usize_of_nat(v___x_779_);
v___x_787_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_762_, v_children_772_, v___x_785_, v___x_786_, v_s_774_, v___y_775_, v___y_776_, v___y_777_);
lean_dec_ref(v_children_772_);
return v___x_787_;
}
}
}
default: 
{
lean_object* v_key_797_; lean_object* v_entry_x3f_798_; lean_object* v_children_799_; lean_object* v_s_801_; lean_object* v___y_802_; lean_object* v___y_803_; lean_object* v___y_804_; 
v_key_797_ = lean_ctor_get(v_t_761_, 0);
lean_inc(v_key_797_);
v_entry_x3f_798_ = lean_ctor_get(v_t_761_, 1);
lean_inc(v_entry_x3f_798_);
v_children_799_ = lean_ctor_get(v_t_761_, 2);
lean_inc_ref(v_children_799_);
lean_dec_ref_known(v_t_761_, 3);
if (lean_obj_tag(v_entry_x3f_798_) == 1)
{
lean_object* v_val_816_; lean_object* v_fst_817_; lean_object* v___x_818_; 
v_val_816_ = lean_ctor_get(v_entry_x3f_798_, 0);
lean_inc(v_val_816_);
lean_dec_ref_known(v_entry_x3f_798_, 1);
v_fst_817_ = lean_ctor_get(v_val_816_, 0);
lean_inc(v_fst_817_);
lean_dec(v_val_816_);
lean_inc_ref(v_f_762_);
lean_inc_ref(v___y_765_);
v___x_818_ = lean_apply_7(v_f_762_, v_init_763_, v_key_797_, v_fst_817_, v___y_764_, v___y_765_, v___y_766_, lean_box(0));
if (lean_obj_tag(v___x_818_) == 0)
{
lean_object* v_a_819_; lean_object* v_fst_820_; 
v_a_819_ = lean_ctor_get(v___x_818_, 0);
lean_inc(v_a_819_);
v_fst_820_ = lean_ctor_get(v_a_819_, 0);
if (lean_obj_tag(v_fst_820_) == 0)
{
lean_dec(v_a_819_);
lean_dec_ref(v_children_799_);
lean_dec_ref(v_f_762_);
return v___x_818_;
}
else
{
lean_object* v_a_821_; lean_object* v_snd_822_; lean_object* v_fst_823_; lean_object* v_snd_824_; 
lean_dec_ref_known(v___x_818_, 1);
v_a_821_ = lean_ctor_get(v_fst_820_, 0);
lean_inc(v_a_821_);
v_snd_822_ = lean_ctor_get(v_a_819_, 1);
lean_inc(v_snd_822_);
lean_dec(v_a_819_);
v_fst_823_ = lean_ctor_get(v_a_821_, 0);
lean_inc(v_fst_823_);
v_snd_824_ = lean_ctor_get(v_a_821_, 1);
lean_inc(v_snd_824_);
lean_dec(v_a_821_);
v_s_801_ = v_fst_823_;
v___y_802_ = v_snd_824_;
v___y_803_ = v___y_765_;
v___y_804_ = v_snd_822_;
goto v___jp_800_;
}
}
else
{
lean_dec_ref(v_children_799_);
lean_dec_ref(v_f_762_);
return v___x_818_;
}
}
else
{
lean_dec(v_entry_x3f_798_);
lean_dec(v_key_797_);
v_s_801_ = v_init_763_;
v___y_802_ = v___y_764_;
v___y_803_ = v___y_765_;
v___y_804_ = v___y_766_;
goto v___jp_800_;
}
v___jp_800_:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; uint8_t v___x_808_; 
v___x_805_ = lean_thunk_get_own(v_children_799_);
lean_dec_ref(v_children_799_);
v___x_806_ = lean_unsigned_to_nat(0u);
v___x_807_ = lean_array_get_size(v___x_805_);
v___x_808_ = lean_nat_dec_lt(v___x_806_, v___x_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
lean_dec(v___x_805_);
lean_dec_ref(v_f_762_);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v_s_801_);
lean_ctor_set(v___x_809_, 1, v___y_802_);
v___x_810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v___x_810_);
lean_ctor_set(v___x_811_, 1, v___y_804_);
v___x_812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_812_, 0, v___x_811_);
return v___x_812_;
}
else
{
size_t v___x_813_; size_t v___x_814_; lean_object* v___x_815_; 
v___x_813_ = ((size_t)0ULL);
v___x_814_ = lean_usize_of_nat(v___x_807_);
v___x_815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_762_, v___x_805_, v___x_813_, v___x_814_, v_s_801_, v___y_802_, v___y_803_, v___y_804_);
lean_dec(v___x_805_);
return v___x_815_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(lean_object* v_f_825_, lean_object* v_as_826_, size_t v_i_827_, size_t v_stop_828_, lean_object* v_b_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
uint8_t v___x_834_; 
v___x_834_ = lean_usize_dec_eq(v_i_827_, v_stop_828_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_835_ = lean_array_uget_borrowed(v_as_826_, v_i_827_);
lean_inc_ref(v_f_825_);
lean_inc(v___x_835_);
v___x_836_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v___x_835_, v_f_825_, v_b_829_, v___y_830_, v___y_831_, v___y_832_);
if (lean_obj_tag(v___x_836_) == 0)
{
lean_object* v_a_837_; lean_object* v_fst_838_; 
v_a_837_ = lean_ctor_get(v___x_836_, 0);
v_fst_838_ = lean_ctor_get(v_a_837_, 0);
if (lean_obj_tag(v_fst_838_) == 0)
{
lean_dec_ref(v_f_825_);
return v___x_836_;
}
else
{
lean_object* v_a_839_; lean_object* v_snd_840_; lean_object* v_fst_841_; lean_object* v_snd_842_; size_t v___x_843_; size_t v___x_844_; 
lean_inc(v_a_837_);
lean_dec_ref_known(v___x_836_, 1);
v_a_839_ = lean_ctor_get(v_fst_838_, 0);
lean_inc(v_a_839_);
v_snd_840_ = lean_ctor_get(v_a_837_, 1);
lean_inc(v_snd_840_);
lean_dec(v_a_837_);
v_fst_841_ = lean_ctor_get(v_a_839_, 0);
lean_inc(v_fst_841_);
v_snd_842_ = lean_ctor_get(v_a_839_, 1);
lean_inc(v_snd_842_);
lean_dec(v_a_839_);
v___x_843_ = ((size_t)1ULL);
v___x_844_ = lean_usize_add(v_i_827_, v___x_843_);
v_i_827_ = v___x_844_;
v_b_829_ = v_fst_841_;
v___y_830_ = v_snd_842_;
v___y_832_ = v_snd_840_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_825_);
return v___x_836_;
}
}
else
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
lean_dec_ref(v_f_825_);
v___x_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_846_, 0, v_b_829_);
lean_ctor_set(v___x_846_, 1, v___y_830_);
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
v___x_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
lean_ctor_set(v___x_848_, 1, v___y_832_);
v___x_849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
return v___x_849_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_f_850_, lean_object* v_as_851_, lean_object* v_i_852_, lean_object* v_stop_853_, lean_object* v_b_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
size_t v_i_boxed_859_; size_t v_stop_boxed_860_; lean_object* v_res_861_; 
v_i_boxed_859_ = lean_unbox_usize(v_i_852_);
lean_dec(v_i_852_);
v_stop_boxed_860_ = lean_unbox_usize(v_stop_853_);
lean_dec(v_stop_853_);
v_res_861_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_850_, v_as_851_, v_i_boxed_859_, v_stop_boxed_860_, v_b_854_, v___y_855_, v___y_856_, v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec_ref(v_as_851_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_t_862_, lean_object* v_f_863_, lean_object* v_init_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_862_, v_f_863_, v_init_864_, v___y_865_, v___y_866_, v___y_867_);
lean_dec_ref(v___y_866_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(lean_object* v_t_870_, lean_object* v_f_871_, lean_object* v_init_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v_tree_877_; lean_object* v___x_878_; 
v_tree_877_ = lean_ctor_get(v_t_870_, 1);
lean_inc_ref(v_tree_877_);
lean_dec_ref(v_t_870_);
v___x_878_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_tree_877_, v_f_871_, v_init_872_, v___y_873_, v___y_874_, v___y_875_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg___boxed(lean_object* v_t_879_, lean_object* v_f_880_, lean_object* v_init_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
lean_object* v_res_886_; 
v_res_886_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_879_, v_f_880_, v_init_881_, v___y_882_, v___y_883_, v___y_884_);
lean_dec_ref(v___y_883_);
return v_res_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(lean_object* v_f_887_, lean_object* v_x_888_, lean_object* v_n_889_, lean_object* v_v_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
lean_object* v___x_895_; 
lean_inc_ref(v___y_892_);
v___x_895_ = lean_apply_6(v_f_887_, v_n_889_, v_v_890_, v___y_891_, v___y_892_, v___y_893_, lean_box(0));
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed(lean_object* v_f_896_, lean_object* v_x_897_, lean_object* v_n_898_, lean_object* v_v_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
lean_object* v_res_904_; 
v_res_904_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0(v_f_896_, v_x_897_, v_n_898_, v_v_899_, v___y_900_, v___y_901_, v___y_902_);
lean_dec_ref(v___y_901_);
return v_res_904_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(lean_object* v_t_905_, lean_object* v_f_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
lean_object* v___f_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___f_911_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_911_, 0, v_f_906_);
v___x_912_ = lean_box(0);
v___x_913_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_905_, v___f_911_, v___x_912_, v___y_907_, v___y_908_, v___y_909_);
return v___x_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg___boxed(lean_object* v_t_914_, lean_object* v_f_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_914_, v_f_915_, v___y_916_, v___y_917_, v___y_918_);
lean_dec_ref(v___y_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(lean_object* v_f_921_, lean_object* v_keys_922_, lean_object* v_vals_923_, lean_object* v_i_924_, lean_object* v_acc_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_930_ = lean_array_get_size(v_keys_922_);
v___x_931_ = lean_nat_dec_lt(v_i_924_, v___x_930_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
lean_dec(v_i_924_);
lean_dec_ref(v_f_921_);
v___x_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_932_, 0, v_acc_925_);
lean_ctor_set(v___x_932_, 1, v___y_926_);
v___x_933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_933_);
lean_ctor_set(v___x_934_, 1, v___y_928_);
v___x_935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
return v___x_935_;
}
else
{
lean_object* v_k_936_; lean_object* v_v_937_; lean_object* v___x_938_; 
v_k_936_ = lean_array_fget_borrowed(v_keys_922_, v_i_924_);
v_v_937_ = lean_array_fget_borrowed(v_vals_923_, v_i_924_);
lean_inc_ref(v_f_921_);
lean_inc_ref(v___y_927_);
lean_inc(v_v_937_);
lean_inc(v_k_936_);
v___x_938_ = lean_apply_7(v_f_921_, v_acc_925_, v_k_936_, v_v_937_, v___y_926_, v___y_927_, v___y_928_, lean_box(0));
if (lean_obj_tag(v___x_938_) == 0)
{
lean_object* v_a_939_; lean_object* v_fst_940_; 
v_a_939_ = lean_ctor_get(v___x_938_, 0);
lean_inc(v_a_939_);
v_fst_940_ = lean_ctor_get(v_a_939_, 0);
if (lean_obj_tag(v_fst_940_) == 0)
{
lean_dec(v_a_939_);
lean_dec(v_i_924_);
lean_dec_ref(v_f_921_);
return v___x_938_;
}
else
{
lean_object* v_a_941_; lean_object* v_snd_942_; lean_object* v_fst_943_; lean_object* v_snd_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
lean_dec_ref_known(v___x_938_, 1);
v_a_941_ = lean_ctor_get(v_fst_940_, 0);
lean_inc(v_a_941_);
v_snd_942_ = lean_ctor_get(v_a_939_, 1);
lean_inc(v_snd_942_);
lean_dec(v_a_939_);
v_fst_943_ = lean_ctor_get(v_a_941_, 0);
lean_inc(v_fst_943_);
v_snd_944_ = lean_ctor_get(v_a_941_, 1);
lean_inc(v_snd_944_);
lean_dec(v_a_941_);
v___x_945_ = lean_unsigned_to_nat(1u);
v___x_946_ = lean_nat_add(v_i_924_, v___x_945_);
lean_dec(v_i_924_);
v_i_924_ = v___x_946_;
v_acc_925_ = v_fst_943_;
v___y_926_ = v_snd_944_;
v___y_928_ = v_snd_942_;
goto _start;
}
}
else
{
lean_dec(v_i_924_);
lean_dec_ref(v_f_921_);
return v___x_938_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg___boxed(lean_object* v_f_948_, lean_object* v_keys_949_, lean_object* v_vals_950_, lean_object* v_i_951_, lean_object* v_acc_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v_res_957_; 
v_res_957_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_948_, v_keys_949_, v_vals_950_, v_i_951_, v_acc_952_, v___y_953_, v___y_954_, v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec_ref(v_vals_950_);
lean_dec_ref(v_keys_949_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(lean_object* v_f_958_, lean_object* v_as_959_, size_t v_i_960_, size_t v_stop_961_, lean_object* v_b_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
lean_object* v_fst_968_; lean_object* v_snd_969_; lean_object* v_snd_970_; lean_object* v___y_975_; uint8_t v___x_982_; 
v___x_982_ = lean_usize_dec_eq(v_i_960_, v_stop_961_);
if (v___x_982_ == 0)
{
lean_object* v___x_983_; 
v___x_983_ = lean_array_uget_borrowed(v_as_959_, v_i_960_);
switch(lean_obj_tag(v___x_983_))
{
case 0:
{
lean_object* v_key_984_; lean_object* v_val_985_; lean_object* v___x_986_; 
v_key_984_ = lean_ctor_get(v___x_983_, 0);
v_val_985_ = lean_ctor_get(v___x_983_, 1);
lean_inc_ref(v_f_958_);
lean_inc_ref(v___y_964_);
lean_inc(v_val_985_);
lean_inc(v_key_984_);
v___x_986_ = lean_apply_7(v_f_958_, v_b_962_, v_key_984_, v_val_985_, v___y_963_, v___y_964_, v___y_965_, lean_box(0));
v___y_975_ = v___x_986_;
goto v___jp_974_;
}
case 1:
{
lean_object* v_node_987_; lean_object* v___x_988_; 
v_node_987_ = lean_ctor_get(v___x_983_, 0);
lean_inc(v_node_987_);
lean_inc_ref(v_f_958_);
v___x_988_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_958_, v_node_987_, v_b_962_, v___y_963_, v___y_964_, v___y_965_);
v___y_975_ = v___x_988_;
goto v___jp_974_;
}
default: 
{
v_fst_968_ = v_b_962_;
v_snd_969_ = v___y_963_;
v_snd_970_ = v___y_965_;
goto v___jp_967_;
}
}
}
else
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
lean_dec_ref(v_f_958_);
v___x_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_989_, 0, v_b_962_);
lean_ctor_set(v___x_989_, 1, v___y_963_);
v___x_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
v___x_991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_991_, 0, v___x_990_);
lean_ctor_set(v___x_991_, 1, v___y_965_);
v___x_992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_992_, 0, v___x_991_);
return v___x_992_;
}
v___jp_967_:
{
size_t v___x_971_; size_t v___x_972_; 
v___x_971_ = ((size_t)1ULL);
v___x_972_ = lean_usize_add(v_i_960_, v___x_971_);
v_i_960_ = v___x_972_;
v_b_962_ = v_fst_968_;
v___y_963_ = v_snd_969_;
v___y_965_ = v_snd_970_;
goto _start;
}
v___jp_974_:
{
if (lean_obj_tag(v___y_975_) == 0)
{
lean_object* v_a_976_; lean_object* v_fst_977_; 
v_a_976_ = lean_ctor_get(v___y_975_, 0);
v_fst_977_ = lean_ctor_get(v_a_976_, 0);
if (lean_obj_tag(v_fst_977_) == 0)
{
lean_dec_ref(v_f_958_);
return v___y_975_;
}
else
{
lean_object* v_a_978_; lean_object* v_snd_979_; lean_object* v_fst_980_; lean_object* v_snd_981_; 
lean_inc(v_a_976_);
lean_dec_ref_known(v___y_975_, 1);
v_a_978_ = lean_ctor_get(v_fst_977_, 0);
lean_inc(v_a_978_);
v_snd_979_ = lean_ctor_get(v_a_976_, 1);
lean_inc(v_snd_979_);
lean_dec(v_a_976_);
v_fst_980_ = lean_ctor_get(v_a_978_, 0);
lean_inc(v_fst_980_);
v_snd_981_ = lean_ctor_get(v_a_978_, 1);
lean_inc(v_snd_981_);
lean_dec(v_a_978_);
v_fst_968_ = v_fst_980_;
v_snd_969_ = v_snd_981_;
v_snd_970_ = v_snd_979_;
goto v___jp_967_;
}
}
else
{
lean_dec_ref(v_f_958_);
return v___y_975_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(lean_object* v_f_993_, lean_object* v_x_994_, lean_object* v_x_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
if (lean_obj_tag(v_x_994_) == 0)
{
lean_object* v_es_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1016_; 
v_es_1000_ = lean_ctor_get(v_x_994_, 0);
v_isSharedCheck_1016_ = !lean_is_exclusive(v_x_994_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_1002_ = v_x_994_;
v_isShared_1003_ = v_isSharedCheck_1016_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_es_1000_);
lean_dec(v_x_994_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1016_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; uint8_t v___x_1006_; 
v___x_1004_ = lean_unsigned_to_nat(0u);
v___x_1005_ = lean_array_get_size(v_es_1000_);
v___x_1006_ = lean_nat_dec_lt(v___x_1004_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1009_; 
lean_dec_ref(v_es_1000_);
lean_dec_ref(v_f_993_);
v___x_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1007_, 0, v_x_995_);
lean_ctor_set(v___x_1007_, 1, v___y_996_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set_tag(v___x_1002_, 1);
lean_ctor_set(v___x_1002_, 0, v___x_1007_);
v___x_1009_ = v___x_1002_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v___x_1007_);
v___x_1009_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v___y_998_);
v___x_1011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1010_);
return v___x_1011_;
}
}
else
{
size_t v___x_1013_; size_t v___x_1014_; lean_object* v___x_1015_; 
lean_del_object(v___x_1002_);
v___x_1013_ = ((size_t)0ULL);
v___x_1014_ = lean_usize_of_nat(v___x_1005_);
v___x_1015_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_993_, v_es_1000_, v___x_1013_, v___x_1014_, v_x_995_, v___y_996_, v___y_997_, v___y_998_);
lean_dec_ref(v_es_1000_);
return v___x_1015_;
}
}
}
else
{
lean_object* v_ks_1017_; lean_object* v_vs_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v_ks_1017_ = lean_ctor_get(v_x_994_, 0);
lean_inc_ref(v_ks_1017_);
v_vs_1018_ = lean_ctor_get(v_x_994_, 1);
lean_inc_ref(v_vs_1018_);
lean_dec_ref_known(v_x_994_, 2);
v___x_1019_ = lean_unsigned_to_nat(0u);
v___x_1020_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_993_, v_ks_1017_, v_vs_1018_, v___x_1019_, v_x_995_, v___y_996_, v___y_997_, v___y_998_);
lean_dec_ref(v_vs_1018_);
lean_dec_ref(v_ks_1017_);
return v___x_1020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v_f_1021_, lean_object* v_x_1022_, lean_object* v_x_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1021_, v_x_1022_, v_x_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
lean_dec_ref(v___y_1025_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg___boxed(lean_object* v_f_1029_, lean_object* v_as_1030_, lean_object* v_i_1031_, lean_object* v_stop_1032_, lean_object* v_b_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
size_t v_i_boxed_1038_; size_t v_stop_boxed_1039_; lean_object* v_res_1040_; 
v_i_boxed_1038_ = lean_unbox_usize(v_i_1031_);
lean_dec(v_i_1031_);
v_stop_boxed_1039_ = lean_unbox_usize(v_stop_1032_);
lean_dec(v_stop_1032_);
v_res_1040_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1029_, v_as_1030_, v_i_boxed_1038_, v_stop_boxed_1039_, v_b_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec_ref(v_as_1030_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(lean_object* v_f_1041_, lean_object* v_x_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v___x_1049_; 
lean_inc_ref(v___y_1046_);
v___x_1049_ = lean_apply_6(v_f_1041_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, lean_box(0));
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed(lean_object* v_f_1050_, lean_object* v_x_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0(v_f_1050_, v_x_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
lean_dec_ref(v___y_1055_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(lean_object* v_map_1059_, lean_object* v_f_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v___f_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___f_1065_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1065_, 0, v_f_1060_);
v___x_1066_ = lean_box(0);
v___x_1067_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v___f_1065_, v_map_1059_, v___x_1066_, v___y_1061_, v___y_1062_, v___y_1063_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg___boxed(lean_object* v_map_1068_, lean_object* v_f_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1068_, v_f_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
lean_dec_ref(v___y_1071_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(lean_object* v_map_1075_, lean_object* v_f_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_map_u2081_1081_; lean_object* v_map_u2082_1082_; lean_object* v___x_1083_; 
v_map_u2081_1081_ = lean_ctor_get(v_map_1075_, 0);
lean_inc_ref(v_map_u2081_1081_);
v_map_u2082_1082_ = lean_ctor_get(v_map_1075_, 1);
lean_inc_ref(v_map_u2082_1082_);
lean_dec_ref(v_map_1075_);
lean_inc_ref(v_f_1076_);
v___x_1083_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_map_u2081_1081_, v_f_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
if (lean_obj_tag(v___x_1083_) == 0)
{
lean_object* v_a_1084_; lean_object* v_fst_1085_; 
v_a_1084_ = lean_ctor_get(v___x_1083_, 0);
v_fst_1085_ = lean_ctor_get(v_a_1084_, 0);
if (lean_obj_tag(v_fst_1085_) == 0)
{
lean_dec_ref(v_map_u2082_1082_);
lean_dec_ref(v_f_1076_);
return v___x_1083_;
}
else
{
lean_object* v_a_1086_; lean_object* v_snd_1087_; lean_object* v_snd_1088_; lean_object* v___x_1089_; 
lean_inc(v_a_1084_);
lean_dec_ref_known(v___x_1083_, 1);
v_a_1086_ = lean_ctor_get(v_fst_1085_, 0);
lean_inc(v_a_1086_);
v_snd_1087_ = lean_ctor_get(v_a_1084_, 1);
lean_inc(v_snd_1087_);
lean_dec(v_a_1084_);
v_snd_1088_ = lean_ctor_get(v_a_1086_, 1);
lean_inc(v_snd_1088_);
lean_dec(v_a_1086_);
v___x_1089_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_u2082_1082_, v_f_1076_, v_snd_1088_, v___y_1078_, v_snd_1087_);
return v___x_1089_;
}
}
else
{
lean_dec_ref(v_map_u2082_1082_);
lean_dec_ref(v_f_1076_);
return v___x_1083_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5___boxed(lean_object* v_map_1090_, lean_object* v_f_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v_map_1090_, v_f_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
lean_dec_ref(v___y_1093_);
return v_res_1096_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00LeanExport_initState_spec__1(lean_object* v_x_1098_){
_start:
{
if (lean_obj_tag(v_x_1098_) == 0)
{
uint8_t v___x_1099_; 
v___x_1099_ = 0;
return v___x_1099_;
}
else
{
lean_object* v_head_1100_; lean_object* v_tail_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_head_1100_ = lean_ctor_get(v_x_1098_, 0);
v_tail_1101_ = lean_ctor_get(v_x_1098_, 1);
v___x_1102_ = ((lean_object*)(l_List_any___at___00LeanExport_initState_spec__1___closed__0));
v___x_1103_ = lean_string_dec_eq(v_head_1100_, v___x_1102_);
if (v___x_1103_ == 0)
{
v_x_1098_ = v_tail_1101_;
goto _start;
}
else
{
return v___x_1103_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00LeanExport_initState_spec__1___boxed(lean_object* v_x_1105_){
_start:
{
uint8_t v_res_1106_; lean_object* v_r_1107_; 
v_res_1106_ = l_List_any___at___00LeanExport_initState_spec__1(v_x_1105_);
lean_dec(v_x_1105_);
v_r_1107_ = lean_box(v_res_1106_);
return v_r_1107_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState(lean_object* v_env_1109_, lean_object* v_cliOptions_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_){
_start:
{
lean_object* v_fst_1115_; lean_object* v_snd_1116_; lean_object* v___f_1136_; lean_object* v_recursorMap_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___f_1136_ = ((lean_object*)(l_LeanExport_initState___closed__0));
v_recursorMap_1137_ = lean_box(1);
v___x_1138_ = l_Lean_Environment_constants(v_env_1109_);
v___x_1139_ = l_Lean_ConstMap_forM___at___00LeanExport_initState_spec__5(v___x_1138_, v___f_1136_, v_recursorMap_1137_, v_a_1111_, v_a_1112_);
if (lean_obj_tag(v___x_1139_) == 0)
{
lean_object* v_a_1140_; lean_object* v_fst_1141_; 
v_a_1140_ = lean_ctor_get(v___x_1139_, 0);
lean_inc(v_a_1140_);
lean_dec_ref_known(v___x_1139_, 1);
v_fst_1141_ = lean_ctor_get(v_a_1140_, 0);
if (lean_obj_tag(v_fst_1141_) == 0)
{
lean_object* v_snd_1142_; lean_object* v_a_1143_; 
lean_inc_ref(v_fst_1141_);
v_snd_1142_ = lean_ctor_get(v_a_1140_, 1);
lean_inc(v_snd_1142_);
lean_dec(v_a_1140_);
v_a_1143_ = lean_ctor_get(v_fst_1141_, 0);
lean_inc(v_a_1143_);
lean_dec_ref_known(v_fst_1141_, 1);
v_fst_1115_ = v_a_1143_;
v_snd_1116_ = v_snd_1142_;
goto v___jp_1114_;
}
else
{
lean_object* v_a_1144_; lean_object* v_snd_1145_; lean_object* v_snd_1146_; 
v_a_1144_ = lean_ctor_get(v_fst_1141_, 0);
lean_inc(v_a_1144_);
v_snd_1145_ = lean_ctor_get(v_a_1140_, 1);
lean_inc(v_snd_1145_);
lean_dec(v_a_1140_);
v_snd_1146_ = lean_ctor_get(v_a_1144_, 1);
lean_inc(v_snd_1146_);
lean_dec(v_a_1144_);
v_fst_1115_ = v_snd_1146_;
v_snd_1116_ = v_snd_1145_;
goto v___jp_1114_;
}
}
else
{
lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1154_; 
v_a_1147_ = lean_ctor_get(v___x_1139_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1139_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1149_ = v___x_1139_;
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_dec(v___x_1139_);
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
v___jp_1114_:
{
lean_object* v_visitedNames_1117_; lean_object* v_visitedLevels_1118_; lean_object* v_visitedExprs_1119_; lean_object* v_visitedConstants_1120_; lean_object* v_noMDataExprs_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1134_; 
v_visitedNames_1117_ = lean_ctor_get(v_snd_1116_, 0);
v_visitedLevels_1118_ = lean_ctor_get(v_snd_1116_, 1);
v_visitedExprs_1119_ = lean_ctor_get(v_snd_1116_, 2);
v_visitedConstants_1120_ = lean_ctor_get(v_snd_1116_, 3);
v_noMDataExprs_1121_ = lean_ctor_get(v_snd_1116_, 4);
v_isSharedCheck_1134_ = !lean_is_exclusive(v_snd_1116_);
if (v_isSharedCheck_1134_ == 0)
{
lean_object* v_unused_1135_; 
v_unused_1135_ = lean_ctor_get(v_snd_1116_, 5);
lean_dec(v_unused_1135_);
v___x_1123_ = v_snd_1116_;
v_isShared_1124_ = v_isSharedCheck_1134_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_noMDataExprs_1121_);
lean_inc(v_visitedConstants_1120_);
lean_inc(v_visitedExprs_1119_);
lean_inc(v_visitedLevels_1118_);
lean_inc(v_visitedNames_1117_);
lean_dec(v_snd_1116_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1134_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1125_; uint8_t v___x_1126_; uint8_t v___x_1127_; uint8_t v___x_1128_; lean_object* v___x_1130_; 
v___x_1125_ = lean_box(0);
v___x_1126_ = l_List_any___at___00LeanExport_initState_spec__0(v_cliOptions_1110_);
v___x_1127_ = l_List_any___at___00LeanExport_initState_spec__1(v_cliOptions_1110_);
v___x_1128_ = l_List_any___at___00LeanExport_initState_spec__2(v_cliOptions_1110_);
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 5, v_fst_1115_);
v___x_1130_ = v___x_1123_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_visitedNames_1117_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_visitedLevels_1118_);
lean_ctor_set(v_reuseFailAlloc_1133_, 2, v_visitedExprs_1119_);
lean_ctor_set(v_reuseFailAlloc_1133_, 3, v_visitedConstants_1120_);
lean_ctor_set(v_reuseFailAlloc_1133_, 4, v_noMDataExprs_1121_);
lean_ctor_set(v_reuseFailAlloc_1133_, 5, v_fst_1115_);
v___x_1130_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*6, v___x_1126_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*6 + 1, v___x_1127_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*6 + 2, v___x_1128_);
v___x_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1125_);
lean_ctor_set(v___x_1131_, 1, v___x_1130_);
v___x_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1132_, 0, v___x_1131_);
return v___x_1132_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_initState___boxed(lean_object* v_env_1155_, lean_object* v_cliOptions_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l_LeanExport_initState(v_env_1155_, v_cliOptions_1156_, v_a_1157_, v_a_1158_);
lean_dec_ref(v_a_1157_);
lean_dec(v_cliOptions_1156_);
lean_dec_ref(v_env_1155_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3(lean_object* v_val_1161_, lean_object* v_k_1162_, lean_object* v_t_1163_, lean_object* v_hl_1164_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00LeanExport_initState_spec__3___redArg(v_val_1161_, v_k_1162_, v_t_1163_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(lean_object* v_val_1166_, lean_object* v_as_1167_, lean_object* v_as_x27_1168_, lean_object* v_b_1169_, lean_object* v_a_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_){
_start:
{
lean_object* v___x_1174_; 
v___x_1174_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___redArg(v_val_1166_, v_as_x27_1168_, v_b_1169_, v___y_1172_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4___boxed(lean_object* v_val_1175_, lean_object* v_as_1176_, lean_object* v_as_x27_1177_, lean_object* v_b_1178_, lean_object* v_a_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v_res_1183_; 
v_res_1183_ = l_List_forIn_x27_loop___at___00LeanExport_initState_spec__4(v_val_1175_, v_as_1176_, v_as_x27_1177_, v_b_1178_, v_a_1179_, v___y_1180_, v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v_as_x27_1177_);
lean_dec(v_as_1176_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(lean_object* v_00_u03b1_1184_, lean_object* v_t_1185_, lean_object* v_f_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___redArg(v_t_1185_, v_f_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5___boxed(lean_object* v_00_u03b1_1192_, lean_object* v_t_1193_, lean_object* v_f_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5(v_00_u03b1_1192_, v_t_1193_, v_f_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
lean_dec_ref(v___y_1196_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(lean_object* v_00_u03b2_1200_, lean_object* v_map_1201_, lean_object* v_f_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___redArg(v_map_1201_, v_f_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1208_, lean_object* v_map_1209_, lean_object* v_f_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6(v_00_u03b2_1208_, v_map_1209_, v_f_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
lean_dec_ref(v___y_1212_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(lean_object* v_00_u03b1_1216_, lean_object* v_00_u03c3_1217_, lean_object* v_t_1218_, lean_object* v_f_1219_, lean_object* v_init_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___redArg(v_t_1218_, v_f_1219_, v_init_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6___boxed(lean_object* v_00_u03b1_1226_, lean_object* v_00_u03c3_1227_, lean_object* v_t_1228_, lean_object* v_f_1229_, lean_object* v_init_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6(v_00_u03b1_1226_, v_00_u03c3_1227_, v_t_1228_, v_f_1229_, v_init_1230_, v___y_1231_, v___y_1232_, v___y_1233_);
lean_dec_ref(v___y_1232_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(lean_object* v_map_1236_, lean_object* v_f_1237_, lean_object* v_init_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_){
_start:
{
lean_object* v___x_1243_; 
v___x_1243_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1237_, v_map_1236_, v_init_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg___boxed(lean_object* v_map_1244_, lean_object* v_f_1245_, lean_object* v_init_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___redArg(v_map_1244_, v_f_1245_, v_init_1246_, v___y_1247_, v___y_1248_, v___y_1249_);
lean_dec_ref(v___y_1248_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(lean_object* v_00_u03c3_1252_, lean_object* v_00_u03b2_1253_, lean_object* v_map_1254_, lean_object* v_f_1255_, lean_object* v_init_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_){
_start:
{
lean_object* v___x_1261_; 
v___x_1261_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1255_, v_map_1254_, v_init_1256_, v___y_1257_, v___y_1258_, v___y_1259_);
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8___boxed(lean_object* v_00_u03c3_1262_, lean_object* v_00_u03b2_1263_, lean_object* v_map_1264_, lean_object* v_f_1265_, lean_object* v_init_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8(v_00_u03c3_1262_, v_00_u03b2_1263_, v_map_1264_, v_f_1265_, v_init_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
lean_dec_ref(v___y_1268_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(lean_object* v_00_u03b1_1272_, lean_object* v_00_u03c3_1273_, lean_object* v_t_1274_, lean_object* v_f_1275_, lean_object* v_init_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v___x_1281_; 
v___x_1281_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___redArg(v_t_1274_, v_f_1275_, v_init_1276_, v___y_1277_, v___y_1278_, v___y_1279_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7___boxed(lean_object* v_00_u03b1_1282_, lean_object* v_00_u03c3_1283_, lean_object* v_t_1284_, lean_object* v_f_1285_, lean_object* v_init_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7(v_00_u03b1_1282_, v_00_u03c3_1283_, v_t_1284_, v_f_1285_, v_init_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
lean_dec_ref(v___y_1288_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(lean_object* v_00_u03c3_1292_, lean_object* v_00_u03b1_1293_, lean_object* v_00_u03b2_1294_, lean_object* v_f_1295_, lean_object* v_x_1296_, lean_object* v_x_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_){
_start:
{
lean_object* v___x_1302_; 
v___x_1302_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___redArg(v_f_1295_, v_x_1296_, v_x_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10___boxed(lean_object* v_00_u03c3_1303_, lean_object* v_00_u03b1_1304_, lean_object* v_00_u03b2_1305_, lean_object* v_f_1306_, lean_object* v_x_1307_, lean_object* v_x_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10(v_00_u03c3_1303_, v_00_u03b1_1304_, v_00_u03b2_1305_, v_f_1306_, v_x_1307_, v_x_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
lean_dec_ref(v___y_1310_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(lean_object* v_00_u03b1_1314_, lean_object* v_00_u03c3_1315_, lean_object* v_t_1316_, lean_object* v_f_1317_, lean_object* v_init_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___redArg(v_t_1316_, v_f_1317_, v_init_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1324_, lean_object* v_00_u03c3_1325_, lean_object* v_t_1326_, lean_object* v_f_1327_, lean_object* v_init_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_){
_start:
{
lean_object* v_res_1333_; 
v_res_1333_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9(v_00_u03b1_1324_, v_00_u03c3_1325_, v_t_1326_, v_f_1327_, v_init_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
lean_dec_ref(v___y_1330_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(lean_object* v_00_u03b1_1334_, lean_object* v_00_u03c3_1335_, lean_object* v_f_1336_, lean_object* v_as_1337_, size_t v_i_1338_, size_t v_stop_1339_, lean_object* v_b_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
lean_object* v___x_1345_; 
v___x_1345_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___redArg(v_f_1336_, v_as_1337_, v_i_1338_, v_stop_1339_, v_b_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1346_, lean_object* v_00_u03c3_1347_, lean_object* v_f_1348_, lean_object* v_as_1349_, lean_object* v_i_1350_, lean_object* v_stop_1351_, lean_object* v_b_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
size_t v_i_boxed_1357_; size_t v_stop_boxed_1358_; lean_object* v_res_1359_; 
v_i_boxed_1357_ = lean_unbox_usize(v_i_1350_);
lean_dec(v_i_1350_);
v_stop_boxed_1358_ = lean_unbox_usize(v_stop_1351_);
lean_dec(v_stop_1351_);
v_res_1359_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__10(v_00_u03b1_1346_, v_00_u03c3_1347_, v_f_1348_, v_as_1349_, v_i_boxed_1357_, v_stop_boxed_1358_, v_b_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec_ref(v_as_1349_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(lean_object* v_00_u03b1_1360_, lean_object* v_00_u03b2_1361_, lean_object* v_00_u03c3_1362_, lean_object* v_f_1363_, lean_object* v_as_1364_, size_t v_i_1365_, size_t v_stop_1366_, lean_object* v_b_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___redArg(v_f_1363_, v_as_1364_, v_i_1365_, v_stop_1366_, v_b_1367_, v___y_1368_, v___y_1369_, v___y_1370_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13___boxed(lean_object* v_00_u03b1_1373_, lean_object* v_00_u03b2_1374_, lean_object* v_00_u03c3_1375_, lean_object* v_f_1376_, lean_object* v_as_1377_, lean_object* v_i_1378_, lean_object* v_stop_1379_, lean_object* v_b_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
size_t v_i_boxed_1385_; size_t v_stop_boxed_1386_; lean_object* v_res_1387_; 
v_i_boxed_1385_ = lean_unbox_usize(v_i_1378_);
lean_dec(v_i_1378_);
v_stop_boxed_1386_ = lean_unbox_usize(v_stop_1379_);
lean_dec(v_stop_1379_);
v_res_1387_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__13(v_00_u03b1_1373_, v_00_u03b2_1374_, v_00_u03c3_1375_, v_f_1376_, v_as_1377_, v_i_boxed_1385_, v_stop_boxed_1386_, v_b_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec_ref(v_as_1377_);
return v_res_1387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(lean_object* v_00_u03c3_1388_, lean_object* v_00_u03b1_1389_, lean_object* v_00_u03b2_1390_, lean_object* v_f_1391_, lean_object* v_keys_1392_, lean_object* v_vals_1393_, lean_object* v_heq_1394_, lean_object* v_i_1395_, lean_object* v_acc_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
lean_object* v___x_1401_; 
v___x_1401_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___redArg(v_f_1391_, v_keys_1392_, v_vals_1393_, v_i_1395_, v_acc_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
return v___x_1401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14___boxed(lean_object* v_00_u03c3_1402_, lean_object* v_00_u03b1_1403_, lean_object* v_00_u03b2_1404_, lean_object* v_f_1405_, lean_object* v_keys_1406_, lean_object* v_vals_1407_, lean_object* v_heq_1408_, lean_object* v_i_1409_, lean_object* v_acc_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_){
_start:
{
lean_object* v_res_1415_; 
v_res_1415_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__6_spec__8_spec__10_spec__14(v_00_u03c3_1402_, v_00_u03b1_1403_, v_00_u03b2_1404_, v_f_1405_, v_keys_1406_, v_vals_1407_, v_heq_1408_, v_i_1409_, v_acc_1410_, v___y_1411_, v___y_1412_, v___y_1413_);
lean_dec_ref(v___y_1412_);
lean_dec_ref(v_vals_1407_);
lean_dec_ref(v_keys_1406_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_1416_, lean_object* v_00_u03c3_1417_, lean_object* v_f_1418_, lean_object* v_as_1419_, size_t v_i_1420_, size_t v_stop_1421_, lean_object* v_b_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_){
_start:
{
lean_object* v___x_1427_; 
v___x_1427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___redArg(v_f_1418_, v_as_1419_, v_i_1420_, v_stop_1421_, v_b_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_1428_, lean_object* v_00_u03c3_1429_, lean_object* v_f_1430_, lean_object* v_as_1431_, lean_object* v_i_1432_, lean_object* v_stop_1433_, lean_object* v_b_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
size_t v_i_boxed_1439_; size_t v_stop_boxed_1440_; lean_object* v_res_1441_; 
v_i_boxed_1439_ = lean_unbox_usize(v_i_1432_);
lean_dec(v_i_1432_);
v_stop_boxed_1440_ = lean_unbox_usize(v_stop_1433_);
lean_dec(v_stop_1433_);
v_res_1441_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_forM___at___00Lean_ConstMap_forM___at___00LeanExport_initState_spec__5_spec__5_spec__6_spec__7_spec__9_spec__11(v_00_u03b1_1428_, v_00_u03c3_1429_, v_f_1430_, v_as_1431_, v_i_boxed_1439_, v_stop_boxed_1440_, v_b_1434_, v___y_1435_, v___y_1436_, v___y_1437_);
lean_dec_ref(v___y_1436_);
lean_dec_ref(v_as_1431_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(lean_object* v_inst_1442_, lean_object* v_inst_1443_, lean_object* v_x_1444_, lean_object* v_getM_1445_, lean_object* v_setM_1446_, lean_object* v_rec_1447_, lean_object* v_write_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
lean_inc_ref(v_getM_1445_);
lean_inc_ref(v_a_1450_);
v___x_1452_ = lean_apply_1(v_getM_1445_, v_a_1450_);
lean_inc(v_x_1444_);
lean_inc_ref(v_inst_1442_);
lean_inc_ref(v_inst_1443_);
v___x_1453_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1443_, v_inst_1442_, v___x_1452_, v_x_1444_);
lean_dec_ref(v___x_1452_);
if (lean_obj_tag(v___x_1453_) == 1)
{
lean_object* v_val_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1462_; 
lean_dec_ref(v_write_1448_);
lean_dec_ref(v_rec_1447_);
lean_dec_ref(v_setM_1446_);
lean_dec_ref(v_getM_1445_);
lean_dec(v_x_1444_);
lean_dec_ref(v_inst_1443_);
lean_dec_ref(v_inst_1442_);
v_val_1454_ = lean_ctor_get(v___x_1453_, 0);
v_isSharedCheck_1462_ = !lean_is_exclusive(v___x_1453_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1456_ = v___x_1453_;
v_isShared_1457_ = v_isSharedCheck_1462_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_val_1454_);
lean_dec(v___x_1453_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1462_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
lean_object* v___x_1458_; lean_object* v___x_1460_; 
v___x_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1458_, 0, v_val_1454_);
lean_ctor_set(v___x_1458_, 1, v_a_1450_);
if (v_isShared_1457_ == 0)
{
lean_ctor_set_tag(v___x_1456_, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1458_);
v___x_1460_ = v___x_1456_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1458_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
else
{
lean_object* v___x_1463_; 
lean_dec(v___x_1453_);
lean_inc_ref(v_a_1449_);
v___x_1463_ = lean_apply_3(v_rec_1447_, v_a_1449_, v_a_1450_, lean_box(0));
if (lean_obj_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1504_; 
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1504_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1504_ == 0)
{
v___x_1466_ = v___x_1463_;
v_isShared_1467_ = v_isSharedCheck_1504_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1504_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v_fst_1468_; lean_object* v_snd_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1503_; 
v_fst_1468_ = lean_ctor_get(v_a_1464_, 0);
v_snd_1469_ = lean_ctor_get(v_a_1464_, 1);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_a_1464_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1471_ = v_a_1464_;
v_isShared_1472_ = v_isSharedCheck_1503_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_snd_1469_);
lean_inc(v_fst_1468_);
lean_dec(v_a_1464_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1503_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1473_; lean_object* v_size_1474_; lean_object* v_snd_1476_; lean_object* v_out_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; uint8_t v___x_1493_; 
lean_inc_ref(v_getM_1445_);
lean_inc(v_snd_1469_);
v___x_1473_ = lean_apply_1(v_getM_1445_, v_snd_1469_);
v_size_1474_ = lean_ctor_get(v___x_1473_, 0);
lean_inc_n(v_size_1474_, 2);
lean_dec_ref(v___x_1473_);
v_out_1486_ = lean_ctor_get(v_a_1449_, 1);
v___x_1487_ = lean_st_ref_take(v_out_1486_);
v___x_1488_ = lean_apply_3(v_write_1448_, v_size_1474_, v_fst_1468_, v___x_1487_);
v___x_1489_ = lean_st_ref_put(v_out_1486_, v___x_1488_);
v___x_1490_ = lean_st_ref_get(v_out_1486_);
v___x_1491_ = lean_unsigned_to_nat(1048576u);
v___x_1492_ = lean_byte_array_size(v___x_1490_);
lean_dec(v___x_1490_);
v___x_1493_ = lean_nat_dec_le(v___x_1491_, v___x_1492_);
if (v___x_1493_ == 0)
{
v_snd_1476_ = v_snd_1469_;
goto v___jp_1475_;
}
else
{
lean_object* v___x_1494_; 
v___x_1494_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1486_);
if (lean_obj_tag(v___x_1494_) == 0)
{
lean_dec_ref_known(v___x_1494_, 1);
v_snd_1476_ = v_snd_1469_;
goto v___jp_1475_;
}
else
{
lean_object* v_a_1495_; lean_object* v___x_1497_; uint8_t v_isShared_1498_; uint8_t v_isSharedCheck_1502_; 
lean_dec(v_size_1474_);
lean_del_object(v___x_1471_);
lean_dec(v_snd_1469_);
lean_del_object(v___x_1466_);
lean_dec_ref(v_setM_1446_);
lean_dec_ref(v_getM_1445_);
lean_dec(v_x_1444_);
lean_dec_ref(v_inst_1443_);
lean_dec_ref(v_inst_1442_);
v_a_1495_ = lean_ctor_get(v___x_1494_, 0);
v_isSharedCheck_1502_ = !lean_is_exclusive(v___x_1494_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1497_ = v___x_1494_;
v_isShared_1498_ = v_isSharedCheck_1502_;
goto v_resetjp_1496_;
}
else
{
lean_inc(v_a_1495_);
lean_dec(v___x_1494_);
v___x_1497_ = lean_box(0);
v_isShared_1498_ = v_isSharedCheck_1502_;
goto v_resetjp_1496_;
}
v_resetjp_1496_:
{
lean_object* v___x_1500_; 
if (v_isShared_1498_ == 0)
{
v___x_1500_ = v___x_1497_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v_a_1495_);
v___x_1500_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
return v___x_1500_;
}
}
}
}
v___jp_1475_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1481_; 
lean_inc_ref(v_snd_1476_);
v___x_1477_ = lean_apply_1(v_getM_1445_, v_snd_1476_);
lean_inc(v_size_1474_);
v___x_1478_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1443_, v_inst_1442_, v___x_1477_, v_x_1444_, v_size_1474_);
v___x_1479_ = lean_apply_2(v_setM_1446_, v_snd_1476_, v___x_1478_);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 1, v___x_1479_);
lean_ctor_set(v___x_1471_, 0, v_size_1474_);
v___x_1481_ = v___x_1471_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_size_1474_);
lean_ctor_set(v_reuseFailAlloc_1485_, 1, v___x_1479_);
v___x_1481_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
lean_object* v___x_1483_; 
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 0, v___x_1481_);
v___x_1483_ = v___x_1466_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v___x_1481_);
v___x_1483_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
return v___x_1483_;
}
}
}
}
}
}
else
{
lean_object* v_a_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1512_; 
lean_dec_ref(v_write_1448_);
lean_dec_ref(v_setM_1446_);
lean_dec_ref(v_getM_1445_);
lean_dec(v_x_1444_);
lean_dec_ref(v_inst_1443_);
lean_dec_ref(v_inst_1442_);
v_a_1505_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1512_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1507_ = v___x_1463_;
v_isShared_1508_ = v_isSharedCheck_1512_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_a_1505_);
lean_dec(v___x_1463_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1512_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v___x_1510_; 
if (v_isShared_1508_ == 0)
{
v___x_1510_ = v___x_1507_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v_a_1505_);
v___x_1510_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
return v___x_1510_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg___boxed(lean_object* v_inst_1513_, lean_object* v_inst_1514_, lean_object* v_x_1515_, lean_object* v_getM_1516_, lean_object* v_setM_1517_, lean_object* v_rec_1518_, lean_object* v_write_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l___private_LeanExport_Basic_0__LeanExport_getIdx___redArg(v_inst_1513_, v_inst_1514_, v_x_1515_, v_getM_1516_, v_setM_1517_, v_rec_1518_, v_write_1519_, v_a_1520_, v_a_1521_);
lean_dec_ref(v_a_1520_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx(lean_object* v_00_u03b1_1524_, lean_object* v_00_u03c3_1525_, lean_object* v_inst_1526_, lean_object* v_inst_1527_, lean_object* v_x_1528_, lean_object* v_getM_1529_, lean_object* v_setM_1530_, lean_object* v_rec_1531_, lean_object* v_write_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_inc_ref(v_getM_1529_);
lean_inc_ref(v_a_1534_);
v___x_1536_ = lean_apply_1(v_getM_1529_, v_a_1534_);
lean_inc(v_x_1528_);
lean_inc_ref(v_inst_1526_);
lean_inc_ref(v_inst_1527_);
v___x_1537_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1527_, v_inst_1526_, v___x_1536_, v_x_1528_);
lean_dec_ref(v___x_1536_);
if (lean_obj_tag(v___x_1537_) == 1)
{
lean_object* v_val_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1546_; 
lean_dec_ref(v_write_1532_);
lean_dec_ref(v_rec_1531_);
lean_dec_ref(v_setM_1530_);
lean_dec_ref(v_getM_1529_);
lean_dec(v_x_1528_);
lean_dec_ref(v_inst_1527_);
lean_dec_ref(v_inst_1526_);
v_val_1538_ = lean_ctor_get(v___x_1537_, 0);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1537_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1540_ = v___x_1537_;
v_isShared_1541_ = v_isSharedCheck_1546_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_val_1538_);
lean_dec(v___x_1537_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1546_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1542_; lean_object* v___x_1544_; 
v___x_1542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1542_, 0, v_val_1538_);
lean_ctor_set(v___x_1542_, 1, v_a_1534_);
if (v_isShared_1541_ == 0)
{
lean_ctor_set_tag(v___x_1540_, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1542_);
v___x_1544_ = v___x_1540_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1542_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
else
{
lean_object* v___x_1547_; 
lean_dec(v___x_1537_);
lean_inc_ref(v_a_1533_);
v___x_1547_ = lean_apply_3(v_rec_1531_, v_a_1533_, v_a_1534_, lean_box(0));
if (lean_obj_tag(v___x_1547_) == 0)
{
lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1588_; 
v_a_1548_ = lean_ctor_get(v___x_1547_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1547_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1550_ = v___x_1547_;
v_isShared_1551_ = v_isSharedCheck_1588_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_dec(v___x_1547_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1588_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v_fst_1552_; lean_object* v_snd_1553_; lean_object* v___x_1555_; uint8_t v_isShared_1556_; uint8_t v_isSharedCheck_1587_; 
v_fst_1552_ = lean_ctor_get(v_a_1548_, 0);
v_snd_1553_ = lean_ctor_get(v_a_1548_, 1);
v_isSharedCheck_1587_ = !lean_is_exclusive(v_a_1548_);
if (v_isSharedCheck_1587_ == 0)
{
v___x_1555_ = v_a_1548_;
v_isShared_1556_ = v_isSharedCheck_1587_;
goto v_resetjp_1554_;
}
else
{
lean_inc(v_snd_1553_);
lean_inc(v_fst_1552_);
lean_dec(v_a_1548_);
v___x_1555_ = lean_box(0);
v_isShared_1556_ = v_isSharedCheck_1587_;
goto v_resetjp_1554_;
}
v_resetjp_1554_:
{
lean_object* v___x_1557_; lean_object* v_size_1558_; lean_object* v_snd_1560_; lean_object* v_out_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; uint8_t v___x_1577_; 
lean_inc_ref(v_getM_1529_);
lean_inc(v_snd_1553_);
v___x_1557_ = lean_apply_1(v_getM_1529_, v_snd_1553_);
v_size_1558_ = lean_ctor_get(v___x_1557_, 0);
lean_inc_n(v_size_1558_, 2);
lean_dec_ref(v___x_1557_);
v_out_1570_ = lean_ctor_get(v_a_1533_, 1);
v___x_1571_ = lean_st_ref_take(v_out_1570_);
v___x_1572_ = lean_apply_3(v_write_1532_, v_size_1558_, v_fst_1552_, v___x_1571_);
v___x_1573_ = lean_st_ref_put(v_out_1570_, v___x_1572_);
v___x_1574_ = lean_st_ref_get(v_out_1570_);
v___x_1575_ = lean_unsigned_to_nat(1048576u);
v___x_1576_ = lean_byte_array_size(v___x_1574_);
lean_dec(v___x_1574_);
v___x_1577_ = lean_nat_dec_le(v___x_1575_, v___x_1576_);
if (v___x_1577_ == 0)
{
v_snd_1560_ = v_snd_1553_;
goto v___jp_1559_;
}
else
{
lean_object* v___x_1578_; 
v___x_1578_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1570_);
if (lean_obj_tag(v___x_1578_) == 0)
{
lean_dec_ref_known(v___x_1578_, 1);
v_snd_1560_ = v_snd_1553_;
goto v___jp_1559_;
}
else
{
lean_object* v_a_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1586_; 
lean_dec(v_size_1558_);
lean_del_object(v___x_1555_);
lean_dec(v_snd_1553_);
lean_del_object(v___x_1550_);
lean_dec_ref(v_setM_1530_);
lean_dec_ref(v_getM_1529_);
lean_dec(v_x_1528_);
lean_dec_ref(v_inst_1527_);
lean_dec_ref(v_inst_1526_);
v_a_1579_ = lean_ctor_get(v___x_1578_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1578_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1581_ = v___x_1578_;
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_a_1579_);
lean_dec(v___x_1578_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1584_; 
if (v_isShared_1582_ == 0)
{
v___x_1584_ = v___x_1581_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_a_1579_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
}
v___jp_1559_:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1565_; 
lean_inc_ref(v_snd_1560_);
v___x_1561_ = lean_apply_1(v_getM_1529_, v_snd_1560_);
lean_inc(v_size_1558_);
v___x_1562_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1527_, v_inst_1526_, v___x_1561_, v_x_1528_, v_size_1558_);
v___x_1563_ = lean_apply_2(v_setM_1530_, v_snd_1560_, v___x_1562_);
if (v_isShared_1556_ == 0)
{
lean_ctor_set(v___x_1555_, 1, v___x_1563_);
lean_ctor_set(v___x_1555_, 0, v_size_1558_);
v___x_1565_ = v___x_1555_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v_size_1558_);
lean_ctor_set(v_reuseFailAlloc_1569_, 1, v___x_1563_);
v___x_1565_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
lean_object* v___x_1567_; 
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 0, v___x_1565_);
v___x_1567_ = v___x_1550_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v___x_1565_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
}
}
}
}
else
{
lean_object* v_a_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1596_; 
lean_dec_ref(v_write_1532_);
lean_dec_ref(v_setM_1530_);
lean_dec_ref(v_getM_1529_);
lean_dec(v_x_1528_);
lean_dec_ref(v_inst_1527_);
lean_dec_ref(v_inst_1526_);
v_a_1589_ = lean_ctor_get(v___x_1547_, 0);
v_isSharedCheck_1596_ = !lean_is_exclusive(v___x_1547_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1591_ = v___x_1547_;
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_a_1589_);
lean_dec(v___x_1547_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
if (v_isShared_1592_ == 0)
{
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_a_1589_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_getIdx___boxed(lean_object* v_00_u03b1_1597_, lean_object* v_00_u03c3_1598_, lean_object* v_inst_1599_, lean_object* v_inst_1600_, lean_object* v_x_1601_, lean_object* v_getM_1602_, lean_object* v_setM_1603_, lean_object* v_rec_1604_, lean_object* v_write_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l___private_LeanExport_Basic_0__LeanExport_getIdx(v_00_u03b1_1597_, v_00_u03c3_1598_, v_inst_1599_, v_inst_1600_, v_x_1601_, v_getM_1602_, v_setM_1603_, v_rec_1604_, v_write_1605_, v_a_1606_, v_a_1607_);
lean_dec_ref(v_a_1606_);
return v_res_1609_;
}
}
static lean_object* _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_instMonadEIO___redArg();
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(lean_object* v_msg_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_){
_start:
{
lean_object* v___x_1615_; lean_object* v___f_1616_; lean_object* v___f_1617_; lean_object* v___f_1618_; lean_object* v___f_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___f_1628_; lean_object* v___x_1169__overap_1629_; lean_object* v___x_1630_; 
v___x_1615_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1616_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1616_, 0, v___x_1615_);
v___f_1617_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1617_, 0, v___x_1615_);
v___f_1618_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1618_, 0, v___x_1615_);
v___f_1619_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1619_, 0, v___x_1615_);
v___x_1620_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1620_, 0, lean_box(0));
lean_closure_set(v___x_1620_, 1, lean_box(0));
lean_closure_set(v___x_1620_, 2, v___x_1615_);
v___x_1621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1620_);
lean_ctor_set(v___x_1621_, 1, v___f_1616_);
v___x_1622_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1622_, 0, lean_box(0));
lean_closure_set(v___x_1622_, 1, lean_box(0));
lean_closure_set(v___x_1622_, 2, v___x_1615_);
v___x_1623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1621_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
lean_ctor_set(v___x_1623_, 2, v___f_1617_);
lean_ctor_set(v___x_1623_, 3, v___f_1618_);
lean_ctor_set(v___x_1623_, 4, v___f_1619_);
v___x_1624_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1624_, 0, lean_box(0));
lean_closure_set(v___x_1624_, 1, lean_box(0));
lean_closure_set(v___x_1624_, 2, v___x_1615_);
v___x_1625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1623_);
lean_ctor_set(v___x_1625_, 1, v___x_1624_);
v___x_1626_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedNameRec));
v___x_1627_ = l_instInhabitedOfMonad___redArg(v___x_1625_, v___x_1626_);
v___f_1628_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1628_, 0, v___x_1627_);
v___x_1169__overap_1629_ = lean_panic_fn_borrowed(v___f_1628_, v_msg_1611_);
lean_dec_ref(v___f_1628_);
lean_inc_ref(v___y_1612_);
v___x_1630_ = lean_apply_3(v___x_1169__overap_1629_, v___y_1612_, v___y_1613_, lean_box(0));
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___boxed(lean_object* v_msg_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v_msg_1631_, v___y_1632_, v___y_1633_);
lean_dec_ref(v___y_1632_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(lean_object* v_a_1636_, lean_object* v_x_1637_){
_start:
{
if (lean_obj_tag(v_x_1637_) == 0)
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_box(0);
return v___x_1638_;
}
else
{
lean_object* v_key_1639_; lean_object* v_value_1640_; lean_object* v_tail_1641_; uint8_t v___x_1642_; 
v_key_1639_ = lean_ctor_get(v_x_1637_, 0);
v_value_1640_ = lean_ctor_get(v_x_1637_, 1);
v_tail_1641_ = lean_ctor_get(v_x_1637_, 2);
v___x_1642_ = lean_name_eq(v_key_1639_, v_a_1636_);
if (v___x_1642_ == 0)
{
v_x_1637_ = v_tail_1641_;
goto _start;
}
else
{
lean_object* v___x_1644_; 
lean_inc(v_value_1640_);
v___x_1644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1644_, 0, v_value_1640_);
return v___x_1644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg___boxed(lean_object* v_a_1645_, lean_object* v_x_1646_){
_start:
{
lean_object* v_res_1647_; 
v_res_1647_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1645_, v_x_1646_);
lean_dec(v_x_1646_);
lean_dec(v_a_1645_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(lean_object* v_m_1648_, lean_object* v_a_1649_){
_start:
{
lean_object* v_buckets_1650_; lean_object* v___x_1651_; uint64_t v___y_1653_; 
v_buckets_1650_ = lean_ctor_get(v_m_1648_, 1);
v___x_1651_ = lean_array_get_size(v_buckets_1650_);
if (lean_obj_tag(v_a_1649_) == 0)
{
uint64_t v___x_1667_; 
v___x_1667_ = 1723ULL;
v___y_1653_ = v___x_1667_;
goto v___jp_1652_;
}
else
{
uint64_t v_hash_1668_; 
v_hash_1668_ = lean_ctor_get_uint64(v_a_1649_, sizeof(void*)*2);
v___y_1653_ = v_hash_1668_;
goto v___jp_1652_;
}
v___jp_1652_:
{
uint64_t v___x_1654_; uint64_t v___x_1655_; uint64_t v_fold_1656_; uint64_t v___x_1657_; uint64_t v___x_1658_; uint64_t v___x_1659_; size_t v___x_1660_; size_t v___x_1661_; size_t v___x_1662_; size_t v___x_1663_; size_t v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1654_ = 32ULL;
v___x_1655_ = lean_uint64_shift_right(v___y_1653_, v___x_1654_);
v_fold_1656_ = lean_uint64_xor(v___y_1653_, v___x_1655_);
v___x_1657_ = 16ULL;
v___x_1658_ = lean_uint64_shift_right(v_fold_1656_, v___x_1657_);
v___x_1659_ = lean_uint64_xor(v_fold_1656_, v___x_1658_);
v___x_1660_ = lean_uint64_to_usize(v___x_1659_);
v___x_1661_ = lean_usize_of_nat(v___x_1651_);
v___x_1662_ = ((size_t)1ULL);
v___x_1663_ = lean_usize_sub(v___x_1661_, v___x_1662_);
v___x_1664_ = lean_usize_land(v___x_1660_, v___x_1663_);
v___x_1665_ = lean_array_uget_borrowed(v_buckets_1650_, v___x_1664_);
v___x_1666_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1649_, v___x_1665_);
return v___x_1666_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg___boxed(lean_object* v_m_1669_, lean_object* v_a_1670_){
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1669_, v_a_1670_);
lean_dec(v_a_1670_);
lean_dec_ref(v_m_1669_);
return v_res_1671_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3(void){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1675_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1676_ = lean_unsigned_to_nat(18u);
v___x_1677_ = lean_unsigned_to_nat(143u);
v___x_1678_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__1));
v___x_1679_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1680_ = l_mkPanicMessageWithDecl(v___x_1679_, v___x_1678_, v___x_1677_, v___x_1676_, v___x_1675_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName(lean_object* v_n_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_){
_start:
{
lean_object* v___y_1686_; lean_object* v_visitedNames_1687_; lean_object* v_visitedLevels_1688_; lean_object* v_visitedExprs_1689_; lean_object* v_visitedConstants_1690_; lean_object* v_noMDataExprs_1691_; uint8_t v_exportMData_1692_; uint8_t v_exportUnsafe_1693_; uint8_t v_ignoreMissing_1694_; lean_object* v_recursorMap_1695_; lean_object* v_fst_1701_; lean_object* v_snd_1702_; lean_object* v_visitedNames_1730_; lean_object* v___x_1731_; 
v_visitedNames_1730_ = lean_ctor_get(v_a_1683_, 0);
v___x_1731_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_visitedNames_1730_, v_n_1681_);
if (lean_obj_tag(v___x_1731_) == 1)
{
lean_object* v_val_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1740_; 
lean_dec(v_n_1681_);
v_val_1732_ = lean_ctor_get(v___x_1731_, 0);
v_isSharedCheck_1740_ = !lean_is_exclusive(v___x_1731_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1734_ = v___x_1731_;
v_isShared_1735_ = v_isSharedCheck_1740_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_val_1732_);
lean_dec(v___x_1731_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1740_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v___x_1736_; lean_object* v___x_1738_; 
v___x_1736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1736_, 0, v_val_1732_);
lean_ctor_set(v___x_1736_, 1, v_a_1683_);
if (v_isShared_1735_ == 0)
{
lean_ctor_set_tag(v___x_1734_, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1736_);
v___x_1738_ = v___x_1734_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v___x_1736_);
v___x_1738_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
return v___x_1738_;
}
}
}
else
{
lean_dec(v___x_1731_);
switch(lean_obj_tag(v_n_1681_))
{
case 0:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1741_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3, &l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__3);
v___x_1742_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1(v___x_1741_, v_a_1682_, v_a_1683_);
if (lean_obj_tag(v___x_1742_) == 0)
{
lean_object* v_a_1743_; lean_object* v_fst_1744_; lean_object* v_snd_1745_; 
v_a_1743_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_a_1743_);
lean_dec_ref_known(v___x_1742_, 1);
v_fst_1744_ = lean_ctor_get(v_a_1743_, 0);
lean_inc(v_fst_1744_);
v_snd_1745_ = lean_ctor_get(v_a_1743_, 1);
lean_inc(v_snd_1745_);
lean_dec(v_a_1743_);
v_fst_1701_ = v_fst_1744_;
v_snd_1702_ = v_snd_1745_;
goto v___jp_1700_;
}
else
{
lean_object* v_a_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1753_; 
v_a_1746_ = lean_ctor_get(v___x_1742_, 0);
v_isSharedCheck_1753_ = !lean_is_exclusive(v___x_1742_);
if (v_isSharedCheck_1753_ == 0)
{
v___x_1748_ = v___x_1742_;
v_isShared_1749_ = v_isSharedCheck_1753_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_a_1746_);
lean_dec(v___x_1742_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1753_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v___x_1751_; 
if (v_isShared_1749_ == 0)
{
v___x_1751_ = v___x_1748_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v_a_1746_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
return v___x_1751_;
}
}
}
}
case 1:
{
lean_object* v_pre_1754_; lean_object* v_str_1755_; lean_object* v___x_1756_; 
v_pre_1754_ = lean_ctor_get(v_n_1681_, 0);
v_str_1755_ = lean_ctor_get(v_n_1681_, 1);
lean_inc(v_pre_1754_);
v___x_1756_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1754_, v_a_1682_, v_a_1683_);
if (lean_obj_tag(v___x_1756_) == 0)
{
lean_object* v_a_1757_; lean_object* v_fst_1758_; lean_object* v_snd_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1766_; 
v_a_1757_ = lean_ctor_get(v___x_1756_, 0);
lean_inc(v_a_1757_);
lean_dec_ref_known(v___x_1756_, 1);
v_fst_1758_ = lean_ctor_get(v_a_1757_, 0);
v_snd_1759_ = lean_ctor_get(v_a_1757_, 1);
v_isSharedCheck_1766_ = !lean_is_exclusive(v_a_1757_);
if (v_isSharedCheck_1766_ == 0)
{
v___x_1761_ = v_a_1757_;
v_isShared_1762_ = v_isSharedCheck_1766_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_snd_1759_);
lean_inc(v_fst_1758_);
lean_dec(v_a_1757_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1766_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v___x_1764_; 
lean_inc_ref(v_str_1755_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 1, v_str_1755_);
v___x_1764_ = v___x_1761_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v_fst_1758_);
lean_ctor_set(v_reuseFailAlloc_1765_, 1, v_str_1755_);
v___x_1764_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
v_fst_1701_ = v___x_1764_;
v_snd_1702_ = v_snd_1759_;
goto v___jp_1700_;
}
}
}
else
{
lean_dec_ref_known(v_n_1681_, 2);
return v___x_1756_;
}
}
default: 
{
lean_object* v_pre_1767_; lean_object* v_i_1768_; lean_object* v___x_1769_; 
v_pre_1767_ = lean_ctor_get(v_n_1681_, 0);
v_i_1768_ = lean_ctor_get(v_n_1681_, 1);
lean_inc(v_pre_1767_);
v___x_1769_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_pre_1767_, v_a_1682_, v_a_1683_);
if (lean_obj_tag(v___x_1769_) == 0)
{
lean_object* v_a_1770_; lean_object* v_fst_1771_; lean_object* v_snd_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1779_; 
v_a_1770_ = lean_ctor_get(v___x_1769_, 0);
lean_inc(v_a_1770_);
lean_dec_ref_known(v___x_1769_, 1);
v_fst_1771_ = lean_ctor_get(v_a_1770_, 0);
v_snd_1772_ = lean_ctor_get(v_a_1770_, 1);
v_isSharedCheck_1779_ = !lean_is_exclusive(v_a_1770_);
if (v_isSharedCheck_1779_ == 0)
{
v___x_1774_ = v_a_1770_;
v_isShared_1775_ = v_isSharedCheck_1779_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_snd_1772_);
lean_inc(v_fst_1771_);
lean_dec(v_a_1770_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1779_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v___x_1777_; 
lean_inc(v_i_1768_);
if (v_isShared_1775_ == 0)
{
lean_ctor_set_tag(v___x_1774_, 1);
lean_ctor_set(v___x_1774_, 1, v_i_1768_);
v___x_1777_ = v___x_1774_;
goto v_reusejp_1776_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v_fst_1771_);
lean_ctor_set(v_reuseFailAlloc_1778_, 1, v_i_1768_);
v___x_1777_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1776_;
}
v_reusejp_1776_:
{
v_fst_1701_ = v___x_1777_;
v_snd_1702_ = v_snd_1772_;
goto v___jp_1700_;
}
}
}
else
{
lean_dec_ref_known(v_n_1681_, 2);
return v___x_1769_;
}
}
}
}
v___jp_1685_:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
lean_inc(v___y_1686_);
v___x_1696_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__0___redArg(v_visitedNames_1687_, v_n_1681_, v___y_1686_);
v___x_1697_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1697_, 0, v___x_1696_);
lean_ctor_set(v___x_1697_, 1, v_visitedLevels_1688_);
lean_ctor_set(v___x_1697_, 2, v_visitedExprs_1689_);
lean_ctor_set(v___x_1697_, 3, v_visitedConstants_1690_);
lean_ctor_set(v___x_1697_, 4, v_noMDataExprs_1691_);
lean_ctor_set(v___x_1697_, 5, v_recursorMap_1695_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*6, v_exportMData_1692_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*6 + 1, v_exportUnsafe_1693_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*6 + 2, v_ignoreMissing_1694_);
v___x_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1698_, 0, v___y_1686_);
lean_ctor_set(v___x_1698_, 1, v___x_1697_);
v___x_1699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1699_, 0, v___x_1698_);
return v___x_1699_;
}
v___jp_1700_:
{
lean_object* v_visitedNames_1703_; lean_object* v_visitedLevels_1704_; lean_object* v_visitedExprs_1705_; lean_object* v_visitedConstants_1706_; lean_object* v_noMDataExprs_1707_; uint8_t v_exportMData_1708_; uint8_t v_exportUnsafe_1709_; uint8_t v_ignoreMissing_1710_; lean_object* v_recursorMap_1711_; lean_object* v_size_1712_; lean_object* v_out_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v_visitedNames_1703_ = lean_ctor_get(v_snd_1702_, 0);
lean_inc_ref(v_visitedNames_1703_);
v_visitedLevels_1704_ = lean_ctor_get(v_snd_1702_, 1);
lean_inc_ref(v_visitedLevels_1704_);
v_visitedExprs_1705_ = lean_ctor_get(v_snd_1702_, 2);
lean_inc_ref(v_visitedExprs_1705_);
v_visitedConstants_1706_ = lean_ctor_get(v_snd_1702_, 3);
lean_inc_ref(v_visitedConstants_1706_);
v_noMDataExprs_1707_ = lean_ctor_get(v_snd_1702_, 4);
lean_inc_ref(v_noMDataExprs_1707_);
v_exportMData_1708_ = lean_ctor_get_uint8(v_snd_1702_, sizeof(void*)*6);
v_exportUnsafe_1709_ = lean_ctor_get_uint8(v_snd_1702_, sizeof(void*)*6 + 1);
v_ignoreMissing_1710_ = lean_ctor_get_uint8(v_snd_1702_, sizeof(void*)*6 + 2);
v_recursorMap_1711_ = lean_ctor_get(v_snd_1702_, 5);
lean_inc(v_recursorMap_1711_);
lean_dec_ref(v_snd_1702_);
v_size_1712_ = lean_ctor_get(v_visitedNames_1703_, 0);
lean_inc(v_size_1712_);
v_out_1713_ = lean_ctor_get(v_a_1682_, 1);
v___x_1714_ = lean_st_ref_take(v_out_1713_);
v___x_1715_ = l_LeanExport_Scan_writeNameLine(v_size_1712_, v_fst_1701_, v___x_1714_);
lean_dec_ref(v_fst_1701_);
v___x_1716_ = lean_st_ref_put(v_out_1713_, v___x_1715_);
v___x_1717_ = lean_st_ref_get(v_out_1713_);
v___x_1718_ = lean_unsigned_to_nat(1048576u);
v___x_1719_ = lean_byte_array_size(v___x_1717_);
lean_dec(v___x_1717_);
v___x_1720_ = lean_nat_dec_le(v___x_1718_, v___x_1719_);
if (v___x_1720_ == 0)
{
v___y_1686_ = v_size_1712_;
v_visitedNames_1687_ = v_visitedNames_1703_;
v_visitedLevels_1688_ = v_visitedLevels_1704_;
v_visitedExprs_1689_ = v_visitedExprs_1705_;
v_visitedConstants_1690_ = v_visitedConstants_1706_;
v_noMDataExprs_1691_ = v_noMDataExprs_1707_;
v_exportMData_1692_ = v_exportMData_1708_;
v_exportUnsafe_1693_ = v_exportUnsafe_1709_;
v_ignoreMissing_1694_ = v_ignoreMissing_1710_;
v_recursorMap_1695_ = v_recursorMap_1711_;
goto v___jp_1685_;
}
else
{
lean_object* v___x_1721_; 
v___x_1721_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1713_);
if (lean_obj_tag(v___x_1721_) == 0)
{
lean_dec_ref_known(v___x_1721_, 1);
v___y_1686_ = v_size_1712_;
v_visitedNames_1687_ = v_visitedNames_1703_;
v_visitedLevels_1688_ = v_visitedLevels_1704_;
v_visitedExprs_1689_ = v_visitedExprs_1705_;
v_visitedConstants_1690_ = v_visitedConstants_1706_;
v_noMDataExprs_1691_ = v_noMDataExprs_1707_;
v_exportMData_1692_ = v_exportMData_1708_;
v_exportUnsafe_1693_ = v_exportUnsafe_1709_;
v_ignoreMissing_1694_ = v_ignoreMissing_1710_;
v_recursorMap_1695_ = v_recursorMap_1711_;
goto v___jp_1685_;
}
else
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1729_; 
lean_dec(v_size_1712_);
lean_dec(v_recursorMap_1711_);
lean_dec_ref(v_noMDataExprs_1707_);
lean_dec_ref(v_visitedConstants_1706_);
lean_dec_ref(v_visitedExprs_1705_);
lean_dec_ref(v_visitedLevels_1704_);
lean_dec_ref(v_visitedNames_1703_);
lean_dec(v_n_1681_);
v_a_1722_ = lean_ctor_get(v___x_1721_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1721_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1724_ = v___x_1721_;
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v___x_1721_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1727_; 
if (v_isShared_1725_ == 0)
{
v___x_1727_ = v___x_1724_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_a_1722_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpName___boxed(lean_object* v_n_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_){
_start:
{
lean_object* v_res_1784_; 
v_res_1784_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_n_1780_, v_a_1781_, v_a_1782_);
lean_dec_ref(v_a_1781_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(lean_object* v_00_u03b2_1785_, lean_object* v_m_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v___x_1788_; 
v___x_1788_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___redArg(v_m_1786_, v_a_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0___boxed(lean_object* v_00_u03b2_1789_, lean_object* v_m_1790_, lean_object* v_a_1791_){
_start:
{
lean_object* v_res_1792_; 
v_res_1792_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0(v_00_u03b2_1789_, v_m_1790_, v_a_1791_);
lean_dec(v_a_1791_);
lean_dec_ref(v_m_1790_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(lean_object* v_00_u03b2_1793_, lean_object* v_a_1794_, lean_object* v_x_1795_){
_start:
{
lean_object* v___x_1796_; 
v___x_1796_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___redArg(v_a_1794_, v_x_1795_);
return v___x_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1797_, lean_object* v_a_1798_, lean_object* v_x_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__0_spec__0(v_00_u03b2_1797_, v_a_1798_, v_x_1799_);
lean_dec(v_x_1799_);
lean_dec(v_a_1798_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(lean_object* v_msg_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_){
_start:
{
lean_object* v___x_1805_; lean_object* v___f_1806_; lean_object* v___f_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___x_2634__overap_1819_; lean_object* v___x_1820_; 
v___x_1805_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_1806_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1806_, 0, v___x_1805_);
v___f_1807_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1807_, 0, v___x_1805_);
v___f_1808_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1808_, 0, v___x_1805_);
v___f_1809_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1809_, 0, v___x_1805_);
v___x_1810_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1810_, 0, lean_box(0));
lean_closure_set(v___x_1810_, 1, lean_box(0));
lean_closure_set(v___x_1810_, 2, v___x_1805_);
v___x_1811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1810_);
lean_ctor_set(v___x_1811_, 1, v___f_1806_);
v___x_1812_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1812_, 0, lean_box(0));
lean_closure_set(v___x_1812_, 1, lean_box(0));
lean_closure_set(v___x_1812_, 2, v___x_1805_);
v___x_1813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1811_);
lean_ctor_set(v___x_1813_, 1, v___x_1812_);
lean_ctor_set(v___x_1813_, 2, v___f_1807_);
lean_ctor_set(v___x_1813_, 3, v___f_1808_);
lean_ctor_set(v___x_1813_, 4, v___f_1809_);
v___x_1814_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1814_, 0, lean_box(0));
lean_closure_set(v___x_1814_, 1, lean_box(0));
lean_closure_set(v___x_1814_, 2, v___x_1805_);
v___x_1815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1813_);
lean_ctor_set(v___x_1815_, 1, v___x_1814_);
v___x_1816_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedLevelRec));
v___x_1817_ = l_instInhabitedOfMonad___redArg(v___x_1815_, v___x_1816_);
v___f_1818_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1818_, 0, v___x_1817_);
v___x_2634__overap_1819_ = lean_panic_fn_borrowed(v___f_1818_, v_msg_1801_);
lean_dec_ref(v___f_1818_);
lean_inc_ref(v___y_1802_);
v___x_1820_ = lean_apply_3(v___x_2634__overap_1819_, v___y_1802_, v___y_1803_, lean_box(0));
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1___boxed(lean_object* v_msg_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v_msg_1821_, v___y_1822_, v___y_1823_);
lean_dec_ref(v___y_1822_);
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(lean_object* v_a_1826_, lean_object* v_x_1827_){
_start:
{
if (lean_obj_tag(v_x_1827_) == 0)
{
lean_object* v___x_1828_; 
v___x_1828_ = lean_box(0);
return v___x_1828_;
}
else
{
lean_object* v_key_1829_; lean_object* v_value_1830_; lean_object* v_tail_1831_; uint8_t v___x_1832_; 
v_key_1829_ = lean_ctor_get(v_x_1827_, 0);
v_value_1830_ = lean_ctor_get(v_x_1827_, 1);
v_tail_1831_ = lean_ctor_get(v_x_1827_, 2);
v___x_1832_ = lean_level_eq(v_key_1829_, v_a_1826_);
if (v___x_1832_ == 0)
{
v_x_1827_ = v_tail_1831_;
goto _start;
}
else
{
lean_object* v___x_1834_; 
lean_inc(v_value_1830_);
v___x_1834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1834_, 0, v_value_1830_);
return v___x_1834_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg___boxed(lean_object* v_a_1835_, lean_object* v_x_1836_){
_start:
{
lean_object* v_res_1837_; 
v_res_1837_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1835_, v_x_1836_);
lean_dec(v_x_1836_);
lean_dec(v_a_1835_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(lean_object* v_m_1838_, lean_object* v_a_1839_){
_start:
{
lean_object* v_buckets_1840_; lean_object* v___x_1841_; uint64_t v___x_1842_; uint64_t v___x_1843_; uint64_t v___x_1844_; uint64_t v_fold_1845_; uint64_t v___x_1846_; uint64_t v___x_1847_; uint64_t v___x_1848_; size_t v___x_1849_; size_t v___x_1850_; size_t v___x_1851_; size_t v___x_1852_; size_t v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v_buckets_1840_ = lean_ctor_get(v_m_1838_, 1);
v___x_1841_ = lean_array_get_size(v_buckets_1840_);
v___x_1842_ = l_Lean_Level_hash(v_a_1839_);
v___x_1843_ = 32ULL;
v___x_1844_ = lean_uint64_shift_right(v___x_1842_, v___x_1843_);
v_fold_1845_ = lean_uint64_xor(v___x_1842_, v___x_1844_);
v___x_1846_ = 16ULL;
v___x_1847_ = lean_uint64_shift_right(v_fold_1845_, v___x_1846_);
v___x_1848_ = lean_uint64_xor(v_fold_1845_, v___x_1847_);
v___x_1849_ = lean_uint64_to_usize(v___x_1848_);
v___x_1850_ = lean_usize_of_nat(v___x_1841_);
v___x_1851_ = ((size_t)1ULL);
v___x_1852_ = lean_usize_sub(v___x_1850_, v___x_1851_);
v___x_1853_ = lean_usize_land(v___x_1849_, v___x_1852_);
v___x_1854_ = lean_array_uget_borrowed(v_buckets_1840_, v___x_1853_);
v___x_1855_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_1839_, v___x_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg___boxed(lean_object* v_m_1856_, lean_object* v_a_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_1856_, v_a_1857_);
lean_dec(v_a_1857_);
lean_dec_ref(v_m_1856_);
return v_res_1858_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1(void){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; 
v___x_1860_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_1861_ = lean_unsigned_to_nat(23u);
v___x_1862_ = lean_unsigned_to_nat(151u);
v___x_1863_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__0));
v___x_1864_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_1865_ = l_mkPanicMessageWithDecl(v___x_1864_, v___x_1863_, v___x_1862_, v___x_1861_, v___x_1860_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel(lean_object* v_l_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v___y_1871_; lean_object* v_visitedNames_1872_; lean_object* v_visitedLevels_1873_; lean_object* v_visitedExprs_1874_; lean_object* v_visitedConstants_1875_; lean_object* v_noMDataExprs_1876_; uint8_t v_exportMData_1877_; uint8_t v_exportUnsafe_1878_; uint8_t v_ignoreMissing_1879_; lean_object* v_recursorMap_1880_; lean_object* v_fst_1886_; lean_object* v_snd_1887_; lean_object* v_visitedLevels_1915_; lean_object* v___x_1916_; 
v_visitedLevels_1915_ = lean_ctor_get(v_a_1868_, 1);
v___x_1916_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_visitedLevels_1915_, v_l_1866_);
if (lean_obj_tag(v___x_1916_) == 1)
{
lean_object* v_val_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1925_; 
lean_dec(v_l_1866_);
v_val_1917_ = lean_ctor_get(v___x_1916_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1916_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1919_ = v___x_1916_;
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_val_1917_);
lean_dec(v___x_1916_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1921_, 0, v_val_1917_);
lean_ctor_set(v___x_1921_, 1, v_a_1868_);
if (v_isShared_1920_ == 0)
{
lean_ctor_set_tag(v___x_1919_, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1921_);
v___x_1923_ = v___x_1919_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
else
{
lean_dec(v___x_1916_);
switch(lean_obj_tag(v_l_1866_))
{
case 1:
{
lean_object* v_a_1926_; lean_object* v___x_1927_; 
v_a_1926_ = lean_ctor_get(v_l_1866_, 0);
lean_inc(v_a_1926_);
v___x_1927_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1926_, v_a_1867_, v_a_1868_);
if (lean_obj_tag(v___x_1927_) == 0)
{
lean_object* v_a_1928_; lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1937_; 
v_a_1928_ = lean_ctor_get(v___x_1927_, 0);
v_isSharedCheck_1937_ = !lean_is_exclusive(v___x_1927_);
if (v_isSharedCheck_1937_ == 0)
{
v___x_1930_ = v___x_1927_;
v_isShared_1931_ = v_isSharedCheck_1937_;
goto v_resetjp_1929_;
}
else
{
lean_inc(v_a_1928_);
lean_dec(v___x_1927_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1937_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
lean_object* v_fst_1932_; lean_object* v_snd_1933_; lean_object* v___x_1935_; 
v_fst_1932_ = lean_ctor_get(v_a_1928_, 0);
lean_inc(v_fst_1932_);
v_snd_1933_ = lean_ctor_get(v_a_1928_, 1);
lean_inc(v_snd_1933_);
lean_dec(v_a_1928_);
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 0, v_fst_1932_);
v___x_1935_ = v___x_1930_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_fst_1932_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
v_fst_1886_ = v___x_1935_;
v_snd_1887_ = v_snd_1933_;
goto v___jp_1885_;
}
}
}
else
{
lean_dec_ref_known(v_l_1866_, 1);
return v___x_1927_;
}
}
case 2:
{
lean_object* v_a_1938_; lean_object* v_a_1939_; lean_object* v___x_1940_; 
v_a_1938_ = lean_ctor_get(v_l_1866_, 0);
v_a_1939_ = lean_ctor_get(v_l_1866_, 1);
lean_inc(v_a_1938_);
v___x_1940_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1938_, v_a_1867_, v_a_1868_);
if (lean_obj_tag(v___x_1940_) == 0)
{
lean_object* v_a_1941_; lean_object* v_fst_1942_; lean_object* v_snd_1943_; lean_object* v___x_1944_; 
v_a_1941_ = lean_ctor_get(v___x_1940_, 0);
lean_inc(v_a_1941_);
lean_dec_ref_known(v___x_1940_, 1);
v_fst_1942_ = lean_ctor_get(v_a_1941_, 0);
lean_inc(v_fst_1942_);
v_snd_1943_ = lean_ctor_get(v_a_1941_, 1);
lean_inc(v_snd_1943_);
lean_dec(v_a_1941_);
lean_inc(v_a_1939_);
v___x_1944_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1939_, v_a_1867_, v_snd_1943_);
if (lean_obj_tag(v___x_1944_) == 0)
{
lean_object* v_a_1945_; lean_object* v_fst_1946_; lean_object* v_snd_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1954_; 
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v___x_1944_, 1);
v_fst_1946_ = lean_ctor_get(v_a_1945_, 0);
v_snd_1947_ = lean_ctor_get(v_a_1945_, 1);
v_isSharedCheck_1954_ = !lean_is_exclusive(v_a_1945_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1949_ = v_a_1945_;
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_snd_1947_);
lean_inc(v_fst_1946_);
lean_dec(v_a_1945_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
lean_ctor_set_tag(v___x_1949_, 1);
lean_ctor_set(v___x_1949_, 1, v_fst_1946_);
lean_ctor_set(v___x_1949_, 0, v_fst_1942_);
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_fst_1942_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v_fst_1946_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
v_fst_1886_ = v___x_1952_;
v_snd_1887_ = v_snd_1947_;
goto v___jp_1885_;
}
}
}
else
{
lean_dec(v_fst_1942_);
lean_dec_ref_known(v_l_1866_, 2);
return v___x_1944_;
}
}
else
{
lean_dec_ref_known(v_l_1866_, 2);
return v___x_1940_;
}
}
case 3:
{
lean_object* v_a_1955_; lean_object* v_a_1956_; lean_object* v___x_1957_; 
v_a_1955_ = lean_ctor_get(v_l_1866_, 0);
v_a_1956_ = lean_ctor_get(v_l_1866_, 1);
lean_inc(v_a_1955_);
v___x_1957_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1955_, v_a_1867_, v_a_1868_);
if (lean_obj_tag(v___x_1957_) == 0)
{
lean_object* v_a_1958_; lean_object* v_fst_1959_; lean_object* v_snd_1960_; lean_object* v___x_1961_; 
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v___x_1957_, 1);
v_fst_1959_ = lean_ctor_get(v_a_1958_, 0);
lean_inc(v_fst_1959_);
v_snd_1960_ = lean_ctor_get(v_a_1958_, 1);
lean_inc(v_snd_1960_);
lean_dec(v_a_1958_);
lean_inc(v_a_1956_);
v___x_1961_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_a_1956_, v_a_1867_, v_snd_1960_);
if (lean_obj_tag(v___x_1961_) == 0)
{
lean_object* v_a_1962_; lean_object* v_fst_1963_; lean_object* v_snd_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1971_; 
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
lean_inc(v_a_1962_);
lean_dec_ref_known(v___x_1961_, 1);
v_fst_1963_ = lean_ctor_get(v_a_1962_, 0);
v_snd_1964_ = lean_ctor_get(v_a_1962_, 1);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_a_1962_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1966_ = v_a_1962_;
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_snd_1964_);
lean_inc(v_fst_1963_);
lean_dec(v_a_1962_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1969_; 
if (v_isShared_1967_ == 0)
{
lean_ctor_set_tag(v___x_1966_, 2);
lean_ctor_set(v___x_1966_, 1, v_fst_1963_);
lean_ctor_set(v___x_1966_, 0, v_fst_1959_);
v___x_1969_ = v___x_1966_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_fst_1959_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v_fst_1963_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
v_fst_1886_ = v___x_1969_;
v_snd_1887_ = v_snd_1964_;
goto v___jp_1885_;
}
}
}
else
{
lean_dec(v_fst_1959_);
lean_dec_ref_known(v_l_1866_, 2);
return v___x_1961_;
}
}
else
{
lean_dec_ref_known(v_l_1866_, 2);
return v___x_1957_;
}
}
case 4:
{
lean_object* v_a_1972_; lean_object* v___x_1973_; 
v_a_1972_ = lean_ctor_get(v_l_1866_, 0);
lean_inc(v_a_1972_);
v___x_1973_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_a_1972_, v_a_1867_, v_a_1868_);
if (lean_obj_tag(v___x_1973_) == 0)
{
lean_object* v_a_1974_; lean_object* v___x_1976_; uint8_t v_isShared_1977_; uint8_t v_isSharedCheck_1983_; 
v_a_1974_ = lean_ctor_get(v___x_1973_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v___x_1973_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1976_ = v___x_1973_;
v_isShared_1977_ = v_isSharedCheck_1983_;
goto v_resetjp_1975_;
}
else
{
lean_inc(v_a_1974_);
lean_dec(v___x_1973_);
v___x_1976_ = lean_box(0);
v_isShared_1977_ = v_isSharedCheck_1983_;
goto v_resetjp_1975_;
}
v_resetjp_1975_:
{
lean_object* v_fst_1978_; lean_object* v_snd_1979_; lean_object* v___x_1981_; 
v_fst_1978_ = lean_ctor_get(v_a_1974_, 0);
lean_inc(v_fst_1978_);
v_snd_1979_ = lean_ctor_get(v_a_1974_, 1);
lean_inc(v_snd_1979_);
lean_dec(v_a_1974_);
if (v_isShared_1977_ == 0)
{
lean_ctor_set_tag(v___x_1976_, 3);
lean_ctor_set(v___x_1976_, 0, v_fst_1978_);
v___x_1981_ = v___x_1976_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_fst_1978_);
v___x_1981_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
v_fst_1886_ = v___x_1981_;
v_snd_1887_ = v_snd_1979_;
goto v___jp_1885_;
}
}
}
else
{
lean_dec_ref_known(v_l_1866_, 1);
return v___x_1973_;
}
}
default: 
{
lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1984_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1, &l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_dumpLevel___closed__1);
v___x_1985_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__1(v___x_1984_, v_a_1867_, v_a_1868_);
if (lean_obj_tag(v___x_1985_) == 0)
{
lean_object* v_a_1986_; lean_object* v_fst_1987_; lean_object* v_snd_1988_; 
v_a_1986_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_a_1986_);
lean_dec_ref_known(v___x_1985_, 1);
v_fst_1987_ = lean_ctor_get(v_a_1986_, 0);
lean_inc(v_fst_1987_);
v_snd_1988_ = lean_ctor_get(v_a_1986_, 1);
lean_inc(v_snd_1988_);
lean_dec(v_a_1986_);
v_fst_1886_ = v_fst_1987_;
v_snd_1887_ = v_snd_1988_;
goto v___jp_1885_;
}
else
{
lean_object* v_a_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_1996_; 
lean_dec(v_l_1866_);
v_a_1989_ = lean_ctor_get(v___x_1985_, 0);
v_isSharedCheck_1996_ = !lean_is_exclusive(v___x_1985_);
if (v_isSharedCheck_1996_ == 0)
{
v___x_1991_ = v___x_1985_;
v_isShared_1992_ = v_isSharedCheck_1996_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_a_1989_);
lean_dec(v___x_1985_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_1996_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___x_1994_; 
if (v_isShared_1992_ == 0)
{
v___x_1994_ = v___x_1991_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v_a_1989_);
v___x_1994_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
return v___x_1994_;
}
}
}
}
}
}
v___jp_1870_:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; 
lean_inc(v___y_1871_);
v___x_1881_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00LeanExport_M_run_spec__1___redArg(v_visitedLevels_1873_, v_l_1866_, v___y_1871_);
v___x_1882_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1882_, 0, v_visitedNames_1872_);
lean_ctor_set(v___x_1882_, 1, v___x_1881_);
lean_ctor_set(v___x_1882_, 2, v_visitedExprs_1874_);
lean_ctor_set(v___x_1882_, 3, v_visitedConstants_1875_);
lean_ctor_set(v___x_1882_, 4, v_noMDataExprs_1876_);
lean_ctor_set(v___x_1882_, 5, v_recursorMap_1880_);
lean_ctor_set_uint8(v___x_1882_, sizeof(void*)*6, v_exportMData_1877_);
lean_ctor_set_uint8(v___x_1882_, sizeof(void*)*6 + 1, v_exportUnsafe_1878_);
lean_ctor_set_uint8(v___x_1882_, sizeof(void*)*6 + 2, v_ignoreMissing_1879_);
v___x_1883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___y_1871_);
lean_ctor_set(v___x_1883_, 1, v___x_1882_);
v___x_1884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
return v___x_1884_;
}
v___jp_1885_:
{
lean_object* v_visitedLevels_1888_; lean_object* v_visitedNames_1889_; lean_object* v_visitedExprs_1890_; lean_object* v_visitedConstants_1891_; lean_object* v_noMDataExprs_1892_; uint8_t v_exportMData_1893_; uint8_t v_exportUnsafe_1894_; uint8_t v_ignoreMissing_1895_; lean_object* v_recursorMap_1896_; lean_object* v_size_1897_; lean_object* v_out_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v___x_1905_; 
v_visitedLevels_1888_ = lean_ctor_get(v_snd_1887_, 1);
lean_inc_ref(v_visitedLevels_1888_);
v_visitedNames_1889_ = lean_ctor_get(v_snd_1887_, 0);
lean_inc_ref(v_visitedNames_1889_);
v_visitedExprs_1890_ = lean_ctor_get(v_snd_1887_, 2);
lean_inc_ref(v_visitedExprs_1890_);
v_visitedConstants_1891_ = lean_ctor_get(v_snd_1887_, 3);
lean_inc_ref(v_visitedConstants_1891_);
v_noMDataExprs_1892_ = lean_ctor_get(v_snd_1887_, 4);
lean_inc_ref(v_noMDataExprs_1892_);
v_exportMData_1893_ = lean_ctor_get_uint8(v_snd_1887_, sizeof(void*)*6);
v_exportUnsafe_1894_ = lean_ctor_get_uint8(v_snd_1887_, sizeof(void*)*6 + 1);
v_ignoreMissing_1895_ = lean_ctor_get_uint8(v_snd_1887_, sizeof(void*)*6 + 2);
v_recursorMap_1896_ = lean_ctor_get(v_snd_1887_, 5);
lean_inc(v_recursorMap_1896_);
lean_dec_ref(v_snd_1887_);
v_size_1897_ = lean_ctor_get(v_visitedLevels_1888_, 0);
lean_inc(v_size_1897_);
v_out_1898_ = lean_ctor_get(v_a_1867_, 1);
v___x_1899_ = lean_st_ref_take(v_out_1898_);
v___x_1900_ = l_LeanExport_Scan_writeLevelLine(v_size_1897_, v_fst_1886_, v___x_1899_);
v___x_1901_ = lean_st_ref_put(v_out_1898_, v___x_1900_);
v___x_1902_ = lean_st_ref_get(v_out_1898_);
v___x_1903_ = lean_unsigned_to_nat(1048576u);
v___x_1904_ = lean_byte_array_size(v___x_1902_);
lean_dec(v___x_1902_);
v___x_1905_ = lean_nat_dec_le(v___x_1903_, v___x_1904_);
if (v___x_1905_ == 0)
{
v___y_1871_ = v_size_1897_;
v_visitedNames_1872_ = v_visitedNames_1889_;
v_visitedLevels_1873_ = v_visitedLevels_1888_;
v_visitedExprs_1874_ = v_visitedExprs_1890_;
v_visitedConstants_1875_ = v_visitedConstants_1891_;
v_noMDataExprs_1876_ = v_noMDataExprs_1892_;
v_exportMData_1877_ = v_exportMData_1893_;
v_exportUnsafe_1878_ = v_exportUnsafe_1894_;
v_ignoreMissing_1879_ = v_ignoreMissing_1895_;
v_recursorMap_1880_ = v_recursorMap_1896_;
goto v___jp_1870_;
}
else
{
lean_object* v___x_1906_; 
v___x_1906_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_1898_);
if (lean_obj_tag(v___x_1906_) == 0)
{
lean_dec_ref_known(v___x_1906_, 1);
v___y_1871_ = v_size_1897_;
v_visitedNames_1872_ = v_visitedNames_1889_;
v_visitedLevels_1873_ = v_visitedLevels_1888_;
v_visitedExprs_1874_ = v_visitedExprs_1890_;
v_visitedConstants_1875_ = v_visitedConstants_1891_;
v_noMDataExprs_1876_ = v_noMDataExprs_1892_;
v_exportMData_1877_ = v_exportMData_1893_;
v_exportUnsafe_1878_ = v_exportUnsafe_1894_;
v_ignoreMissing_1879_ = v_ignoreMissing_1895_;
v_recursorMap_1880_ = v_recursorMap_1896_;
goto v___jp_1870_;
}
else
{
lean_object* v_a_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1914_; 
lean_dec(v_size_1897_);
lean_dec(v_recursorMap_1896_);
lean_dec_ref(v_noMDataExprs_1892_);
lean_dec_ref(v_visitedConstants_1891_);
lean_dec_ref(v_visitedExprs_1890_);
lean_dec_ref(v_visitedNames_1889_);
lean_dec_ref(v_visitedLevels_1888_);
lean_dec(v_l_1866_);
v_a_1907_ = lean_ctor_get(v___x_1906_, 0);
v_isSharedCheck_1914_ = !lean_is_exclusive(v___x_1906_);
if (v_isSharedCheck_1914_ == 0)
{
v___x_1909_ = v___x_1906_;
v_isShared_1910_ = v_isSharedCheck_1914_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_a_1907_);
lean_dec(v___x_1906_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1914_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v___x_1912_; 
if (v_isShared_1910_ == 0)
{
v___x_1912_ = v___x_1909_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v_a_1907_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpLevel___boxed(lean_object* v_l_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_l_1997_, v_a_1998_, v_a_1999_);
lean_dec_ref(v_a_1998_);
return v_res_2001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(lean_object* v_00_u03b2_2002_, lean_object* v_m_2003_, lean_object* v_a_2004_){
_start:
{
lean_object* v___x_2005_; 
v___x_2005_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___redArg(v_m_2003_, v_a_2004_);
return v___x_2005_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0___boxed(lean_object* v_00_u03b2_2006_, lean_object* v_m_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0(v_00_u03b2_2006_, v_m_2007_, v_a_2008_);
lean_dec(v_a_2008_);
lean_dec_ref(v_m_2007_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(lean_object* v_00_u03b2_2010_, lean_object* v_a_2011_, lean_object* v_x_2012_){
_start:
{
lean_object* v___x_2013_; 
v___x_2013_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___redArg(v_a_2011_, v_x_2012_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2014_, lean_object* v_a_2015_, lean_object* v_x_2016_){
_start:
{
lean_object* v_res_2017_; 
v_res_2017_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_dumpLevel_spec__0_spec__0(v_00_u03b2_2014_, v_a_2015_, v_x_2016_);
lean_dec(v_x_2016_);
lean_dec(v_a_2015_);
return v_res_2017_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(lean_object* v_a_2018_, lean_object* v_a_2019_){
_start:
{
if (lean_obj_tag(v_a_2018_) == 0)
{
lean_object* v___x_2020_; 
v___x_2020_ = l_List_reverse___redArg(v_a_2019_);
return v___x_2020_;
}
else
{
lean_object* v_head_2021_; lean_object* v_tail_2022_; lean_object* v___x_2024_; uint8_t v_isShared_2025_; uint8_t v_isSharedCheck_2031_; 
v_head_2021_ = lean_ctor_get(v_a_2018_, 0);
v_tail_2022_ = lean_ctor_get(v_a_2018_, 1);
v_isSharedCheck_2031_ = !lean_is_exclusive(v_a_2018_);
if (v_isSharedCheck_2031_ == 0)
{
v___x_2024_ = v_a_2018_;
v_isShared_2025_ = v_isSharedCheck_2031_;
goto v_resetjp_2023_;
}
else
{
lean_inc(v_tail_2022_);
lean_inc(v_head_2021_);
lean_dec(v_a_2018_);
v___x_2024_ = lean_box(0);
v_isShared_2025_ = v_isSharedCheck_2031_;
goto v_resetjp_2023_;
}
v_resetjp_2023_:
{
lean_object* v___x_2026_; lean_object* v___x_2028_; 
v___x_2026_ = l_Lean_Level_param___override(v_head_2021_);
if (v_isShared_2025_ == 0)
{
lean_ctor_set(v___x_2024_, 1, v_a_2019_);
lean_ctor_set(v___x_2024_, 0, v___x_2026_);
v___x_2028_ = v___x_2024_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v___x_2026_);
lean_ctor_set(v_reuseFailAlloc_2030_, 1, v_a_2019_);
v___x_2028_ = v_reuseFailAlloc_2030_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
v_a_2018_ = v_tail_2022_;
v_a_2019_ = v___x_2028_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(lean_object* v_x_2032_, lean_object* v_x_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
if (lean_obj_tag(v_x_2032_) == 0)
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2037_ = l_List_reverse___redArg(v_x_2033_);
v___x_2038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2037_);
lean_ctor_set(v___x_2038_, 1, v___y_2035_);
v___x_2039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2039_, 0, v___x_2038_);
return v___x_2039_;
}
else
{
lean_object* v_head_2040_; lean_object* v_tail_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2061_; 
v_head_2040_ = lean_ctor_get(v_x_2032_, 0);
v_tail_2041_ = lean_ctor_get(v_x_2032_, 1);
v_isSharedCheck_2061_ = !lean_is_exclusive(v_x_2032_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2043_ = v_x_2032_;
v_isShared_2044_ = v_isSharedCheck_2061_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_tail_2041_);
lean_inc(v_head_2040_);
lean_dec(v_x_2032_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2061_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2045_; 
v___x_2045_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_head_2040_, v___y_2034_, v___y_2035_);
if (lean_obj_tag(v___x_2045_) == 0)
{
lean_object* v_a_2046_; lean_object* v_fst_2047_; lean_object* v_snd_2048_; lean_object* v___x_2050_; 
v_a_2046_ = lean_ctor_get(v___x_2045_, 0);
lean_inc(v_a_2046_);
lean_dec_ref_known(v___x_2045_, 1);
v_fst_2047_ = lean_ctor_get(v_a_2046_, 0);
lean_inc(v_fst_2047_);
v_snd_2048_ = lean_ctor_get(v_a_2046_, 1);
lean_inc(v_snd_2048_);
lean_dec(v_a_2046_);
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v_x_2033_);
lean_ctor_set(v___x_2043_, 0, v_fst_2047_);
v___x_2050_ = v___x_2043_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_fst_2047_);
lean_ctor_set(v_reuseFailAlloc_2052_, 1, v_x_2033_);
v___x_2050_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
v_x_2032_ = v_tail_2041_;
v_x_2033_ = v___x_2050_;
v___y_2035_ = v_snd_2048_;
goto _start;
}
}
else
{
lean_object* v_a_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2060_; 
lean_del_object(v___x_2043_);
lean_dec(v_tail_2041_);
lean_dec(v_x_2033_);
v_a_2053_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2060_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2060_ == 0)
{
v___x_2055_ = v___x_2045_;
v_isShared_2056_ = v_isSharedCheck_2060_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_a_2053_);
lean_dec(v___x_2045_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2060_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v___x_2058_; 
if (v_isShared_2056_ == 0)
{
v___x_2058_ = v___x_2055_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v_a_2053_);
v___x_2058_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
return v___x_2058_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2___boxed(lean_object* v_x_2062_, lean_object* v_x_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
lean_object* v_res_2067_; 
v_res_2067_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_x_2062_, v_x_2063_, v___y_2064_, v___y_2065_);
lean_dec_ref(v___y_2064_);
return v_res_2067_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(lean_object* v_x_2068_, lean_object* v_x_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_){
_start:
{
if (lean_obj_tag(v_x_2068_) == 0)
{
lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2073_ = l_List_reverse___redArg(v_x_2069_);
v___x_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
lean_ctor_set(v___x_2074_, 1, v___y_2071_);
v___x_2075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
return v___x_2075_;
}
else
{
lean_object* v_head_2076_; lean_object* v_tail_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2097_; 
v_head_2076_ = lean_ctor_get(v_x_2068_, 0);
v_tail_2077_ = lean_ctor_get(v_x_2068_, 1);
v_isSharedCheck_2097_ = !lean_is_exclusive(v_x_2068_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2079_ = v_x_2068_;
v_isShared_2080_ = v_isSharedCheck_2097_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_tail_2077_);
lean_inc(v_head_2076_);
lean_dec(v_x_2068_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2097_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2081_; 
v___x_2081_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_head_2076_, v___y_2070_, v___y_2071_);
if (lean_obj_tag(v___x_2081_) == 0)
{
lean_object* v_a_2082_; lean_object* v_fst_2083_; lean_object* v_snd_2084_; lean_object* v___x_2086_; 
v_a_2082_ = lean_ctor_get(v___x_2081_, 0);
lean_inc(v_a_2082_);
lean_dec_ref_known(v___x_2081_, 1);
v_fst_2083_ = lean_ctor_get(v_a_2082_, 0);
lean_inc(v_fst_2083_);
v_snd_2084_ = lean_ctor_get(v_a_2082_, 1);
lean_inc(v_snd_2084_);
lean_dec(v_a_2082_);
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 1, v_x_2069_);
lean_ctor_set(v___x_2079_, 0, v_fst_2083_);
v___x_2086_ = v___x_2079_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_fst_2083_);
lean_ctor_set(v_reuseFailAlloc_2088_, 1, v_x_2069_);
v___x_2086_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
v_x_2068_ = v_tail_2077_;
v_x_2069_ = v___x_2086_;
v___y_2071_ = v_snd_2084_;
goto _start;
}
}
else
{
lean_object* v_a_2089_; lean_object* v___x_2091_; uint8_t v_isShared_2092_; uint8_t v_isSharedCheck_2096_; 
lean_del_object(v___x_2079_);
lean_dec(v_tail_2077_);
lean_dec(v_x_2069_);
v_a_2089_ = lean_ctor_get(v___x_2081_, 0);
v_isSharedCheck_2096_ = !lean_is_exclusive(v___x_2081_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2091_ = v___x_2081_;
v_isShared_2092_ = v_isSharedCheck_2096_;
goto v_resetjp_2090_;
}
else
{
lean_inc(v_a_2089_);
lean_dec(v___x_2081_);
v___x_2091_ = lean_box(0);
v_isShared_2092_ = v_isSharedCheck_2096_;
goto v_resetjp_2090_;
}
v_resetjp_2090_:
{
lean_object* v___x_2094_; 
if (v_isShared_2092_ == 0)
{
v___x_2094_ = v___x_2091_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_a_2089_);
v___x_2094_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
return v___x_2094_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0___boxed(lean_object* v_x_2098_, lean_object* v_x_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_x_2098_, v_x_2099_, v___y_2100_, v___y_2101_);
lean_dec_ref(v___y_2100_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams(lean_object* v_uparams_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_){
_start:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2108_ = lean_box(0);
lean_inc(v_uparams_2104_);
v___x_2109_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_2104_, v___x_2108_, v_a_2105_, v_a_2106_);
if (lean_obj_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; lean_object* v_fst_2111_; lean_object* v_snd_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; 
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_a_2110_);
lean_dec_ref_known(v___x_2109_, 1);
v_fst_2111_ = lean_ctor_get(v_a_2110_, 0);
lean_inc(v_fst_2111_);
v_snd_2112_ = lean_ctor_get(v_a_2110_, 1);
lean_inc(v_snd_2112_);
lean_dec(v_a_2110_);
v___x_2113_ = l_List_mapTR_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__1(v_uparams_2104_, v___x_2108_);
v___x_2114_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v___x_2113_, v___x_2108_, v_a_2105_, v_snd_2112_);
if (lean_obj_tag(v___x_2114_) == 0)
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2131_; 
v_a_2115_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2117_ = v___x_2114_;
v_isShared_2118_ = v_isSharedCheck_2131_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2114_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2131_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v_snd_2119_; lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2129_; 
v_snd_2119_ = lean_ctor_get(v_a_2115_, 1);
v_isSharedCheck_2129_ = !lean_is_exclusive(v_a_2115_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; 
v_unused_2130_ = lean_ctor_get(v_a_2115_, 0);
lean_dec(v_unused_2130_);
v___x_2121_ = v_a_2115_;
v_isShared_2122_ = v_isSharedCheck_2129_;
goto v_resetjp_2120_;
}
else
{
lean_inc(v_snd_2119_);
lean_dec(v_a_2115_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2129_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v___x_2124_; 
if (v_isShared_2122_ == 0)
{
lean_ctor_set(v___x_2121_, 0, v_fst_2111_);
v___x_2124_ = v___x_2121_;
goto v_reusejp_2123_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_fst_2111_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v_snd_2119_);
v___x_2124_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2123_;
}
v_reusejp_2123_:
{
lean_object* v___x_2126_; 
if (v_isShared_2118_ == 0)
{
lean_ctor_set(v___x_2117_, 0, v___x_2124_);
v___x_2126_ = v___x_2117_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v___x_2124_);
v___x_2126_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
return v___x_2126_;
}
}
}
}
}
else
{
lean_dec(v_fst_2111_);
return v___x_2114_;
}
}
else
{
lean_dec(v_uparams_2104_);
return v___x_2109_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpUparams___boxed(lean_object* v_uparams_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_){
_start:
{
lean_object* v_res_2136_; 
v_res_2136_ = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_uparams_2132_, v_a_2133_, v_a_2134_);
lean_dec_ref(v_a_2133_);
return v_res_2136_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames(lean_object* v_uparams_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v___x_2141_; lean_object* v___x_2142_; 
v___x_2141_ = lean_box(0);
v___x_2142_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__0(v_uparams_2137_, v___x_2141_, v_a_2138_, v_a_2139_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpNames___boxed(lean_object* v_uparams_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_){
_start:
{
lean_object* v_res_2147_; 
v_res_2147_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_uparams_2143_, v_a_2144_, v_a_2145_);
lean_dec_ref(v_a_2144_);
return v_res_2147_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(lean_object* v_msg_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_){
_start:
{
lean_object* v___x_2152_; lean_object* v___f_2153_; lean_object* v___f_2154_; lean_object* v___f_2155_; lean_object* v___f_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___f_2165_; lean_object* v___x_11487__overap_2166_; lean_object* v___x_2167_; 
v___x_2152_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2153_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2153_, 0, v___x_2152_);
v___f_2154_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2154_, 0, v___x_2152_);
v___f_2155_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2155_, 0, v___x_2152_);
v___f_2156_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2156_, 0, v___x_2152_);
v___x_2157_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2157_, 0, lean_box(0));
lean_closure_set(v___x_2157_, 1, lean_box(0));
lean_closure_set(v___x_2157_, 2, v___x_2152_);
v___x_2158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2157_);
lean_ctor_set(v___x_2158_, 1, v___f_2153_);
v___x_2159_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2159_, 0, lean_box(0));
lean_closure_set(v___x_2159_, 1, lean_box(0));
lean_closure_set(v___x_2159_, 2, v___x_2152_);
v___x_2160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2158_);
lean_ctor_set(v___x_2160_, 1, v___x_2159_);
lean_ctor_set(v___x_2160_, 2, v___f_2154_);
lean_ctor_set(v___x_2160_, 3, v___f_2155_);
lean_ctor_set(v___x_2160_, 4, v___f_2156_);
v___x_2161_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2161_, 0, lean_box(0));
lean_closure_set(v___x_2161_, 1, lean_box(0));
lean_closure_set(v___x_2161_, 2, v___x_2152_);
v___x_2162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2162_, 0, v___x_2160_);
lean_ctor_set(v___x_2162_, 1, v___x_2161_);
v___x_2163_ = l_Lean_instInhabitedExpr;
v___x_2164_ = l_instInhabitedOfMonad___redArg(v___x_2162_, v___x_2163_);
v___f_2165_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2165_, 0, v___x_2164_);
v___x_11487__overap_2166_ = lean_panic_fn_borrowed(v___f_2165_, v_msg_2148_);
lean_dec_ref(v___f_2165_);
lean_inc_ref(v___y_2149_);
v___x_2167_ = lean_apply_3(v___x_11487__overap_2166_, v___y_2149_, v___y_2150_, lean_box(0));
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2___boxed(lean_object* v_msg_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_){
_start:
{
lean_object* v_res_2172_; 
v_res_2172_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v_msg_2168_, v___y_2169_, v___y_2170_);
lean_dec_ref(v___y_2169_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(lean_object* v_a_2173_, lean_object* v_b_2174_, lean_object* v_x_2175_){
_start:
{
if (lean_obj_tag(v_x_2175_) == 0)
{
lean_dec(v_b_2174_);
lean_dec_ref(v_a_2173_);
return v_x_2175_;
}
else
{
lean_object* v_key_2176_; lean_object* v_value_2177_; lean_object* v_tail_2178_; lean_object* v___x_2180_; uint8_t v_isShared_2181_; uint8_t v_isSharedCheck_2190_; 
v_key_2176_ = lean_ctor_get(v_x_2175_, 0);
v_value_2177_ = lean_ctor_get(v_x_2175_, 1);
v_tail_2178_ = lean_ctor_get(v_x_2175_, 2);
v_isSharedCheck_2190_ = !lean_is_exclusive(v_x_2175_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2180_ = v_x_2175_;
v_isShared_2181_ = v_isSharedCheck_2190_;
goto v_resetjp_2179_;
}
else
{
lean_inc(v_tail_2178_);
lean_inc(v_value_2177_);
lean_inc(v_key_2176_);
lean_dec(v_x_2175_);
v___x_2180_ = lean_box(0);
v_isShared_2181_ = v_isSharedCheck_2190_;
goto v_resetjp_2179_;
}
v_resetjp_2179_:
{
uint8_t v___x_2182_; 
v___x_2182_ = lean_expr_eqv(v_key_2176_, v_a_2173_);
if (v___x_2182_ == 0)
{
lean_object* v___x_2183_; lean_object* v___x_2185_; 
v___x_2183_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2173_, v_b_2174_, v_tail_2178_);
if (v_isShared_2181_ == 0)
{
lean_ctor_set(v___x_2180_, 2, v___x_2183_);
v___x_2185_ = v___x_2180_;
goto v_reusejp_2184_;
}
else
{
lean_object* v_reuseFailAlloc_2186_; 
v_reuseFailAlloc_2186_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2186_, 0, v_key_2176_);
lean_ctor_set(v_reuseFailAlloc_2186_, 1, v_value_2177_);
lean_ctor_set(v_reuseFailAlloc_2186_, 2, v___x_2183_);
v___x_2185_ = v_reuseFailAlloc_2186_;
goto v_reusejp_2184_;
}
v_reusejp_2184_:
{
return v___x_2185_;
}
}
else
{
lean_object* v___x_2188_; 
lean_dec(v_value_2177_);
lean_dec(v_key_2176_);
if (v_isShared_2181_ == 0)
{
lean_ctor_set(v___x_2180_, 1, v_b_2174_);
lean_ctor_set(v___x_2180_, 0, v_a_2173_);
v___x_2188_ = v___x_2180_;
goto v_reusejp_2187_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v_a_2173_);
lean_ctor_set(v_reuseFailAlloc_2189_, 1, v_b_2174_);
lean_ctor_set(v_reuseFailAlloc_2189_, 2, v_tail_2178_);
v___x_2188_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2187_;
}
v_reusejp_2187_:
{
return v___x_2188_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_2191_, lean_object* v_x_2192_){
_start:
{
if (lean_obj_tag(v_x_2192_) == 0)
{
return v_x_2191_;
}
else
{
lean_object* v_key_2193_; lean_object* v_value_2194_; lean_object* v_tail_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2218_; 
v_key_2193_ = lean_ctor_get(v_x_2192_, 0);
v_value_2194_ = lean_ctor_get(v_x_2192_, 1);
v_tail_2195_ = lean_ctor_get(v_x_2192_, 2);
v_isSharedCheck_2218_ = !lean_is_exclusive(v_x_2192_);
if (v_isSharedCheck_2218_ == 0)
{
v___x_2197_ = v_x_2192_;
v_isShared_2198_ = v_isSharedCheck_2218_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_tail_2195_);
lean_inc(v_value_2194_);
lean_inc(v_key_2193_);
lean_dec(v_x_2192_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2218_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2199_; uint64_t v___x_2200_; uint64_t v___x_2201_; uint64_t v___x_2202_; uint64_t v_fold_2203_; uint64_t v___x_2204_; uint64_t v___x_2205_; uint64_t v___x_2206_; size_t v___x_2207_; size_t v___x_2208_; size_t v___x_2209_; size_t v___x_2210_; size_t v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2214_; 
v___x_2199_ = lean_array_get_size(v_x_2191_);
v___x_2200_ = l_Lean_Expr_hash(v_key_2193_);
v___x_2201_ = 32ULL;
v___x_2202_ = lean_uint64_shift_right(v___x_2200_, v___x_2201_);
v_fold_2203_ = lean_uint64_xor(v___x_2200_, v___x_2202_);
v___x_2204_ = 16ULL;
v___x_2205_ = lean_uint64_shift_right(v_fold_2203_, v___x_2204_);
v___x_2206_ = lean_uint64_xor(v_fold_2203_, v___x_2205_);
v___x_2207_ = lean_uint64_to_usize(v___x_2206_);
v___x_2208_ = lean_usize_of_nat(v___x_2199_);
v___x_2209_ = ((size_t)1ULL);
v___x_2210_ = lean_usize_sub(v___x_2208_, v___x_2209_);
v___x_2211_ = lean_usize_land(v___x_2207_, v___x_2210_);
v___x_2212_ = lean_array_uget_borrowed(v_x_2191_, v___x_2211_);
lean_inc(v___x_2212_);
if (v_isShared_2198_ == 0)
{
lean_ctor_set(v___x_2197_, 2, v___x_2212_);
v___x_2214_ = v___x_2197_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v_key_2193_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v_value_2194_);
lean_ctor_set(v_reuseFailAlloc_2217_, 2, v___x_2212_);
v___x_2214_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
lean_object* v___x_2215_; 
v___x_2215_ = lean_array_uset(v_x_2191_, v___x_2211_, v___x_2214_);
v_x_2191_ = v___x_2215_;
v_x_2192_ = v_tail_2195_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(lean_object* v_i_2219_, lean_object* v_source_2220_, lean_object* v_target_2221_){
_start:
{
lean_object* v___x_2222_; uint8_t v___x_2223_; 
v___x_2222_ = lean_array_get_size(v_source_2220_);
v___x_2223_ = lean_nat_dec_lt(v_i_2219_, v___x_2222_);
if (v___x_2223_ == 0)
{
lean_dec_ref(v_source_2220_);
lean_dec(v_i_2219_);
return v_target_2221_;
}
else
{
lean_object* v_es_2224_; lean_object* v___x_2225_; lean_object* v_source_2226_; lean_object* v_target_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v_es_2224_ = lean_array_fget(v_source_2220_, v_i_2219_);
v___x_2225_ = lean_box(0);
v_source_2226_ = lean_array_fset(v_source_2220_, v_i_2219_, v___x_2225_);
v_target_2227_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_target_2221_, v_es_2224_);
v___x_2228_ = lean_unsigned_to_nat(1u);
v___x_2229_ = lean_nat_add(v_i_2219_, v___x_2228_);
lean_dec(v_i_2219_);
v_i_2219_ = v___x_2229_;
v_source_2220_ = v_source_2226_;
v_target_2221_ = v_target_2227_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(lean_object* v_data_2231_){
_start:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v_nbuckets_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; 
v___x_2232_ = lean_array_get_size(v_data_2231_);
v___x_2233_ = lean_unsigned_to_nat(2u);
v_nbuckets_2234_ = lean_nat_mul(v___x_2232_, v___x_2233_);
v___x_2235_ = lean_unsigned_to_nat(0u);
v___x_2236_ = lean_box(0);
v___x_2237_ = lean_mk_array(v_nbuckets_2234_, v___x_2236_);
v___x_2238_ = lean_array_propagate_mark(v_data_2231_, v___x_2237_);
v___x_2239_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v___x_2235_, v_data_2231_, v___x_2238_);
return v___x_2239_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(lean_object* v_a_2240_, lean_object* v_x_2241_){
_start:
{
if (lean_obj_tag(v_x_2241_) == 0)
{
uint8_t v___x_2242_; 
v___x_2242_ = 0;
return v___x_2242_;
}
else
{
lean_object* v_key_2243_; lean_object* v_tail_2244_; uint8_t v___x_2245_; 
v_key_2243_ = lean_ctor_get(v_x_2241_, 0);
v_tail_2244_ = lean_ctor_get(v_x_2241_, 2);
v___x_2245_ = lean_expr_eqv(v_key_2243_, v_a_2240_);
if (v___x_2245_ == 0)
{
v_x_2241_ = v_tail_2244_;
goto _start;
}
else
{
return v___x_2245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg___boxed(lean_object* v_a_2247_, lean_object* v_x_2248_){
_start:
{
uint8_t v_res_2249_; lean_object* v_r_2250_; 
v_res_2249_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2247_, v_x_2248_);
lean_dec(v_x_2248_);
lean_dec_ref(v_a_2247_);
v_r_2250_ = lean_box(v_res_2249_);
return v_r_2250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(lean_object* v_m_2251_, lean_object* v_a_2252_, lean_object* v_b_2253_){
_start:
{
lean_object* v_size_2254_; lean_object* v_buckets_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2298_; 
v_size_2254_ = lean_ctor_get(v_m_2251_, 0);
v_buckets_2255_ = lean_ctor_get(v_m_2251_, 1);
v_isSharedCheck_2298_ = !lean_is_exclusive(v_m_2251_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2257_ = v_m_2251_;
v_isShared_2258_ = v_isSharedCheck_2298_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_buckets_2255_);
lean_inc(v_size_2254_);
lean_dec(v_m_2251_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2298_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2259_; uint64_t v___x_2260_; uint64_t v___x_2261_; uint64_t v___x_2262_; uint64_t v_fold_2263_; uint64_t v___x_2264_; uint64_t v___x_2265_; uint64_t v___x_2266_; size_t v___x_2267_; size_t v___x_2268_; size_t v___x_2269_; size_t v___x_2270_; size_t v___x_2271_; lean_object* v_bkt_2272_; uint8_t v___x_2273_; 
v___x_2259_ = lean_array_get_size(v_buckets_2255_);
v___x_2260_ = l_Lean_Expr_hash(v_a_2252_);
v___x_2261_ = 32ULL;
v___x_2262_ = lean_uint64_shift_right(v___x_2260_, v___x_2261_);
v_fold_2263_ = lean_uint64_xor(v___x_2260_, v___x_2262_);
v___x_2264_ = 16ULL;
v___x_2265_ = lean_uint64_shift_right(v_fold_2263_, v___x_2264_);
v___x_2266_ = lean_uint64_xor(v_fold_2263_, v___x_2265_);
v___x_2267_ = lean_uint64_to_usize(v___x_2266_);
v___x_2268_ = lean_usize_of_nat(v___x_2259_);
v___x_2269_ = ((size_t)1ULL);
v___x_2270_ = lean_usize_sub(v___x_2268_, v___x_2269_);
v___x_2271_ = lean_usize_land(v___x_2267_, v___x_2270_);
v_bkt_2272_ = lean_array_uget_borrowed(v_buckets_2255_, v___x_2271_);
v___x_2273_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2252_, v_bkt_2272_);
if (v___x_2273_ == 0)
{
lean_object* v___x_2274_; lean_object* v_size_x27_2275_; lean_object* v___x_2276_; lean_object* v_buckets_x27_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v___x_2274_ = lean_unsigned_to_nat(1u);
v_size_x27_2275_ = lean_nat_add(v_size_2254_, v___x_2274_);
lean_dec(v_size_2254_);
lean_inc(v_bkt_2272_);
v___x_2276_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2276_, 0, v_a_2252_);
lean_ctor_set(v___x_2276_, 1, v_b_2253_);
lean_ctor_set(v___x_2276_, 2, v_bkt_2272_);
v_buckets_x27_2277_ = lean_array_uset(v_buckets_2255_, v___x_2271_, v___x_2276_);
v___x_2278_ = lean_unsigned_to_nat(4u);
v___x_2279_ = lean_nat_mul(v_size_x27_2275_, v___x_2278_);
v___x_2280_ = lean_unsigned_to_nat(3u);
v___x_2281_ = lean_nat_div(v___x_2279_, v___x_2280_);
lean_dec(v___x_2279_);
v___x_2282_ = lean_array_get_size(v_buckets_x27_2277_);
v___x_2283_ = lean_nat_dec_le(v___x_2281_, v___x_2282_);
lean_dec(v___x_2281_);
if (v___x_2283_ == 0)
{
lean_object* v_val_2284_; lean_object* v___x_2286_; 
v_val_2284_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_buckets_x27_2277_);
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 1, v_val_2284_);
lean_ctor_set(v___x_2257_, 0, v_size_x27_2275_);
v___x_2286_ = v___x_2257_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v_size_x27_2275_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v_val_2284_);
v___x_2286_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
return v___x_2286_;
}
}
else
{
lean_object* v___x_2289_; 
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 1, v_buckets_x27_2277_);
lean_ctor_set(v___x_2257_, 0, v_size_x27_2275_);
v___x_2289_ = v___x_2257_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_size_x27_2275_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v_buckets_x27_2277_);
v___x_2289_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
return v___x_2289_;
}
}
}
else
{
lean_object* v___x_2291_; lean_object* v_buckets_x27_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2296_; 
lean_inc(v_bkt_2272_);
v___x_2291_ = lean_box(0);
v_buckets_x27_2292_ = lean_array_uset(v_buckets_2255_, v___x_2271_, v___x_2291_);
v___x_2293_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2252_, v_b_2253_, v_bkt_2272_);
v___x_2294_ = lean_array_uset(v_buckets_x27_2292_, v___x_2271_, v___x_2293_);
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 1, v___x_2294_);
v___x_2296_ = v___x_2257_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_size_2254_);
lean_ctor_set(v_reuseFailAlloc_2297_, 1, v___x_2294_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(lean_object* v_a_2299_, lean_object* v_x_2300_){
_start:
{
if (lean_obj_tag(v_x_2300_) == 0)
{
lean_object* v___x_2301_; 
v___x_2301_ = lean_box(0);
return v___x_2301_;
}
else
{
lean_object* v_key_2302_; lean_object* v_value_2303_; lean_object* v_tail_2304_; uint8_t v___x_2305_; 
v_key_2302_ = lean_ctor_get(v_x_2300_, 0);
v_value_2303_ = lean_ctor_get(v_x_2300_, 1);
v_tail_2304_ = lean_ctor_get(v_x_2300_, 2);
v___x_2305_ = lean_expr_eqv(v_key_2302_, v_a_2299_);
if (v___x_2305_ == 0)
{
v_x_2300_ = v_tail_2304_;
goto _start;
}
else
{
lean_object* v___x_2307_; 
lean_inc(v_value_2303_);
v___x_2307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2307_, 0, v_value_2303_);
return v___x_2307_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg___boxed(lean_object* v_a_2308_, lean_object* v_x_2309_){
_start:
{
lean_object* v_res_2310_; 
v_res_2310_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2308_, v_x_2309_);
lean_dec(v_x_2309_);
lean_dec_ref(v_a_2308_);
return v_res_2310_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(lean_object* v_m_2311_, lean_object* v_a_2312_){
_start:
{
lean_object* v_buckets_2313_; lean_object* v___x_2314_; uint64_t v___x_2315_; uint64_t v___x_2316_; uint64_t v___x_2317_; uint64_t v_fold_2318_; uint64_t v___x_2319_; uint64_t v___x_2320_; uint64_t v___x_2321_; size_t v___x_2322_; size_t v___x_2323_; size_t v___x_2324_; size_t v___x_2325_; size_t v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v_buckets_2313_ = lean_ctor_get(v_m_2311_, 1);
v___x_2314_ = lean_array_get_size(v_buckets_2313_);
v___x_2315_ = l_Lean_Expr_hash(v_a_2312_);
v___x_2316_ = 32ULL;
v___x_2317_ = lean_uint64_shift_right(v___x_2315_, v___x_2316_);
v_fold_2318_ = lean_uint64_xor(v___x_2315_, v___x_2317_);
v___x_2319_ = 16ULL;
v___x_2320_ = lean_uint64_shift_right(v_fold_2318_, v___x_2319_);
v___x_2321_ = lean_uint64_xor(v_fold_2318_, v___x_2320_);
v___x_2322_ = lean_uint64_to_usize(v___x_2321_);
v___x_2323_ = lean_usize_of_nat(v___x_2314_);
v___x_2324_ = ((size_t)1ULL);
v___x_2325_ = lean_usize_sub(v___x_2323_, v___x_2324_);
v___x_2326_ = lean_usize_land(v___x_2322_, v___x_2325_);
v___x_2327_ = lean_array_uget_borrowed(v_buckets_2313_, v___x_2326_);
v___x_2328_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2312_, v___x_2327_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg___boxed(lean_object* v_m_2329_, lean_object* v_a_2330_){
_start:
{
lean_object* v_res_2331_; 
v_res_2331_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2329_, v_a_2330_);
lean_dec_ref(v_a_2330_);
lean_dec_ref(v_m_2329_);
return v_res_2331_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1(void){
_start:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2333_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_2334_ = lean_unsigned_to_nat(26u);
v___x_2335_ = lean_unsigned_to_nat(170u);
v___x_2336_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__0));
v___x_2337_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2338_ = l_mkPanicMessageWithDecl(v___x_2337_, v___x_2336_, v___x_2335_, v___x_2334_, v___x_2333_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData(lean_object* v_e_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_){
_start:
{
lean_object* v_e_x27_2344_; lean_object* v_visitedNames_2345_; lean_object* v_visitedLevels_2346_; lean_object* v_visitedExprs_2347_; lean_object* v_visitedConstants_2348_; lean_object* v_noMDataExprs_2349_; uint8_t v_exportMData_2350_; uint8_t v_exportUnsafe_2351_; uint8_t v_ignoreMissing_2352_; lean_object* v_recursorMap_2353_; lean_object* v_e_x27_2359_; lean_object* v___y_2360_; lean_object* v_visitedNames_2370_; lean_object* v_visitedLevels_2371_; lean_object* v_visitedExprs_2372_; lean_object* v_visitedConstants_2373_; lean_object* v_noMDataExprs_2374_; uint8_t v_exportMData_2375_; uint8_t v_exportUnsafe_2376_; uint8_t v_ignoreMissing_2377_; lean_object* v_recursorMap_2378_; lean_object* v___x_2379_; 
v_visitedNames_2370_ = lean_ctor_get(v_a_2341_, 0);
v_visitedLevels_2371_ = lean_ctor_get(v_a_2341_, 1);
v_visitedExprs_2372_ = lean_ctor_get(v_a_2341_, 2);
v_visitedConstants_2373_ = lean_ctor_get(v_a_2341_, 3);
v_noMDataExprs_2374_ = lean_ctor_get(v_a_2341_, 4);
v_exportMData_2375_ = lean_ctor_get_uint8(v_a_2341_, sizeof(void*)*6);
v_exportUnsafe_2376_ = lean_ctor_get_uint8(v_a_2341_, sizeof(void*)*6 + 1);
v_ignoreMissing_2377_ = lean_ctor_get_uint8(v_a_2341_, sizeof(void*)*6 + 2);
v_recursorMap_2378_ = lean_ctor_get(v_a_2341_, 5);
v___x_2379_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_noMDataExprs_2374_, v_e_2339_);
if (lean_obj_tag(v___x_2379_) == 1)
{
lean_object* v_val_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2388_; 
lean_dec_ref(v_e_2339_);
v_val_2380_ = lean_ctor_get(v___x_2379_, 0);
v_isSharedCheck_2388_ = !lean_is_exclusive(v___x_2379_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2382_ = v___x_2379_;
v_isShared_2383_ = v_isSharedCheck_2388_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_val_2380_);
lean_dec(v___x_2379_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2388_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2384_; lean_object* v___x_2386_; 
v___x_2384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2384_, 0, v_val_2380_);
lean_ctor_set(v___x_2384_, 1, v_a_2341_);
if (v_isShared_2383_ == 0)
{
lean_ctor_set_tag(v___x_2382_, 0);
lean_ctor_set(v___x_2382_, 0, v___x_2384_);
v___x_2386_ = v___x_2382_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v___x_2384_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
return v___x_2386_;
}
}
}
else
{
lean_dec(v___x_2379_);
switch(lean_obj_tag(v_e_2339_))
{
case 1:
{
lean_object* v___x_2389_; lean_object* v___x_2390_; 
v___x_2389_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
v___x_2390_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2389_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2390_) == 0)
{
lean_object* v_a_2391_; lean_object* v_fst_2392_; lean_object* v_snd_2393_; 
v_a_2391_ = lean_ctor_get(v___x_2390_, 0);
lean_inc(v_a_2391_);
lean_dec_ref_known(v___x_2390_, 1);
v_fst_2392_ = lean_ctor_get(v_a_2391_, 0);
lean_inc(v_fst_2392_);
v_snd_2393_ = lean_ctor_get(v_a_2391_, 1);
lean_inc(v_snd_2393_);
lean_dec(v_a_2391_);
v_e_x27_2359_ = v_fst_2392_;
v___y_2360_ = v_snd_2393_;
goto v___jp_2358_;
}
else
{
lean_dec_ref_known(v_e_2339_, 1);
return v___x_2390_;
}
}
case 2:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; 
v___x_2394_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1, &l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_removeMData___closed__1);
v___x_2395_ = l_panic___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__2(v___x_2394_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2395_) == 0)
{
lean_object* v_a_2396_; lean_object* v_fst_2397_; lean_object* v_snd_2398_; 
v_a_2396_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_a_2396_);
lean_dec_ref_known(v___x_2395_, 1);
v_fst_2397_ = lean_ctor_get(v_a_2396_, 0);
lean_inc(v_fst_2397_);
v_snd_2398_ = lean_ctor_get(v_a_2396_, 1);
lean_inc(v_snd_2398_);
lean_dec(v_a_2396_);
v_e_x27_2359_ = v_fst_2397_;
v___y_2360_ = v_snd_2398_;
goto v___jp_2358_;
}
else
{
lean_dec_ref_known(v_e_2339_, 1);
return v___x_2395_;
}
}
case 5:
{
lean_object* v_fn_2399_; lean_object* v_arg_2400_; lean_object* v___x_2401_; 
v_fn_2399_ = lean_ctor_get(v_e_2339_, 0);
v_arg_2400_ = lean_ctor_get(v_e_2339_, 1);
lean_inc_ref(v_fn_2399_);
v___x_2401_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_fn_2399_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2401_) == 0)
{
lean_object* v_a_2402_; lean_object* v_fst_2403_; lean_object* v_snd_2404_; lean_object* v___x_2405_; 
v_a_2402_ = lean_ctor_get(v___x_2401_, 0);
lean_inc(v_a_2402_);
lean_dec_ref_known(v___x_2401_, 1);
v_fst_2403_ = lean_ctor_get(v_a_2402_, 0);
lean_inc(v_fst_2403_);
v_snd_2404_ = lean_ctor_get(v_a_2402_, 1);
lean_inc(v_snd_2404_);
lean_dec(v_a_2402_);
lean_inc_ref(v_arg_2400_);
v___x_2405_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_arg_2400_, v_a_2340_, v_snd_2404_);
if (lean_obj_tag(v___x_2405_) == 0)
{
lean_object* v_a_2406_; lean_object* v_fst_2407_; lean_object* v_snd_2408_; size_t v___x_2409_; size_t v___x_2410_; uint8_t v___x_2411_; 
v_a_2406_ = lean_ctor_get(v___x_2405_, 0);
lean_inc(v_a_2406_);
lean_dec_ref_known(v___x_2405_, 1);
v_fst_2407_ = lean_ctor_get(v_a_2406_, 0);
lean_inc(v_fst_2407_);
v_snd_2408_ = lean_ctor_get(v_a_2406_, 1);
lean_inc(v_snd_2408_);
lean_dec(v_a_2406_);
v___x_2409_ = lean_ptr_addr(v_fn_2399_);
v___x_2410_ = lean_ptr_addr(v_fst_2403_);
v___x_2411_ = lean_usize_dec_eq(v___x_2409_, v___x_2410_);
if (v___x_2411_ == 0)
{
lean_object* v___x_2412_; 
v___x_2412_ = l_Lean_Expr_app___override(v_fst_2403_, v_fst_2407_);
v_e_x27_2359_ = v___x_2412_;
v___y_2360_ = v_snd_2408_;
goto v___jp_2358_;
}
else
{
size_t v___x_2413_; size_t v___x_2414_; uint8_t v___x_2415_; 
v___x_2413_ = lean_ptr_addr(v_arg_2400_);
v___x_2414_ = lean_ptr_addr(v_fst_2407_);
v___x_2415_ = lean_usize_dec_eq(v___x_2413_, v___x_2414_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; 
v___x_2416_ = l_Lean_Expr_app___override(v_fst_2403_, v_fst_2407_);
v_e_x27_2359_ = v___x_2416_;
v___y_2360_ = v_snd_2408_;
goto v___jp_2358_;
}
else
{
lean_dec(v_fst_2407_);
lean_dec(v_fst_2403_);
lean_inc_ref(v_e_2339_);
v_e_x27_2359_ = v_e_2339_;
v___y_2360_ = v_snd_2408_;
goto v___jp_2358_;
}
}
}
else
{
lean_dec(v_fst_2403_);
lean_dec_ref_known(v_e_2339_, 2);
return v___x_2405_;
}
}
else
{
lean_dec_ref_known(v_e_2339_, 2);
return v___x_2401_;
}
}
case 6:
{
lean_object* v_binderName_2417_; lean_object* v_binderType_2418_; lean_object* v_body_2419_; uint8_t v_binderInfo_2420_; lean_object* v___x_2421_; 
v_binderName_2417_ = lean_ctor_get(v_e_2339_, 0);
v_binderType_2418_ = lean_ctor_get(v_e_2339_, 1);
v_body_2419_ = lean_ctor_get(v_e_2339_, 2);
v_binderInfo_2420_ = lean_ctor_get_uint8(v_e_2339_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2418_);
v___x_2421_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2418_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2421_) == 0)
{
lean_object* v_a_2422_; lean_object* v_fst_2423_; lean_object* v_snd_2424_; lean_object* v___x_2425_; 
v_a_2422_ = lean_ctor_get(v___x_2421_, 0);
lean_inc(v_a_2422_);
lean_dec_ref_known(v___x_2421_, 1);
v_fst_2423_ = lean_ctor_get(v_a_2422_, 0);
lean_inc(v_fst_2423_);
v_snd_2424_ = lean_ctor_get(v_a_2422_, 1);
lean_inc(v_snd_2424_);
lean_dec(v_a_2422_);
lean_inc_ref(v_body_2419_);
v___x_2425_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2419_, v_a_2340_, v_snd_2424_);
if (lean_obj_tag(v___x_2425_) == 0)
{
lean_object* v_a_2426_; lean_object* v_fst_2427_; lean_object* v_snd_2428_; size_t v___x_2429_; size_t v___x_2430_; uint8_t v___x_2431_; 
v_a_2426_ = lean_ctor_get(v___x_2425_, 0);
lean_inc(v_a_2426_);
lean_dec_ref_known(v___x_2425_, 1);
v_fst_2427_ = lean_ctor_get(v_a_2426_, 0);
lean_inc(v_fst_2427_);
v_snd_2428_ = lean_ctor_get(v_a_2426_, 1);
lean_inc(v_snd_2428_);
lean_dec(v_a_2426_);
v___x_2429_ = lean_ptr_addr(v_binderType_2418_);
v___x_2430_ = lean_ptr_addr(v_fst_2423_);
v___x_2431_ = lean_usize_dec_eq(v___x_2429_, v___x_2430_);
if (v___x_2431_ == 0)
{
lean_object* v___x_2432_; 
lean_inc(v_binderName_2417_);
v___x_2432_ = l_Lean_Expr_lam___override(v_binderName_2417_, v_fst_2423_, v_fst_2427_, v_binderInfo_2420_);
v_e_x27_2359_ = v___x_2432_;
v___y_2360_ = v_snd_2428_;
goto v___jp_2358_;
}
else
{
size_t v___x_2433_; size_t v___x_2434_; uint8_t v___x_2435_; 
v___x_2433_ = lean_ptr_addr(v_body_2419_);
v___x_2434_ = lean_ptr_addr(v_fst_2427_);
v___x_2435_ = lean_usize_dec_eq(v___x_2433_, v___x_2434_);
if (v___x_2435_ == 0)
{
lean_object* v___x_2436_; 
lean_inc(v_binderName_2417_);
v___x_2436_ = l_Lean_Expr_lam___override(v_binderName_2417_, v_fst_2423_, v_fst_2427_, v_binderInfo_2420_);
v_e_x27_2359_ = v___x_2436_;
v___y_2360_ = v_snd_2428_;
goto v___jp_2358_;
}
else
{
uint8_t v___x_2437_; 
v___x_2437_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2420_, v_binderInfo_2420_);
if (v___x_2437_ == 0)
{
lean_object* v___x_2438_; 
lean_inc(v_binderName_2417_);
v___x_2438_ = l_Lean_Expr_lam___override(v_binderName_2417_, v_fst_2423_, v_fst_2427_, v_binderInfo_2420_);
v_e_x27_2359_ = v___x_2438_;
v___y_2360_ = v_snd_2428_;
goto v___jp_2358_;
}
else
{
lean_dec(v_fst_2427_);
lean_dec(v_fst_2423_);
lean_inc_ref(v_e_2339_);
v_e_x27_2359_ = v_e_2339_;
v___y_2360_ = v_snd_2428_;
goto v___jp_2358_;
}
}
}
}
else
{
lean_dec(v_fst_2423_);
lean_dec_ref_known(v_e_2339_, 3);
return v___x_2425_;
}
}
else
{
lean_dec_ref_known(v_e_2339_, 3);
return v___x_2421_;
}
}
case 7:
{
lean_object* v_binderName_2439_; lean_object* v_binderType_2440_; lean_object* v_body_2441_; uint8_t v_binderInfo_2442_; lean_object* v___x_2443_; 
v_binderName_2439_ = lean_ctor_get(v_e_2339_, 0);
v_binderType_2440_ = lean_ctor_get(v_e_2339_, 1);
v_body_2441_ = lean_ctor_get(v_e_2339_, 2);
v_binderInfo_2442_ = lean_ctor_get_uint8(v_e_2339_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2440_);
v___x_2443_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_binderType_2440_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2443_) == 0)
{
lean_object* v_a_2444_; lean_object* v_fst_2445_; lean_object* v_snd_2446_; lean_object* v___x_2447_; 
v_a_2444_ = lean_ctor_get(v___x_2443_, 0);
lean_inc(v_a_2444_);
lean_dec_ref_known(v___x_2443_, 1);
v_fst_2445_ = lean_ctor_get(v_a_2444_, 0);
lean_inc(v_fst_2445_);
v_snd_2446_ = lean_ctor_get(v_a_2444_, 1);
lean_inc(v_snd_2446_);
lean_dec(v_a_2444_);
lean_inc_ref(v_body_2441_);
v___x_2447_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2441_, v_a_2340_, v_snd_2446_);
if (lean_obj_tag(v___x_2447_) == 0)
{
lean_object* v_a_2448_; lean_object* v_fst_2449_; lean_object* v_snd_2450_; size_t v___x_2451_; size_t v___x_2452_; uint8_t v___x_2453_; 
v_a_2448_ = lean_ctor_get(v___x_2447_, 0);
lean_inc(v_a_2448_);
lean_dec_ref_known(v___x_2447_, 1);
v_fst_2449_ = lean_ctor_get(v_a_2448_, 0);
lean_inc(v_fst_2449_);
v_snd_2450_ = lean_ctor_get(v_a_2448_, 1);
lean_inc(v_snd_2450_);
lean_dec(v_a_2448_);
v___x_2451_ = lean_ptr_addr(v_binderType_2440_);
v___x_2452_ = lean_ptr_addr(v_fst_2445_);
v___x_2453_ = lean_usize_dec_eq(v___x_2451_, v___x_2452_);
if (v___x_2453_ == 0)
{
lean_object* v___x_2454_; 
lean_inc(v_binderName_2439_);
v___x_2454_ = l_Lean_Expr_forallE___override(v_binderName_2439_, v_fst_2445_, v_fst_2449_, v_binderInfo_2442_);
v_e_x27_2359_ = v___x_2454_;
v___y_2360_ = v_snd_2450_;
goto v___jp_2358_;
}
else
{
size_t v___x_2455_; size_t v___x_2456_; uint8_t v___x_2457_; 
v___x_2455_ = lean_ptr_addr(v_body_2441_);
v___x_2456_ = lean_ptr_addr(v_fst_2449_);
v___x_2457_ = lean_usize_dec_eq(v___x_2455_, v___x_2456_);
if (v___x_2457_ == 0)
{
lean_object* v___x_2458_; 
lean_inc(v_binderName_2439_);
v___x_2458_ = l_Lean_Expr_forallE___override(v_binderName_2439_, v_fst_2445_, v_fst_2449_, v_binderInfo_2442_);
v_e_x27_2359_ = v___x_2458_;
v___y_2360_ = v_snd_2450_;
goto v___jp_2358_;
}
else
{
uint8_t v___x_2459_; 
v___x_2459_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2442_, v_binderInfo_2442_);
if (v___x_2459_ == 0)
{
lean_object* v___x_2460_; 
lean_inc(v_binderName_2439_);
v___x_2460_ = l_Lean_Expr_forallE___override(v_binderName_2439_, v_fst_2445_, v_fst_2449_, v_binderInfo_2442_);
v_e_x27_2359_ = v___x_2460_;
v___y_2360_ = v_snd_2450_;
goto v___jp_2358_;
}
else
{
lean_dec(v_fst_2449_);
lean_dec(v_fst_2445_);
lean_inc_ref(v_e_2339_);
v_e_x27_2359_ = v_e_2339_;
v___y_2360_ = v_snd_2450_;
goto v___jp_2358_;
}
}
}
}
else
{
lean_dec(v_fst_2445_);
lean_dec_ref_known(v_e_2339_, 3);
return v___x_2447_;
}
}
else
{
lean_dec_ref_known(v_e_2339_, 3);
return v___x_2443_;
}
}
case 8:
{
lean_object* v_declName_2461_; lean_object* v_type_2462_; lean_object* v_value_2463_; lean_object* v_body_2464_; uint8_t v_nondep_2465_; lean_object* v___x_2466_; 
v_declName_2461_ = lean_ctor_get(v_e_2339_, 0);
v_type_2462_ = lean_ctor_get(v_e_2339_, 1);
v_value_2463_ = lean_ctor_get(v_e_2339_, 2);
v_body_2464_ = lean_ctor_get(v_e_2339_, 3);
v_nondep_2465_ = lean_ctor_get_uint8(v_e_2339_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2462_);
v___x_2466_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_type_2462_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2466_) == 0)
{
lean_object* v_a_2467_; lean_object* v_fst_2468_; lean_object* v_snd_2469_; lean_object* v___x_2470_; 
v_a_2467_ = lean_ctor_get(v___x_2466_, 0);
lean_inc(v_a_2467_);
lean_dec_ref_known(v___x_2466_, 1);
v_fst_2468_ = lean_ctor_get(v_a_2467_, 0);
lean_inc(v_fst_2468_);
v_snd_2469_ = lean_ctor_get(v_a_2467_, 1);
lean_inc(v_snd_2469_);
lean_dec(v_a_2467_);
lean_inc_ref(v_value_2463_);
v___x_2470_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_value_2463_, v_a_2340_, v_snd_2469_);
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
lean_inc_ref(v_body_2464_);
v___x_2474_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_body_2464_, v_a_2340_, v_snd_2473_);
if (lean_obj_tag(v___x_2474_) == 0)
{
lean_object* v_a_2475_; lean_object* v_fst_2476_; lean_object* v_snd_2477_; uint8_t v___x_2478_; size_t v___x_2479_; size_t v___x_2480_; uint8_t v___x_2481_; 
v_a_2475_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_a_2475_);
lean_dec_ref_known(v___x_2474_, 1);
v_fst_2476_ = lean_ctor_get(v_a_2475_, 0);
lean_inc(v_fst_2476_);
v_snd_2477_ = lean_ctor_get(v_a_2475_, 1);
lean_inc(v_snd_2477_);
lean_dec(v_a_2475_);
v___x_2478_ = 0;
v___x_2479_ = lean_ptr_addr(v_type_2462_);
v___x_2480_ = lean_ptr_addr(v_fst_2468_);
v___x_2481_ = lean_usize_dec_eq(v___x_2479_, v___x_2480_);
if (v___x_2481_ == 0)
{
lean_object* v___x_2482_; 
lean_inc(v_declName_2461_);
v___x_2482_ = l_Lean_Expr_letE___override(v_declName_2461_, v_fst_2468_, v_fst_2472_, v_fst_2476_, v___x_2478_);
v_e_x27_2359_ = v___x_2482_;
v___y_2360_ = v_snd_2477_;
goto v___jp_2358_;
}
else
{
size_t v___x_2483_; size_t v___x_2484_; uint8_t v___x_2485_; 
v___x_2483_ = lean_ptr_addr(v_value_2463_);
v___x_2484_ = lean_ptr_addr(v_fst_2472_);
v___x_2485_ = lean_usize_dec_eq(v___x_2483_, v___x_2484_);
if (v___x_2485_ == 0)
{
lean_object* v___x_2486_; 
lean_inc(v_declName_2461_);
v___x_2486_ = l_Lean_Expr_letE___override(v_declName_2461_, v_fst_2468_, v_fst_2472_, v_fst_2476_, v___x_2478_);
v_e_x27_2359_ = v___x_2486_;
v___y_2360_ = v_snd_2477_;
goto v___jp_2358_;
}
else
{
size_t v___x_2487_; size_t v___x_2488_; uint8_t v___x_2489_; 
v___x_2487_ = lean_ptr_addr(v_body_2464_);
v___x_2488_ = lean_ptr_addr(v_fst_2476_);
v___x_2489_ = lean_usize_dec_eq(v___x_2487_, v___x_2488_);
if (v___x_2489_ == 0)
{
lean_object* v___x_2490_; 
lean_inc(v_declName_2461_);
v___x_2490_ = l_Lean_Expr_letE___override(v_declName_2461_, v_fst_2468_, v_fst_2472_, v_fst_2476_, v___x_2478_);
v_e_x27_2359_ = v___x_2490_;
v___y_2360_ = v_snd_2477_;
goto v___jp_2358_;
}
else
{
if (v_nondep_2465_ == 0)
{
lean_dec(v_fst_2476_);
lean_dec(v_fst_2472_);
lean_dec(v_fst_2468_);
lean_inc_ref(v_e_2339_);
v_e_x27_2359_ = v_e_2339_;
v___y_2360_ = v_snd_2477_;
goto v___jp_2358_;
}
else
{
lean_object* v___x_2491_; 
lean_inc(v_declName_2461_);
v___x_2491_ = l_Lean_Expr_letE___override(v_declName_2461_, v_fst_2468_, v_fst_2472_, v_fst_2476_, v___x_2478_);
v_e_x27_2359_ = v___x_2491_;
v___y_2360_ = v_snd_2477_;
goto v___jp_2358_;
}
}
}
}
}
else
{
lean_dec(v_fst_2472_);
lean_dec(v_fst_2468_);
lean_dec_ref_known(v_e_2339_, 4);
return v___x_2474_;
}
}
else
{
lean_dec(v_fst_2468_);
lean_dec_ref_known(v_e_2339_, 4);
return v___x_2470_;
}
}
else
{
lean_dec_ref_known(v_e_2339_, 4);
return v___x_2466_;
}
}
case 10:
{
lean_object* v_expr_2492_; lean_object* v___x_2493_; 
v_expr_2492_ = lean_ctor_get(v_e_2339_, 1);
lean_inc_ref(v_expr_2492_);
v___x_2493_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_expr_2492_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2493_) == 0)
{
lean_object* v_a_2494_; lean_object* v_fst_2495_; lean_object* v_snd_2496_; 
v_a_2494_ = lean_ctor_get(v___x_2493_, 0);
lean_inc(v_a_2494_);
lean_dec_ref_known(v___x_2493_, 1);
v_fst_2495_ = lean_ctor_get(v_a_2494_, 0);
lean_inc(v_fst_2495_);
v_snd_2496_ = lean_ctor_get(v_a_2494_, 1);
lean_inc(v_snd_2496_);
lean_dec(v_a_2494_);
v_e_x27_2359_ = v_fst_2495_;
v___y_2360_ = v_snd_2496_;
goto v___jp_2358_;
}
else
{
lean_dec_ref_known(v_e_2339_, 2);
return v___x_2493_;
}
}
case 11:
{
lean_object* v_typeName_2497_; lean_object* v_idx_2498_; lean_object* v_struct_2499_; lean_object* v___x_2500_; 
v_typeName_2497_ = lean_ctor_get(v_e_2339_, 0);
v_idx_2498_ = lean_ctor_get(v_e_2339_, 1);
v_struct_2499_ = lean_ctor_get(v_e_2339_, 2);
lean_inc_ref(v_struct_2499_);
v___x_2500_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_struct_2499_, v_a_2340_, v_a_2341_);
if (lean_obj_tag(v___x_2500_) == 0)
{
lean_object* v_a_2501_; lean_object* v_fst_2502_; lean_object* v_snd_2503_; size_t v___x_2504_; size_t v___x_2505_; uint8_t v___x_2506_; 
v_a_2501_ = lean_ctor_get(v___x_2500_, 0);
lean_inc(v_a_2501_);
lean_dec_ref_known(v___x_2500_, 1);
v_fst_2502_ = lean_ctor_get(v_a_2501_, 0);
lean_inc(v_fst_2502_);
v_snd_2503_ = lean_ctor_get(v_a_2501_, 1);
lean_inc(v_snd_2503_);
lean_dec(v_a_2501_);
v___x_2504_ = lean_ptr_addr(v_struct_2499_);
v___x_2505_ = lean_ptr_addr(v_fst_2502_);
v___x_2506_ = lean_usize_dec_eq(v___x_2504_, v___x_2505_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; 
lean_inc(v_idx_2498_);
lean_inc(v_typeName_2497_);
v___x_2507_ = l_Lean_Expr_proj___override(v_typeName_2497_, v_idx_2498_, v_fst_2502_);
v_e_x27_2359_ = v___x_2507_;
v___y_2360_ = v_snd_2503_;
goto v___jp_2358_;
}
else
{
lean_dec(v_fst_2502_);
lean_inc_ref(v_e_2339_);
v_e_x27_2359_ = v_e_2339_;
v___y_2360_ = v_snd_2503_;
goto v___jp_2358_;
}
}
else
{
lean_dec_ref_known(v_e_2339_, 3);
return v___x_2500_;
}
}
default: 
{
lean_inc(v_recursorMap_2378_);
lean_inc_ref(v_noMDataExprs_2374_);
lean_inc_ref(v_visitedConstants_2373_);
lean_inc_ref(v_visitedExprs_2372_);
lean_inc_ref(v_visitedLevels_2371_);
lean_inc_ref(v_visitedNames_2370_);
lean_dec_ref(v_a_2341_);
lean_inc_ref(v_e_2339_);
v_e_x27_2344_ = v_e_2339_;
v_visitedNames_2345_ = v_visitedNames_2370_;
v_visitedLevels_2346_ = v_visitedLevels_2371_;
v_visitedExprs_2347_ = v_visitedExprs_2372_;
v_visitedConstants_2348_ = v_visitedConstants_2373_;
v_noMDataExprs_2349_ = v_noMDataExprs_2374_;
v_exportMData_2350_ = v_exportMData_2375_;
v_exportUnsafe_2351_ = v_exportUnsafe_2376_;
v_ignoreMissing_2352_ = v_ignoreMissing_2377_;
v_recursorMap_2353_ = v_recursorMap_2378_;
goto v___jp_2343_;
}
}
}
v___jp_2343_:
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; 
lean_inc_ref(v_e_x27_2344_);
v___x_2354_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_noMDataExprs_2349_, v_e_2339_, v_e_x27_2344_);
v___x_2355_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2355_, 0, v_visitedNames_2345_);
lean_ctor_set(v___x_2355_, 1, v_visitedLevels_2346_);
lean_ctor_set(v___x_2355_, 2, v_visitedExprs_2347_);
lean_ctor_set(v___x_2355_, 3, v_visitedConstants_2348_);
lean_ctor_set(v___x_2355_, 4, v___x_2354_);
lean_ctor_set(v___x_2355_, 5, v_recursorMap_2353_);
lean_ctor_set_uint8(v___x_2355_, sizeof(void*)*6, v_exportMData_2350_);
lean_ctor_set_uint8(v___x_2355_, sizeof(void*)*6 + 1, v_exportUnsafe_2351_);
lean_ctor_set_uint8(v___x_2355_, sizeof(void*)*6 + 2, v_ignoreMissing_2352_);
v___x_2356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2356_, 0, v_e_x27_2344_);
lean_ctor_set(v___x_2356_, 1, v___x_2355_);
v___x_2357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2357_, 0, v___x_2356_);
return v___x_2357_;
}
v___jp_2358_:
{
lean_object* v_visitedNames_2361_; lean_object* v_visitedLevels_2362_; lean_object* v_visitedExprs_2363_; lean_object* v_visitedConstants_2364_; lean_object* v_noMDataExprs_2365_; uint8_t v_exportMData_2366_; uint8_t v_exportUnsafe_2367_; uint8_t v_ignoreMissing_2368_; lean_object* v_recursorMap_2369_; 
v_visitedNames_2361_ = lean_ctor_get(v___y_2360_, 0);
lean_inc_ref(v_visitedNames_2361_);
v_visitedLevels_2362_ = lean_ctor_get(v___y_2360_, 1);
lean_inc_ref(v_visitedLevels_2362_);
v_visitedExprs_2363_ = lean_ctor_get(v___y_2360_, 2);
lean_inc_ref(v_visitedExprs_2363_);
v_visitedConstants_2364_ = lean_ctor_get(v___y_2360_, 3);
lean_inc_ref(v_visitedConstants_2364_);
v_noMDataExprs_2365_ = lean_ctor_get(v___y_2360_, 4);
lean_inc_ref(v_noMDataExprs_2365_);
v_exportMData_2366_ = lean_ctor_get_uint8(v___y_2360_, sizeof(void*)*6);
v_exportUnsafe_2367_ = lean_ctor_get_uint8(v___y_2360_, sizeof(void*)*6 + 1);
v_ignoreMissing_2368_ = lean_ctor_get_uint8(v___y_2360_, sizeof(void*)*6 + 2);
v_recursorMap_2369_ = lean_ctor_get(v___y_2360_, 5);
lean_inc(v_recursorMap_2369_);
lean_dec_ref(v___y_2360_);
v_e_x27_2344_ = v_e_x27_2359_;
v_visitedNames_2345_ = v_visitedNames_2361_;
v_visitedLevels_2346_ = v_visitedLevels_2362_;
v_visitedExprs_2347_ = v_visitedExprs_2363_;
v_visitedConstants_2348_ = v_visitedConstants_2364_;
v_noMDataExprs_2349_ = v_noMDataExprs_2365_;
v_exportMData_2350_ = v_exportMData_2366_;
v_exportUnsafe_2351_ = v_exportUnsafe_2367_;
v_ignoreMissing_2352_ = v_ignoreMissing_2368_;
v_recursorMap_2353_ = v_recursorMap_2369_;
goto v___jp_2343_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_removeMData___boxed(lean_object* v_e_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_2508_, v_a_2509_, v_a_2510_);
lean_dec_ref(v_a_2509_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0(lean_object* v_00_u03b2_2513_, lean_object* v_m_2514_, lean_object* v_a_2515_, lean_object* v_b_2516_){
_start:
{
lean_object* v___x_2517_; 
v___x_2517_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_m_2514_, v_a_2515_, v_b_2516_);
return v___x_2517_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(lean_object* v_00_u03b2_2518_, lean_object* v_m_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v___x_2521_; 
v___x_2521_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_m_2519_, v_a_2520_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___boxed(lean_object* v_00_u03b2_2522_, lean_object* v_m_2523_, lean_object* v_a_2524_){
_start:
{
lean_object* v_res_2525_; 
v_res_2525_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1(v_00_u03b2_2522_, v_m_2523_, v_a_2524_);
lean_dec_ref(v_a_2524_);
lean_dec_ref(v_m_2523_);
return v_res_2525_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(lean_object* v_00_u03b2_2526_, lean_object* v_a_2527_, lean_object* v_x_2528_){
_start:
{
uint8_t v___x_2529_; 
v___x_2529_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___redArg(v_a_2527_, v_x_2528_);
return v___x_2529_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2530_, lean_object* v_a_2531_, lean_object* v_x_2532_){
_start:
{
uint8_t v_res_2533_; lean_object* v_r_2534_; 
v_res_2533_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__0(v_00_u03b2_2530_, v_a_2531_, v_x_2532_);
lean_dec(v_x_2532_);
lean_dec_ref(v_a_2531_);
v_r_2534_ = lean_box(v_res_2533_);
return v_r_2534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1(lean_object* v_00_u03b2_2535_, lean_object* v_data_2536_){
_start:
{
lean_object* v___x_2537_; 
v___x_2537_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1___redArg(v_data_2536_);
return v___x_2537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2(lean_object* v_00_u03b2_2538_, lean_object* v_a_2539_, lean_object* v_b_2540_, lean_object* v_x_2541_){
_start:
{
lean_object* v___x_2542_; 
v___x_2542_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__2___redArg(v_a_2539_, v_b_2540_, v_x_2541_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(lean_object* v_00_u03b2_2543_, lean_object* v_a_2544_, lean_object* v_x_2545_){
_start:
{
lean_object* v___x_2546_; 
v___x_2546_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___redArg(v_a_2544_, v_x_2545_);
return v___x_2546_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2547_, lean_object* v_a_2548_, lean_object* v_x_2549_){
_start:
{
lean_object* v_res_2550_; 
v_res_2550_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1_spec__4(v_00_u03b2_2547_, v_a_2548_, v_x_2549_);
lean_dec(v_x_2549_);
lean_dec_ref(v_a_2548_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2551_, lean_object* v_i_2552_, lean_object* v_source_2553_, lean_object* v_target_2554_){
_start:
{
lean_object* v___x_2555_; 
v___x_2555_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3___redArg(v_i_2552_, v_source_2553_, v_target_2554_);
return v___x_2555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2556_, lean_object* v_x_2557_, lean_object* v_x_2558_){
_start:
{
lean_object* v___x_2559_; 
v___x_2559_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0_spec__1_spec__3_spec__5___redArg(v_x_2557_, v_x_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(lean_object* v_d_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_){
_start:
{
lean_object* v_out_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; 
v_out_2564_ = lean_ctor_get(v_a_2561_, 1);
v___x_2565_ = lean_st_ref_take(v_out_2564_);
v___x_2566_ = l_LeanExport_Scan_writeDeclLine(v_d_2560_, v___x_2565_);
v___x_2567_ = lean_st_ref_put(v_out_2564_, v___x_2566_);
v___x_2568_ = lean_st_ref_get(v_out_2564_);
v___x_2569_ = lean_unsigned_to_nat(1048576u);
v___x_2570_ = lean_byte_array_size(v___x_2568_);
lean_dec(v___x_2568_);
v___x_2571_ = lean_nat_dec_le(v___x_2569_, v___x_2570_);
if (v___x_2571_ == 0)
{
lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2572_ = lean_box(0);
v___x_2573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2573_, 0, v___x_2572_);
lean_ctor_set(v___x_2573_, 1, v_a_2562_);
v___x_2574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2573_);
return v___x_2574_;
}
else
{
lean_object* v___x_2575_; 
v___x_2575_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_2564_);
if (lean_obj_tag(v___x_2575_) == 0)
{
lean_object* v_a_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2584_; 
v_a_2576_ = lean_ctor_get(v___x_2575_, 0);
v_isSharedCheck_2584_ = !lean_is_exclusive(v___x_2575_);
if (v_isSharedCheck_2584_ == 0)
{
v___x_2578_ = v___x_2575_;
v_isShared_2579_ = v_isSharedCheck_2584_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_a_2576_);
lean_dec(v___x_2575_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2584_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
lean_object* v___x_2580_; lean_object* v___x_2582_; 
v___x_2580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2580_, 0, v_a_2576_);
lean_ctor_set(v___x_2580_, 1, v_a_2562_);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 0, v___x_2580_);
v___x_2582_ = v___x_2578_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v___x_2580_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
}
else
{
lean_object* v_a_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2592_; 
lean_dec_ref(v_a_2562_);
v_a_2585_ = lean_ctor_get(v___x_2575_, 0);
v_isSharedCheck_2592_ = !lean_is_exclusive(v___x_2575_);
if (v_isSharedCheck_2592_ == 0)
{
v___x_2587_ = v___x_2575_;
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_a_2585_);
lean_dec(v___x_2575_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v___x_2590_; 
if (v_isShared_2588_ == 0)
{
v___x_2590_ = v___x_2587_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v_a_2585_);
v___x_2590_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
return v___x_2590_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj___boxed(lean_object* v_d_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_){
_start:
{
lean_object* v_res_2597_; 
v_res_2597_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v_d_2593_, v_a_2594_, v_a_2595_);
lean_dec_ref(v_a_2594_);
return v_res_2597_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24(lean_object* v_msg_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
lean_object* v___x_2602_; lean_object* v___f_2603_; lean_object* v___f_2604_; lean_object* v___f_2605_; lean_object* v___f_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___f_2615_; lean_object* v___x_116568__overap_2616_; lean_object* v___x_2617_; 
v___x_2602_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2603_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2603_, 0, v___x_2602_);
v___f_2604_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2604_, 0, v___x_2602_);
v___f_2605_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2605_, 0, v___x_2602_);
v___f_2606_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2606_, 0, v___x_2602_);
v___x_2607_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2607_, 0, lean_box(0));
lean_closure_set(v___x_2607_, 1, lean_box(0));
lean_closure_set(v___x_2607_, 2, v___x_2602_);
v___x_2608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2608_, 0, v___x_2607_);
lean_ctor_set(v___x_2608_, 1, v___f_2603_);
v___x_2609_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2609_, 0, lean_box(0));
lean_closure_set(v___x_2609_, 1, lean_box(0));
lean_closure_set(v___x_2609_, 2, v___x_2602_);
v___x_2610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2608_);
lean_ctor_set(v___x_2610_, 1, v___x_2609_);
lean_ctor_set(v___x_2610_, 2, v___f_2604_);
lean_ctor_set(v___x_2610_, 3, v___f_2605_);
lean_ctor_set(v___x_2610_, 4, v___f_2606_);
v___x_2611_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2611_, 0, lean_box(0));
lean_closure_set(v___x_2611_, 1, lean_box(0));
lean_closure_set(v___x_2611_, 2, v___x_2602_);
v___x_2612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2610_);
lean_ctor_set(v___x_2612_, 1, v___x_2611_);
v___x_2613_ = ((lean_object*)(l___private_LeanExport_Basic_0__instInhabitedExprRec));
v___x_2614_ = l_instInhabitedOfMonad___redArg(v___x_2612_, v___x_2613_);
v___f_2615_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2615_, 0, v___x_2614_);
v___x_116568__overap_2616_ = lean_panic_fn_borrowed(v___f_2615_, v_msg_2598_);
lean_dec_ref(v___f_2615_);
lean_inc_ref(v___y_2599_);
v___x_2617_ = lean_apply_3(v___x_116568__overap_2616_, v___y_2599_, v___y_2600_, lean_box(0));
return v___x_2617_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpExprAux_spec__24___boxed(lean_object* v_msg_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
lean_object* v_res_2622_; 
v_res_2622_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v_msg_2618_, v___y_2619_, v___y_2620_);
lean_dec_ref(v___y_2619_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4(lean_object* v_msg_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v___x_2627_; lean_object* v___f_2628_; lean_object* v___f_2629_; lean_object* v___f_2630_; lean_object* v___f_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___f_2640_; lean_object* v___x_109115__overap_2641_; lean_object* v___x_2642_; 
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
v___x_2638_ = lean_box(0);
v___x_2639_ = l_instInhabitedOfMonad___redArg(v___x_2637_, v___x_2638_);
v___f_2640_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2640_, 0, v___x_2639_);
v___x_109115__overap_2641_ = lean_panic_fn_borrowed(v___f_2640_, v_msg_2623_);
lean_dec_ref(v___f_2640_);
lean_inc_ref(v___y_2624_);
v___x_2642_ = lean_apply_3(v___x_109115__overap_2641_, v___y_2624_, v___y_2625_, lean_box(0));
return v___x_2642_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__4___boxed(lean_object* v_msg_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v_msg_2643_, v___y_2644_, v___y_2645_);
lean_dec_ref(v___y_2644_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__5(lean_object* v_msg_2648_){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2649_ = l_Lean_instInhabitedConstantInfo_default;
v___x_2650_ = lean_panic_fn_borrowed(v___x_2649_, v_msg_2648_);
return v___x_2650_;
}
}
static lean_object* _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2651_; 
v___x_2651_ = l_Array_instInhabited___redArg();
return v___x_2651_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3(lean_object* v_msg_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v___x_2656_; lean_object* v___f_2657_; lean_object* v___f_2658_; lean_object* v___f_2659_; lean_object* v___f_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___f_2670_; lean_object* v___x_109103__overap_2671_; lean_object* v___x_2672_; 
v___x_2656_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2657_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2657_, 0, v___x_2656_);
v___f_2658_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2658_, 0, v___x_2656_);
v___f_2659_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2659_, 0, v___x_2656_);
v___f_2660_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2660_, 0, v___x_2656_);
v___x_2661_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2661_, 0, lean_box(0));
lean_closure_set(v___x_2661_, 1, lean_box(0));
lean_closure_set(v___x_2661_, 2, v___x_2656_);
v___x_2662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2661_);
lean_ctor_set(v___x_2662_, 1, v___f_2657_);
v___x_2663_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2663_, 0, lean_box(0));
lean_closure_set(v___x_2663_, 1, lean_box(0));
lean_closure_set(v___x_2663_, 2, v___x_2656_);
v___x_2664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2662_);
lean_ctor_set(v___x_2664_, 1, v___x_2663_);
lean_ctor_set(v___x_2664_, 2, v___f_2658_);
lean_ctor_set(v___x_2664_, 3, v___f_2659_);
lean_ctor_set(v___x_2664_, 4, v___f_2660_);
v___x_2665_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2665_, 0, lean_box(0));
lean_closure_set(v___x_2665_, 1, lean_box(0));
lean_closure_set(v___x_2665_, 2, v___x_2656_);
v___x_2666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2666_, 0, v___x_2664_);
lean_ctor_set(v___x_2666_, 1, v___x_2665_);
v___x_2667_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2668_, 0, v___x_2667_);
v___x_2669_ = l_instInhabitedOfMonad___redArg(v___x_2666_, v___x_2668_);
v___f_2670_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2670_, 0, v___x_2669_);
v___x_109103__overap_2671_ = lean_panic_fn_borrowed(v___f_2670_, v_msg_2652_);
lean_dec_ref(v___f_2670_);
lean_inc_ref(v___y_2653_);
v___x_2672_ = lean_apply_3(v___x_109103__overap_2671_, v___y_2653_, v___y_2654_, lean_box(0));
return v___x_2672_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__3___boxed(lean_object* v_msg_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_){
_start:
{
lean_object* v_res_2677_; 
v_res_2677_ = l_panic___at___00LeanExport_dumpConstant_spec__3(v_msg_2673_, v___y_2674_, v___y_2675_);
lean_dec_ref(v___y_2674_);
return v_res_2677_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2(void){
_start:
{
lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2680_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__1));
v___x_2681_ = lean_unsigned_to_nat(8u);
v___x_2682_ = lean_unsigned_to_nat(323u);
v___x_2683_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2684_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2685_ = l_mkPanicMessageWithDecl(v___x_2684_, v___x_2683_, v___x_2682_, v___x_2681_, v___x_2680_);
return v___x_2685_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4(void){
_start:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; 
v___x_2687_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__3));
v___x_2688_ = lean_unsigned_to_nat(13u);
v___x_2689_ = lean_unsigned_to_nat(325u);
v___x_2690_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2691_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2692_ = l_mkPanicMessageWithDecl(v___x_2691_, v___x_2690_, v___x_2689_, v___x_2688_, v___x_2687_);
return v___x_2692_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8(void){
_start:
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2696_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__7));
v___x_2697_ = lean_unsigned_to_nat(14u);
v___x_2698_ = lean_unsigned_to_nat(22u);
v___x_2699_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__6));
v___x_2700_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__5));
v___x_2701_ = l_mkPanicMessageWithDecl(v___x_2700_, v___x_2699_, v___x_2698_, v___x_2697_, v___x_2696_);
return v___x_2701_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(uint8_t v___x_2702_, lean_object* v_init_2703_, lean_object* v_x_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_){
_start:
{
lean_object* v_d_2709_; lean_object* v___y_2710_; 
if (lean_obj_tag(v_x_2704_) == 0)
{
lean_object* v_k_2714_; lean_object* v_l_2715_; lean_object* v_r_2716_; lean_object* v___x_2717_; 
v_k_2714_ = lean_ctor_get(v_x_2704_, 1);
lean_inc(v_k_2714_);
v_l_2715_ = lean_ctor_get(v_x_2704_, 3);
lean_inc(v_l_2715_);
v_r_2716_ = lean_ctor_get(v_x_2704_, 4);
lean_inc(v_r_2716_);
lean_dec_ref_known(v_x_2704_, 5);
v___x_2717_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_2702_, v_init_2703_, v_l_2715_, v___y_2705_, v___y_2706_);
if (lean_obj_tag(v___x_2717_) == 0)
{
lean_object* v_a_2718_; lean_object* v_fst_2719_; 
v_a_2718_ = lean_ctor_get(v___x_2717_, 0);
lean_inc(v_a_2718_);
lean_dec_ref_known(v___x_2717_, 1);
v_fst_2719_ = lean_ctor_get(v_a_2718_, 0);
lean_inc(v_fst_2719_);
if (lean_obj_tag(v_fst_2719_) == 0)
{
lean_object* v_snd_2720_; lean_object* v_a_2721_; 
lean_dec(v_r_2716_);
lean_dec(v_k_2714_);
v_snd_2720_ = lean_ctor_get(v_a_2718_, 1);
lean_inc(v_snd_2720_);
lean_dec(v_a_2718_);
v_a_2721_ = lean_ctor_get(v_fst_2719_, 0);
lean_inc(v_a_2721_);
lean_dec_ref_known(v_fst_2719_, 1);
v_d_2709_ = v_a_2721_;
v___y_2710_ = v_snd_2720_;
goto v___jp_2708_;
}
else
{
lean_object* v_snd_2722_; lean_object* v_a_2723_; lean_object* v___y_2725_; lean_object* v___y_2729_; lean_object* v_env_2755_; lean_object* v___x_2756_; 
v_snd_2722_ = lean_ctor_get(v_a_2718_, 1);
lean_inc(v_snd_2722_);
lean_dec(v_a_2718_);
v_a_2723_ = lean_ctor_get(v_fst_2719_, 0);
lean_inc(v_a_2723_);
lean_dec_ref_known(v_fst_2719_, 1);
v_env_2755_ = lean_ctor_get(v___y_2705_, 0);
lean_inc_ref(v_env_2755_);
v___x_2756_ = l_Lean_Environment_find_x3f(v_env_2755_, v_k_2714_, v___x_2702_);
if (lean_obj_tag(v___x_2756_) == 0)
{
lean_object* v___x_2757_; lean_object* v___x_2758_; 
v___x_2757_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2758_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2757_);
v___y_2729_ = v___x_2758_;
goto v___jp_2728_;
}
else
{
lean_object* v_val_2759_; 
v_val_2759_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_val_2759_);
lean_dec_ref_known(v___x_2756_, 1);
v___y_2729_ = v_val_2759_;
goto v___jp_2728_;
}
v___jp_2724_:
{
lean_object* v___x_2726_; 
v___x_2726_ = lean_array_push(v_a_2723_, v___y_2725_);
v_init_2703_ = v___x_2726_;
v_x_2704_ = v_r_2716_;
v___y_2706_ = v_snd_2722_;
goto _start;
}
v___jp_2728_:
{
if (lean_obj_tag(v___y_2729_) == 7)
{
lean_object* v_val_2730_; uint8_t v_isUnsafe_2731_; 
v_val_2730_ = lean_ctor_get(v___y_2729_, 0);
lean_inc_ref(v_val_2730_);
lean_dec_ref_known(v___y_2729_, 1);
v_isUnsafe_2731_ = lean_ctor_get_uint8(v_val_2730_, sizeof(void*)*7 + 1);
if (v_isUnsafe_2731_ == 0)
{
v___y_2725_ = v_val_2730_;
goto v___jp_2724_;
}
else
{
if (v___x_2702_ == 0)
{
uint8_t v_exportUnsafe_2732_; 
v_exportUnsafe_2732_ = lean_ctor_get_uint8(v_snd_2722_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2732_ == 0)
{
lean_object* v___x_2733_; lean_object* v___x_2734_; 
lean_dec_ref(v_val_2730_);
lean_dec(v_a_2723_);
v___x_2733_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__2);
v___x_2734_ = l_panic___at___00LeanExport_dumpConstant_spec__3(v___x_2733_, v___y_2705_, v_snd_2722_);
if (lean_obj_tag(v___x_2734_) == 0)
{
lean_object* v_a_2735_; lean_object* v_fst_2736_; 
v_a_2735_ = lean_ctor_get(v___x_2734_, 0);
lean_inc(v_a_2735_);
lean_dec_ref_known(v___x_2734_, 1);
v_fst_2736_ = lean_ctor_get(v_a_2735_, 0);
lean_inc(v_fst_2736_);
if (lean_obj_tag(v_fst_2736_) == 0)
{
lean_object* v_snd_2737_; lean_object* v_a_2738_; 
lean_dec(v_r_2716_);
v_snd_2737_ = lean_ctor_get(v_a_2735_, 1);
lean_inc(v_snd_2737_);
lean_dec(v_a_2735_);
v_a_2738_ = lean_ctor_get(v_fst_2736_, 0);
lean_inc(v_a_2738_);
lean_dec_ref_known(v_fst_2736_, 1);
v_d_2709_ = v_a_2738_;
v___y_2710_ = v_snd_2737_;
goto v___jp_2708_;
}
else
{
lean_object* v_snd_2739_; lean_object* v_a_2740_; 
v_snd_2739_ = lean_ctor_get(v_a_2735_, 1);
lean_inc(v_snd_2739_);
lean_dec(v_a_2735_);
v_a_2740_ = lean_ctor_get(v_fst_2736_, 0);
lean_inc(v_a_2740_);
lean_dec_ref_known(v_fst_2736_, 1);
v_init_2703_ = v_a_2740_;
v_x_2704_ = v_r_2716_;
v___y_2706_ = v_snd_2739_;
goto _start;
}
}
else
{
lean_dec(v_r_2716_);
return v___x_2734_;
}
}
else
{
v___y_2725_ = v_val_2730_;
goto v___jp_2724_;
}
}
else
{
v___y_2725_ = v_val_2730_;
goto v___jp_2724_;
}
}
}
else
{
lean_object* v___x_2742_; lean_object* v___x_2743_; 
lean_dec_ref(v___y_2729_);
v___x_2742_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__4);
v___x_2743_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2742_, v___y_2705_, v_snd_2722_);
if (lean_obj_tag(v___x_2743_) == 0)
{
lean_object* v_a_2744_; lean_object* v_snd_2745_; 
v_a_2744_ = lean_ctor_get(v___x_2743_, 0);
lean_inc(v_a_2744_);
lean_dec_ref_known(v___x_2743_, 1);
v_snd_2745_ = lean_ctor_get(v_a_2744_, 1);
lean_inc(v_snd_2745_);
lean_dec(v_a_2744_);
v_init_2703_ = v_a_2723_;
v_x_2704_ = v_r_2716_;
v___y_2706_ = v_snd_2745_;
goto _start;
}
else
{
lean_object* v_a_2747_; lean_object* v___x_2749_; uint8_t v_isShared_2750_; uint8_t v_isSharedCheck_2754_; 
lean_dec(v_a_2723_);
lean_dec(v_r_2716_);
v_a_2747_ = lean_ctor_get(v___x_2743_, 0);
v_isSharedCheck_2754_ = !lean_is_exclusive(v___x_2743_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2749_ = v___x_2743_;
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
else
{
lean_inc(v_a_2747_);
lean_dec(v___x_2743_);
v___x_2749_ = lean_box(0);
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
v_resetjp_2748_:
{
lean_object* v___x_2752_; 
if (v_isShared_2750_ == 0)
{
v___x_2752_ = v___x_2749_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v_a_2747_);
v___x_2752_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
return v___x_2752_;
}
}
}
}
}
}
}
else
{
lean_dec(v_r_2716_);
lean_dec(v_k_2714_);
return v___x_2717_;
}
}
else
{
lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; 
v___x_2760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2760_, 0, v_init_2703_);
v___x_2761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2761_, 0, v___x_2760_);
lean_ctor_set(v___x_2761_, 1, v___y_2706_);
v___x_2762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2762_, 0, v___x_2761_);
return v___x_2762_;
}
v___jp_2708_:
{
lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2711_, 0, v_d_2709_);
v___x_2712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2712_, 0, v___x_2711_);
lean_ctor_set(v___x_2712_, 1, v___y_2710_);
v___x_2713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2713_, 0, v___x_2712_);
return v___x_2713_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___boxed(lean_object* v___x_2763_, lean_object* v_init_2764_, lean_object* v_x_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_){
_start:
{
uint8_t v___x_118572__boxed_2769_; lean_object* v_res_2770_; 
v___x_118572__boxed_2769_ = lean_unbox(v___x_2763_);
v_res_2770_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_118572__boxed_2769_, v_init_2764_, v_x_2765_, v___y_2766_, v___y_2767_);
lean_dec_ref(v___y_2766_);
return v_res_2770_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7(lean_object* v_msg_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
lean_object* v___x_2775_; lean_object* v___f_2776_; lean_object* v___f_2777_; lean_object* v___f_2778_; lean_object* v___f_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___f_2789_; lean_object* v___x_109798__overap_2790_; lean_object* v___x_2791_; 
v___x_2775_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2776_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2776_, 0, v___x_2775_);
v___f_2777_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2777_, 0, v___x_2775_);
v___f_2778_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2778_, 0, v___x_2775_);
v___f_2779_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2779_, 0, v___x_2775_);
v___x_2780_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2780_, 0, lean_box(0));
lean_closure_set(v___x_2780_, 1, lean_box(0));
lean_closure_set(v___x_2780_, 2, v___x_2775_);
v___x_2781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2781_, 0, v___x_2780_);
lean_ctor_set(v___x_2781_, 1, v___f_2776_);
v___x_2782_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2782_, 0, lean_box(0));
lean_closure_set(v___x_2782_, 1, lean_box(0));
lean_closure_set(v___x_2782_, 2, v___x_2775_);
v___x_2783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2781_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
lean_ctor_set(v___x_2783_, 2, v___f_2777_);
lean_ctor_set(v___x_2783_, 3, v___f_2778_);
lean_ctor_set(v___x_2783_, 4, v___f_2779_);
v___x_2784_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2784_, 0, lean_box(0));
lean_closure_set(v___x_2784_, 1, lean_box(0));
lean_closure_set(v___x_2784_, 2, v___x_2775_);
v___x_2785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2783_);
lean_ctor_set(v___x_2785_, 1, v___x_2784_);
v___x_2786_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
v___x_2788_ = l_instInhabitedOfMonad___redArg(v___x_2785_, v___x_2787_);
v___f_2789_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2789_, 0, v___x_2788_);
v___x_109798__overap_2790_ = lean_panic_fn_borrowed(v___f_2789_, v_msg_2771_);
lean_dec_ref(v___f_2789_);
lean_inc_ref(v___y_2772_);
v___x_2791_ = lean_apply_3(v___x_109798__overap_2790_, v___y_2772_, v___y_2773_, lean_box(0));
return v___x_2791_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__7___boxed(lean_object* v_msg_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_){
_start:
{
lean_object* v_res_2796_; 
v_res_2796_ = l_panic___at___00LeanExport_dumpConstant_spec__7(v_msg_2792_, v___y_2793_, v___y_2794_);
lean_dec_ref(v___y_2793_);
return v_res_2796_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2798_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__0));
v___x_2799_ = lean_unsigned_to_nat(10u);
v___x_2800_ = lean_unsigned_to_nat(303u);
v___x_2801_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2802_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2803_ = l_mkPanicMessageWithDecl(v___x_2802_, v___x_2801_, v___x_2800_, v___x_2799_, v___x_2798_);
return v___x_2803_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2805_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__2));
v___x_2806_ = lean_unsigned_to_nat(15u);
v___x_2807_ = lean_unsigned_to_nat(305u);
v___x_2808_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_2809_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_2810_ = l_mkPanicMessageWithDecl(v___x_2809_, v___x_2808_, v___x_2807_, v___x_2806_, v___x_2805_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(uint8_t v___y_2811_, uint8_t v___x_2812_, lean_object* v_as_x27_2813_, lean_object* v_b_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_){
_start:
{
if (lean_obj_tag(v_as_x27_2813_) == 0)
{
lean_object* v___x_2818_; lean_object* v___x_2819_; 
v___x_2818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2818_, 0, v_b_2814_);
lean_ctor_set(v___x_2818_, 1, v___y_2816_);
v___x_2819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2819_, 0, v___x_2818_);
return v___x_2819_;
}
else
{
lean_object* v_head_2820_; lean_object* v_tail_2821_; lean_object* v___y_2823_; lean_object* v___y_2827_; lean_object* v___y_2862_; lean_object* v_env_2878_; lean_object* v___x_2879_; 
v_head_2820_ = lean_ctor_get(v_as_x27_2813_, 0);
v_tail_2821_ = lean_ctor_get(v_as_x27_2813_, 1);
v_env_2878_ = lean_ctor_get(v___y_2815_, 0);
lean_inc(v_head_2820_);
lean_inc_ref(v_env_2878_);
v___x_2879_ = l_Lean_Environment_find_x3f(v_env_2878_, v_head_2820_, v___x_2812_);
if (lean_obj_tag(v___x_2879_) == 0)
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2880_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_2881_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_2880_);
v___y_2862_ = v___x_2881_;
goto v___jp_2861_;
}
else
{
lean_object* v_val_2882_; 
v_val_2882_ = lean_ctor_get(v___x_2879_, 0);
lean_inc(v_val_2882_);
lean_dec_ref_known(v___x_2879_, 1);
v___y_2862_ = v_val_2882_;
goto v___jp_2861_;
}
v___jp_2822_:
{
lean_object* v___x_2824_; 
v___x_2824_ = lean_array_push(v_b_2814_, v___y_2823_);
v_as_x27_2813_ = v_tail_2821_;
v_b_2814_ = v___x_2824_;
goto _start;
}
v___jp_2826_:
{
uint8_t v_exportUnsafe_2828_; 
v_exportUnsafe_2828_ = lean_ctor_get_uint8(v___y_2816_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_2828_ == 0)
{
lean_object* v___x_2829_; lean_object* v___x_2830_; 
lean_dec_ref(v___y_2827_);
lean_dec_ref(v_b_2814_);
v___x_2829_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__1);
v___x_2830_ = l_panic___at___00LeanExport_dumpConstant_spec__7(v___x_2829_, v___y_2815_, v___y_2816_);
if (lean_obj_tag(v___x_2830_) == 0)
{
lean_object* v_a_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2852_; 
v_a_2831_ = lean_ctor_get(v___x_2830_, 0);
v_isSharedCheck_2852_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2852_ == 0)
{
v___x_2833_ = v___x_2830_;
v_isShared_2834_ = v_isSharedCheck_2852_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_a_2831_);
lean_dec(v___x_2830_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2852_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v_fst_2835_; 
v_fst_2835_ = lean_ctor_get(v_a_2831_, 0);
lean_inc(v_fst_2835_);
if (lean_obj_tag(v_fst_2835_) == 0)
{
lean_object* v_snd_2836_; lean_object* v___x_2838_; uint8_t v_isShared_2839_; uint8_t v_isSharedCheck_2847_; 
v_snd_2836_ = lean_ctor_get(v_a_2831_, 1);
v_isSharedCheck_2847_ = !lean_is_exclusive(v_a_2831_);
if (v_isSharedCheck_2847_ == 0)
{
lean_object* v_unused_2848_; 
v_unused_2848_ = lean_ctor_get(v_a_2831_, 0);
lean_dec(v_unused_2848_);
v___x_2838_ = v_a_2831_;
v_isShared_2839_ = v_isSharedCheck_2847_;
goto v_resetjp_2837_;
}
else
{
lean_inc(v_snd_2836_);
lean_dec(v_a_2831_);
v___x_2838_ = lean_box(0);
v_isShared_2839_ = v_isSharedCheck_2847_;
goto v_resetjp_2837_;
}
v_resetjp_2837_:
{
lean_object* v_a_2840_; lean_object* v___x_2842_; 
v_a_2840_ = lean_ctor_get(v_fst_2835_, 0);
lean_inc(v_a_2840_);
lean_dec_ref_known(v_fst_2835_, 1);
if (v_isShared_2839_ == 0)
{
lean_ctor_set(v___x_2838_, 0, v_a_2840_);
v___x_2842_ = v___x_2838_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v_a_2840_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_snd_2836_);
v___x_2842_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
lean_object* v___x_2844_; 
if (v_isShared_2834_ == 0)
{
lean_ctor_set(v___x_2833_, 0, v___x_2842_);
v___x_2844_ = v___x_2833_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v___x_2842_);
v___x_2844_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
return v___x_2844_;
}
}
}
}
else
{
lean_object* v_snd_2849_; lean_object* v_a_2850_; 
lean_del_object(v___x_2833_);
v_snd_2849_ = lean_ctor_get(v_a_2831_, 1);
lean_inc(v_snd_2849_);
lean_dec(v_a_2831_);
v_a_2850_ = lean_ctor_get(v_fst_2835_, 0);
lean_inc(v_a_2850_);
lean_dec_ref_known(v_fst_2835_, 1);
v_as_x27_2813_ = v_tail_2821_;
v_b_2814_ = v_a_2850_;
v___y_2816_ = v_snd_2849_;
goto _start;
}
}
}
else
{
lean_object* v_a_2853_; lean_object* v___x_2855_; uint8_t v_isShared_2856_; uint8_t v_isSharedCheck_2860_; 
v_a_2853_ = lean_ctor_get(v___x_2830_, 0);
v_isSharedCheck_2860_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2860_ == 0)
{
v___x_2855_ = v___x_2830_;
v_isShared_2856_ = v_isSharedCheck_2860_;
goto v_resetjp_2854_;
}
else
{
lean_inc(v_a_2853_);
lean_dec(v___x_2830_);
v___x_2855_ = lean_box(0);
v_isShared_2856_ = v_isSharedCheck_2860_;
goto v_resetjp_2854_;
}
v_resetjp_2854_:
{
lean_object* v___x_2858_; 
if (v_isShared_2856_ == 0)
{
v___x_2858_ = v___x_2855_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v_a_2853_);
v___x_2858_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
return v___x_2858_;
}
}
}
}
else
{
v___y_2823_ = v___y_2827_;
goto v___jp_2822_;
}
}
v___jp_2861_:
{
if (lean_obj_tag(v___y_2862_) == 6)
{
lean_object* v_val_2863_; uint8_t v_isUnsafe_2864_; 
v_val_2863_ = lean_ctor_get(v___y_2862_, 0);
lean_inc_ref(v_val_2863_);
lean_dec_ref_known(v___y_2862_, 1);
v_isUnsafe_2864_ = lean_ctor_get_uint8(v_val_2863_, sizeof(void*)*5);
if (v_isUnsafe_2864_ == 0)
{
if (v___y_2811_ == 0)
{
v___y_2827_ = v_val_2863_;
goto v___jp_2826_;
}
else
{
v___y_2823_ = v_val_2863_;
goto v___jp_2822_;
}
}
else
{
v___y_2827_ = v_val_2863_;
goto v___jp_2826_;
}
}
else
{
lean_object* v___x_2865_; lean_object* v___x_2866_; 
lean_dec_ref(v___y_2862_);
v___x_2865_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___closed__3);
v___x_2866_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_2865_, v___y_2815_, v___y_2816_);
if (lean_obj_tag(v___x_2866_) == 0)
{
lean_object* v_a_2867_; lean_object* v_snd_2868_; 
v_a_2867_ = lean_ctor_get(v___x_2866_, 0);
lean_inc(v_a_2867_);
lean_dec_ref_known(v___x_2866_, 1);
v_snd_2868_ = lean_ctor_get(v_a_2867_, 1);
lean_inc(v_snd_2868_);
lean_dec(v_a_2867_);
v_as_x27_2813_ = v_tail_2821_;
v___y_2816_ = v_snd_2868_;
goto _start;
}
else
{
lean_object* v_a_2870_; lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2877_; 
lean_dec_ref(v_b_2814_);
v_a_2870_ = lean_ctor_get(v___x_2866_, 0);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2866_);
if (v_isSharedCheck_2877_ == 0)
{
v___x_2872_ = v___x_2866_;
v_isShared_2873_ = v_isSharedCheck_2877_;
goto v_resetjp_2871_;
}
else
{
lean_inc(v_a_2870_);
lean_dec(v___x_2866_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2877_;
goto v_resetjp_2871_;
}
v_resetjp_2871_:
{
lean_object* v___x_2875_; 
if (v_isShared_2873_ == 0)
{
v___x_2875_ = v___x_2872_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v_a_2870_);
v___x_2875_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
return v___x_2875_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg___boxed(lean_object* v___y_2883_, lean_object* v___x_2884_, lean_object* v_as_x27_2885_, lean_object* v_b_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_){
_start:
{
uint8_t v___y_118802__boxed_2890_; uint8_t v___x_118803__boxed_2891_; lean_object* v_res_2892_; 
v___y_118802__boxed_2890_ = lean_unbox(v___y_2883_);
v___x_118803__boxed_2891_ = lean_unbox(v___x_2884_);
v_res_2892_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_118802__boxed_2890_, v___x_118803__boxed_2891_, v_as_x27_2885_, v_b_2886_, v___y_2887_, v___y_2888_);
lean_dec_ref(v___y_2887_);
lean_dec(v_as_x27_2885_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10(lean_object* v_msg_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_){
_start:
{
lean_object* v___x_2897_; lean_object* v___f_2898_; lean_object* v___f_2899_; lean_object* v___f_2900_; lean_object* v___f_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___f_2914_; lean_object* v___x_110479__overap_2915_; lean_object* v___x_2916_; 
v___x_2897_ = lean_obj_once(&l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0, &l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0_once, _init_l_panic___at___00__private_LeanExport_Basic_0__LeanExport_dumpName_spec__1___closed__0);
v___f_2898_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2898_, 0, v___x_2897_);
v___f_2899_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2899_, 0, v___x_2897_);
v___f_2900_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2900_, 0, v___x_2897_);
v___f_2901_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2901_, 0, v___x_2897_);
v___x_2902_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2902_, 0, lean_box(0));
lean_closure_set(v___x_2902_, 1, lean_box(0));
lean_closure_set(v___x_2902_, 2, v___x_2897_);
v___x_2903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2902_);
lean_ctor_set(v___x_2903_, 1, v___f_2898_);
v___x_2904_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2904_, 0, lean_box(0));
lean_closure_set(v___x_2904_, 1, lean_box(0));
lean_closure_set(v___x_2904_, 2, v___x_2897_);
v___x_2905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2903_);
lean_ctor_set(v___x_2905_, 1, v___x_2904_);
lean_ctor_set(v___x_2905_, 2, v___f_2899_);
lean_ctor_set(v___x_2905_, 3, v___f_2900_);
lean_ctor_set(v___x_2905_, 4, v___f_2901_);
v___x_2906_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2906_, 0, lean_box(0));
lean_closure_set(v___x_2906_, 1, lean_box(0));
lean_closure_set(v___x_2906_, 2, v___x_2897_);
v___x_2907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2907_, 0, v___x_2905_);
lean_ctor_set(v___x_2907_, 1, v___x_2906_);
v___x_2908_ = lean_obj_once(&l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0, &l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0_once, _init_l_panic___at___00LeanExport_dumpConstant_spec__3___closed__0);
v___x_2909_ = lean_box(1);
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2908_);
lean_ctor_set(v___x_2910_, 1, v___x_2909_);
v___x_2911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2908_);
lean_ctor_set(v___x_2911_, 1, v___x_2910_);
v___x_2912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2911_);
v___x_2913_ = l_instInhabitedOfMonad___redArg(v___x_2907_, v___x_2912_);
v___f_2914_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2914_, 0, v___x_2913_);
v___x_110479__overap_2915_ = lean_panic_fn_borrowed(v___f_2914_, v_msg_2893_);
lean_dec_ref(v___f_2914_);
lean_inc_ref(v___y_2894_);
v___x_2916_ = lean_apply_3(v___x_110479__overap_2915_, v___y_2894_, v___y_2895_, lean_box(0));
return v___x_2916_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00LeanExport_dumpConstant_spec__10___boxed(lean_object* v_msg_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_){
_start:
{
lean_object* v_res_2921_; 
v_res_2921_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v_msg_2917_, v___y_2918_, v___y_2919_);
lean_dec_ref(v___y_2918_);
return v_res_2921_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(lean_object* v_t_2922_, lean_object* v_k_2923_){
_start:
{
if (lean_obj_tag(v_t_2922_) == 0)
{
lean_object* v_k_2924_; lean_object* v_v_2925_; lean_object* v_l_2926_; lean_object* v_r_2927_; uint8_t v___x_2928_; 
v_k_2924_ = lean_ctor_get(v_t_2922_, 1);
v_v_2925_ = lean_ctor_get(v_t_2922_, 2);
v_l_2926_ = lean_ctor_get(v_t_2922_, 3);
v_r_2927_ = lean_ctor_get(v_t_2922_, 4);
v___x_2928_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2923_, v_k_2924_);
switch(v___x_2928_)
{
case 0:
{
v_t_2922_ = v_l_2926_;
goto _start;
}
case 1:
{
lean_object* v___x_2930_; 
lean_inc(v_v_2925_);
v___x_2930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2930_, 0, v_v_2925_);
return v___x_2930_;
}
default: 
{
v_t_2922_ = v_r_2927_;
goto _start;
}
}
}
else
{
lean_object* v___x_2932_; 
v___x_2932_ = lean_box(0);
return v___x_2932_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg___boxed(lean_object* v_t_2933_, lean_object* v_k_2934_){
_start:
{
lean_object* v_res_2935_; 
v_res_2935_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_2933_, v_k_2934_);
lean_dec(v_k_2934_);
lean_dec(v_t_2933_);
return v_res_2935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(lean_object* v_as_2950_, size_t v_sz_2951_, size_t v_i_2952_, lean_object* v_b_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_){
_start:
{
uint8_t v___x_2957_; 
v___x_2957_ = lean_usize_dec_lt(v_i_2952_, v_sz_2951_);
if (v___x_2957_ == 0)
{
lean_object* v___x_2958_; lean_object* v___x_2959_; 
v___x_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2958_, 0, v_b_2953_);
lean_ctor_set(v___x_2958_, 1, v___y_2955_);
v___x_2959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2958_);
return v___x_2959_;
}
else
{
lean_object* v___x_2960_; lean_object* v_a_2961_; lean_object* v___x_2962_; 
v___x_2960_ = lean_box(0);
v_a_2961_ = lean_array_uget_borrowed(v_as_2950_, v_i_2952_);
lean_inc(v_a_2961_);
v___x_2962_ = l_LeanExport_dumpConstant(v_a_2961_, v___y_2954_, v___y_2955_);
if (lean_obj_tag(v___x_2962_) == 0)
{
lean_object* v_a_2963_; lean_object* v_snd_2964_; size_t v___x_2965_; size_t v___x_2966_; 
v_a_2963_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_a_2963_);
lean_dec_ref_known(v___x_2962_, 1);
v_snd_2964_ = lean_ctor_get(v_a_2963_, 1);
lean_inc(v_snd_2964_);
lean_dec(v_a_2963_);
v___x_2965_ = ((size_t)1ULL);
v___x_2966_ = lean_usize_add(v_i_2952_, v___x_2965_);
v_i_2952_ = v___x_2966_;
v_b_2953_ = v___x_2960_;
v___y_2955_ = v_snd_2964_;
goto _start;
}
else
{
return v___x_2962_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(lean_object* v_e_2968_, lean_object* v_a_2969_, lean_object* v_a_2970_){
_start:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; size_t v_sz_2974_; size_t v___x_2975_; lean_object* v___x_2976_; 
v___x_2972_ = l_Lean_Expr_getUsedConstants(v_e_2968_);
v___x_2973_ = lean_box(0);
v_sz_2974_ = lean_array_size(v___x_2972_);
v___x_2975_ = ((size_t)0ULL);
v___x_2976_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v___x_2972_, v_sz_2974_, v___x_2975_, v___x_2973_, v_a_2969_, v_a_2970_);
lean_dec_ref(v___x_2972_);
if (lean_obj_tag(v___x_2976_) == 0)
{
lean_object* v_a_2977_; lean_object* v___x_2979_; uint8_t v_isShared_2980_; uint8_t v_isSharedCheck_2993_; 
v_a_2977_ = lean_ctor_get(v___x_2976_, 0);
v_isSharedCheck_2993_ = !lean_is_exclusive(v___x_2976_);
if (v_isSharedCheck_2993_ == 0)
{
v___x_2979_ = v___x_2976_;
v_isShared_2980_ = v_isSharedCheck_2993_;
goto v_resetjp_2978_;
}
else
{
lean_inc(v_a_2977_);
lean_dec(v___x_2976_);
v___x_2979_ = lean_box(0);
v_isShared_2980_ = v_isSharedCheck_2993_;
goto v_resetjp_2978_;
}
v_resetjp_2978_:
{
lean_object* v_snd_2981_; lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_2991_; 
v_snd_2981_ = lean_ctor_get(v_a_2977_, 1);
v_isSharedCheck_2991_ = !lean_is_exclusive(v_a_2977_);
if (v_isSharedCheck_2991_ == 0)
{
lean_object* v_unused_2992_; 
v_unused_2992_ = lean_ctor_get(v_a_2977_, 0);
lean_dec(v_unused_2992_);
v___x_2983_ = v_a_2977_;
v_isShared_2984_ = v_isSharedCheck_2991_;
goto v_resetjp_2982_;
}
else
{
lean_inc(v_snd_2981_);
lean_dec(v_a_2977_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_2991_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
lean_object* v___x_2986_; 
if (v_isShared_2984_ == 0)
{
lean_ctor_set(v___x_2983_, 0, v___x_2973_);
v___x_2986_ = v___x_2983_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v___x_2973_);
lean_ctor_set(v_reuseFailAlloc_2990_, 1, v_snd_2981_);
v___x_2986_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
lean_object* v___x_2988_; 
if (v_isShared_2980_ == 0)
{
lean_ctor_set(v___x_2979_, 0, v___x_2986_);
v___x_2988_ = v___x_2979_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v___x_2986_);
v___x_2988_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
return v___x_2988_;
}
}
}
}
}
else
{
return v___x_2976_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(lean_object* v_as_2994_, size_t v_sz_2995_, size_t v_i_2996_, lean_object* v_b_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_){
_start:
{
uint8_t v___x_3001_; 
v___x_3001_ = lean_usize_dec_lt(v_i_2996_, v_sz_2995_);
if (v___x_3001_ == 0)
{
lean_object* v___x_3002_; lean_object* v___x_3003_; 
v___x_3002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3002_, 0, v_b_2997_);
lean_ctor_set(v___x_3002_, 1, v___y_2999_);
v___x_3003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3003_, 0, v___x_3002_);
return v___x_3003_;
}
else
{
lean_object* v_visitedNames_3004_; lean_object* v_visitedLevels_3005_; lean_object* v_visitedExprs_3006_; lean_object* v_visitedConstants_3007_; lean_object* v_noMDataExprs_3008_; uint8_t v_exportMData_3009_; uint8_t v_exportUnsafe_3010_; uint8_t v_ignoreMissing_3011_; lean_object* v_recursorMap_3012_; lean_object* v___x_3014_; uint8_t v_isShared_3015_; uint8_t v_isSharedCheck_3031_; 
v_visitedNames_3004_ = lean_ctor_get(v___y_2999_, 0);
v_visitedLevels_3005_ = lean_ctor_get(v___y_2999_, 1);
v_visitedExprs_3006_ = lean_ctor_get(v___y_2999_, 2);
v_visitedConstants_3007_ = lean_ctor_get(v___y_2999_, 3);
v_noMDataExprs_3008_ = lean_ctor_get(v___y_2999_, 4);
v_exportMData_3009_ = lean_ctor_get_uint8(v___y_2999_, sizeof(void*)*6);
v_exportUnsafe_3010_ = lean_ctor_get_uint8(v___y_2999_, sizeof(void*)*6 + 1);
v_ignoreMissing_3011_ = lean_ctor_get_uint8(v___y_2999_, sizeof(void*)*6 + 2);
v_recursorMap_3012_ = lean_ctor_get(v___y_2999_, 5);
v_isSharedCheck_3031_ = !lean_is_exclusive(v___y_2999_);
if (v_isSharedCheck_3031_ == 0)
{
v___x_3014_ = v___y_2999_;
v_isShared_3015_ = v_isSharedCheck_3031_;
goto v_resetjp_3013_;
}
else
{
lean_inc(v_recursorMap_3012_);
lean_inc(v_noMDataExprs_3008_);
lean_inc(v_visitedConstants_3007_);
lean_inc(v_visitedExprs_3006_);
lean_inc(v_visitedLevels_3005_);
lean_inc(v_visitedNames_3004_);
lean_dec(v___y_2999_);
v___x_3014_ = lean_box(0);
v_isShared_3015_ = v_isSharedCheck_3031_;
goto v_resetjp_3013_;
}
v_resetjp_3013_:
{
lean_object* v_a_3016_; lean_object* v_toConstantVal_3017_; lean_object* v_name_3018_; lean_object* v_type_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3023_; 
v_a_3016_ = lean_array_uget_borrowed(v_as_2994_, v_i_2996_);
v_toConstantVal_3017_ = lean_ctor_get(v_a_3016_, 0);
v_name_3018_ = lean_ctor_get(v_toConstantVal_3017_, 0);
v_type_3019_ = lean_ctor_get(v_toConstantVal_3017_, 2);
v___x_3020_ = lean_box(0);
lean_inc(v_name_3018_);
v___x_3021_ = l_Lean_NameHashSet_insert(v_visitedConstants_3007_, v_name_3018_);
if (v_isShared_3015_ == 0)
{
lean_ctor_set(v___x_3014_, 3, v___x_3021_);
v___x_3023_ = v___x_3014_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v_visitedNames_3004_);
lean_ctor_set(v_reuseFailAlloc_3030_, 1, v_visitedLevels_3005_);
lean_ctor_set(v_reuseFailAlloc_3030_, 2, v_visitedExprs_3006_);
lean_ctor_set(v_reuseFailAlloc_3030_, 3, v___x_3021_);
lean_ctor_set(v_reuseFailAlloc_3030_, 4, v_noMDataExprs_3008_);
lean_ctor_set(v_reuseFailAlloc_3030_, 5, v_recursorMap_3012_);
lean_ctor_set_uint8(v_reuseFailAlloc_3030_, sizeof(void*)*6, v_exportMData_3009_);
lean_ctor_set_uint8(v_reuseFailAlloc_3030_, sizeof(void*)*6 + 1, v_exportUnsafe_3010_);
lean_ctor_set_uint8(v_reuseFailAlloc_3030_, sizeof(void*)*6 + 2, v_ignoreMissing_3011_);
v___x_3023_ = v_reuseFailAlloc_3030_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
lean_object* v___x_3024_; 
lean_inc_ref(v_type_3019_);
v___x_3024_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_3019_, v___y_2998_, v___x_3023_);
if (lean_obj_tag(v___x_3024_) == 0)
{
lean_object* v_a_3025_; lean_object* v_snd_3026_; size_t v___x_3027_; size_t v___x_3028_; 
v_a_3025_ = lean_ctor_get(v___x_3024_, 0);
lean_inc(v_a_3025_);
lean_dec_ref_known(v___x_3024_, 1);
v_snd_3026_ = lean_ctor_get(v_a_3025_, 1);
lean_inc(v_snd_3026_);
lean_dec(v_a_3025_);
v___x_3027_ = ((size_t)1ULL);
v___x_3028_ = lean_usize_add(v_i_2996_, v___x_3027_);
v_i_2996_ = v___x_3028_;
v_b_2997_ = v___x_3020_;
v___y_2999_ = v_snd_3026_;
goto _start;
}
else
{
return v___x_3024_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(lean_object* v_as_x27_3032_, lean_object* v_b_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_){
_start:
{
if (lean_obj_tag(v_as_x27_3032_) == 0)
{
lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3037_, 0, v_b_3033_);
lean_ctor_set(v___x_3037_, 1, v___y_3035_);
v___x_3038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3037_);
return v___x_3038_;
}
else
{
lean_object* v_head_3039_; lean_object* v_tail_3040_; lean_object* v_rhs_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
v_head_3039_ = lean_ctor_get(v_as_x27_3032_, 0);
v_tail_3040_ = lean_ctor_get(v_as_x27_3032_, 1);
v_rhs_3041_ = lean_ctor_get(v_head_3039_, 2);
v___x_3042_ = lean_box(0);
lean_inc_ref(v_rhs_3041_);
v___x_3043_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_rhs_3041_, v___y_3034_, v___y_3035_);
if (lean_obj_tag(v___x_3043_) == 0)
{
lean_object* v_a_3044_; lean_object* v_snd_3045_; 
v_a_3044_ = lean_ctor_get(v___x_3043_, 0);
lean_inc(v_a_3044_);
lean_dec_ref_known(v___x_3043_, 1);
v_snd_3045_ = lean_ctor_get(v_a_3044_, 1);
lean_inc(v_snd_3045_);
lean_dec(v_a_3044_);
v_as_x27_3032_ = v_tail_3040_;
v_b_3033_ = v___x_3042_;
v___y_3035_ = v_snd_3045_;
goto _start;
}
else
{
return v___x_3043_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(lean_object* v_as_3047_, size_t v_sz_3048_, size_t v_i_3049_, lean_object* v_b_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_){
_start:
{
uint8_t v___x_3054_; 
v___x_3054_ = lean_usize_dec_lt(v_i_3049_, v_sz_3048_);
if (v___x_3054_ == 0)
{
lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3055_, 0, v_b_3050_);
lean_ctor_set(v___x_3055_, 1, v___y_3052_);
v___x_3056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3056_, 0, v___x_3055_);
return v___x_3056_;
}
else
{
lean_object* v_a_3057_; lean_object* v_rules_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
v_a_3057_ = lean_array_uget_borrowed(v_as_3047_, v_i_3049_);
v_rules_3058_ = lean_ctor_get(v_a_3057_, 6);
v___x_3059_ = lean_box(0);
v___x_3060_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_rules_3058_, v___x_3059_, v___y_3051_, v___y_3052_);
if (lean_obj_tag(v___x_3060_) == 0)
{
lean_object* v_a_3061_; lean_object* v_snd_3062_; size_t v___x_3063_; size_t v___x_3064_; 
v_a_3061_ = lean_ctor_get(v___x_3060_, 0);
lean_inc(v_a_3061_);
lean_dec_ref_known(v___x_3060_, 1);
v_snd_3062_ = lean_ctor_get(v_a_3061_, 1);
lean_inc(v_snd_3062_);
lean_dec(v_a_3061_);
v___x_3063_ = ((size_t)1ULL);
v___x_3064_ = lean_usize_add(v_i_3049_, v___x_3063_);
v_i_3049_ = v___x_3064_;
v_b_3050_ = v___x_3059_;
v___y_3052_ = v_snd_3062_;
goto _start;
}
else
{
return v___x_3060_;
}
}
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__0(void){
_start:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_3066_ = lean_box(0);
v___x_3067_ = lean_unsigned_to_nat(16u);
v___x_3068_ = lean_mk_array(v___x_3067_, v___x_3066_);
return v___x_3068_;
}
}
static lean_object* _init_l_LeanExport_dumpExpr___closed__1(void){
_start:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; 
v___x_3069_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__0, &l_LeanExport_dumpExpr___closed__0_once, _init_l_LeanExport_dumpExpr___closed__0);
v___x_3070_ = lean_unsigned_to_nat(0u);
v___x_3071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3071_, 0, v___x_3070_);
lean_ctor_set(v___x_3071_, 1, v___x_3069_);
return v___x_3071_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(lean_object* v_a_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v_visitedConstants_3082_; lean_object* v_nat_3083_; uint8_t v___x_3084_; 
v_visitedConstants_3082_ = lean_ctor_get(v_a_3076_, 3);
v_nat_3083_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___closed__1));
v___x_3084_ = l_Lean_NameHashSet_contains(v_visitedConstants_3082_, v_nat_3083_);
if (v___x_3084_ == 0)
{
lean_object* v_env_3085_; lean_object* v___x_3086_; 
v_env_3085_ = lean_ctor_get(v_a_3075_, 0);
lean_inc_ref(v_env_3085_);
v___x_3086_ = l_Lean_Environment_find_x3f(v_env_3085_, v_nat_3083_, v___x_3084_);
if (lean_obj_tag(v___x_3086_) == 0)
{
goto v___jp_3078_;
}
else
{
lean_object* v___x_3087_; 
lean_dec_ref_known(v___x_3086_, 1);
v___x_3087_ = l_LeanExport_dumpConstant(v_nat_3083_, v_a_3075_, v_a_3076_);
return v___x_3087_;
}
}
else
{
goto v___jp_3078_;
}
v___jp_3078_:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3079_ = lean_box(0);
v___x_3080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3080_, 0, v___x_3079_);
lean_ctor_set(v___x_3080_, 1, v_a_3076_);
v___x_3081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3080_);
return v___x_3081_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; 
v___x_3111_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___closed__8));
v___x_3112_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_3111_, v_a_3108_, v_a_3109_);
if (lean_obj_tag(v___x_3112_) == 0)
{
lean_object* v_a_3113_; lean_object* v_snd_3114_; lean_object* v___x_3115_; 
v_a_3113_ = lean_ctor_get(v___x_3112_, 0);
lean_inc(v_a_3113_);
lean_dec_ref_known(v___x_3112_, 1);
v_snd_3114_ = lean_ctor_get(v_a_3113_, 1);
lean_inc(v_snd_3114_);
lean_dec(v_a_3113_);
v___x_3115_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_3108_, v_snd_3114_);
return v___x_3115_;
}
else
{
return v___x_3112_;
}
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__1(void){
_start:
{
lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; 
v___x_3117_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_3118_ = lean_unsigned_to_nat(19u);
v___x_3119_ = lean_unsigned_to_nat(204u);
v___x_3120_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_3121_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3122_ = l_mkPanicMessageWithDecl(v___x_3121_, v___x_3120_, v___x_3119_, v___x_3118_, v___x_3117_);
return v___x_3122_;
}
}
static lean_object* _init_l_LeanExport_dumpExprAux___closed__3(void){
_start:
{
lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; 
v___x_3124_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__2));
v___x_3125_ = lean_unsigned_to_nat(29u);
v___x_3126_ = lean_unsigned_to_nat(203u);
v___x_3127_ = ((lean_object*)(l_LeanExport_dumpExprAux___closed__0));
v___x_3128_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3129_ = l_mkPanicMessageWithDecl(v___x_3128_, v___x_3127_, v___x_3126_, v___x_3125_, v___x_3124_);
return v___x_3129_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux(lean_object* v_e_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_){
_start:
{
lean_object* v___y_3135_; lean_object* v_visitedNames_3136_; lean_object* v_visitedLevels_3137_; lean_object* v_visitedExprs_3138_; lean_object* v_visitedConstants_3139_; lean_object* v_noMDataExprs_3140_; uint8_t v_exportMData_3141_; uint8_t v_exportUnsafe_3142_; uint8_t v_ignoreMissing_3143_; lean_object* v_recursorMap_3144_; lean_object* v_fst_3150_; lean_object* v_visitedNames_3151_; lean_object* v_visitedLevels_3152_; lean_object* v_visitedExprs_3153_; lean_object* v_visitedConstants_3154_; lean_object* v_noMDataExprs_3155_; uint8_t v_exportMData_3156_; uint8_t v_exportUnsafe_3157_; uint8_t v_ignoreMissing_3158_; lean_object* v_recursorMap_3159_; lean_object* v_fst_3179_; lean_object* v_snd_3180_; lean_object* v___y_3191_; 
if (lean_obj_tag(v_e_3130_) == 10)
{
lean_object* v_data_3203_; lean_object* v_expr_3204_; lean_object* v_visitedExprs_3205_; lean_object* v___x_3206_; 
v_data_3203_ = lean_ctor_get(v_e_3130_, 0);
v_expr_3204_ = lean_ctor_get(v_e_3130_, 1);
v_visitedExprs_3205_ = lean_ctor_get(v_a_3132_, 2);
v___x_3206_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3205_, v_e_3130_);
if (lean_obj_tag(v___x_3206_) == 1)
{
lean_object* v_val_3207_; lean_object* v___x_3209_; uint8_t v_isShared_3210_; uint8_t v_isSharedCheck_3215_; 
lean_dec_ref_known(v_e_3130_, 2);
v_val_3207_ = lean_ctor_get(v___x_3206_, 0);
v_isSharedCheck_3215_ = !lean_is_exclusive(v___x_3206_);
if (v_isSharedCheck_3215_ == 0)
{
v___x_3209_ = v___x_3206_;
v_isShared_3210_ = v_isSharedCheck_3215_;
goto v_resetjp_3208_;
}
else
{
lean_inc(v_val_3207_);
lean_dec(v___x_3206_);
v___x_3209_ = lean_box(0);
v_isShared_3210_ = v_isSharedCheck_3215_;
goto v_resetjp_3208_;
}
v_resetjp_3208_:
{
lean_object* v___x_3211_; lean_object* v___x_3213_; 
v___x_3211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3211_, 0, v_val_3207_);
lean_ctor_set(v___x_3211_, 1, v_a_3132_);
if (v_isShared_3210_ == 0)
{
lean_ctor_set_tag(v___x_3209_, 0);
lean_ctor_set(v___x_3209_, 0, v___x_3211_);
v___x_3213_ = v___x_3209_;
goto v_reusejp_3212_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3214_, 0, v___x_3211_);
v___x_3213_ = v_reuseFailAlloc_3214_;
goto v_reusejp_3212_;
}
v_reusejp_3212_:
{
return v___x_3213_;
}
}
}
else
{
lean_object* v___x_3216_; 
lean_dec(v___x_3206_);
lean_inc_ref(v_expr_3204_);
v___x_3216_ = l_LeanExport_dumpExprAux(v_expr_3204_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3216_) == 0)
{
lean_object* v_a_3217_; lean_object* v___x_3219_; uint8_t v_isShared_3220_; uint8_t v_isSharedCheck_3282_; 
v_a_3217_ = lean_ctor_get(v___x_3216_, 0);
v_isSharedCheck_3282_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3282_ == 0)
{
v___x_3219_ = v___x_3216_;
v_isShared_3220_ = v_isSharedCheck_3282_;
goto v_resetjp_3218_;
}
else
{
lean_inc(v_a_3217_);
lean_dec(v___x_3216_);
v___x_3219_ = lean_box(0);
v_isShared_3220_ = v_isSharedCheck_3282_;
goto v_resetjp_3218_;
}
v_resetjp_3218_:
{
lean_object* v_snd_3221_; lean_object* v_visitedExprs_3222_; lean_object* v_fst_3223_; lean_object* v___x_3225_; uint8_t v_isShared_3226_; uint8_t v_isSharedCheck_3280_; 
v_snd_3221_ = lean_ctor_get(v_a_3217_, 1);
lean_inc(v_snd_3221_);
v_visitedExprs_3222_ = lean_ctor_get(v_snd_3221_, 2);
lean_inc_ref(v_visitedExprs_3222_);
v_fst_3223_ = lean_ctor_get(v_a_3217_, 0);
v_isSharedCheck_3280_ = !lean_is_exclusive(v_a_3217_);
if (v_isSharedCheck_3280_ == 0)
{
lean_object* v_unused_3281_; 
v_unused_3281_ = lean_ctor_get(v_a_3217_, 1);
lean_dec(v_unused_3281_);
v___x_3225_ = v_a_3217_;
v_isShared_3226_ = v_isSharedCheck_3280_;
goto v_resetjp_3224_;
}
else
{
lean_inc(v_fst_3223_);
lean_dec(v_a_3217_);
v___x_3225_ = lean_box(0);
v_isShared_3226_ = v_isSharedCheck_3280_;
goto v_resetjp_3224_;
}
v_resetjp_3224_:
{
lean_object* v_visitedNames_3227_; lean_object* v_visitedLevels_3228_; lean_object* v_visitedConstants_3229_; lean_object* v_noMDataExprs_3230_; uint8_t v_exportMData_3231_; uint8_t v_exportUnsafe_3232_; uint8_t v_ignoreMissing_3233_; lean_object* v_recursorMap_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3278_; 
v_visitedNames_3227_ = lean_ctor_get(v_snd_3221_, 0);
v_visitedLevels_3228_ = lean_ctor_get(v_snd_3221_, 1);
v_visitedConstants_3229_ = lean_ctor_get(v_snd_3221_, 3);
v_noMDataExprs_3230_ = lean_ctor_get(v_snd_3221_, 4);
v_exportMData_3231_ = lean_ctor_get_uint8(v_snd_3221_, sizeof(void*)*6);
v_exportUnsafe_3232_ = lean_ctor_get_uint8(v_snd_3221_, sizeof(void*)*6 + 1);
v_ignoreMissing_3233_ = lean_ctor_get_uint8(v_snd_3221_, sizeof(void*)*6 + 2);
v_recursorMap_3234_ = lean_ctor_get(v_snd_3221_, 5);
v_isSharedCheck_3278_ = !lean_is_exclusive(v_snd_3221_);
if (v_isSharedCheck_3278_ == 0)
{
lean_object* v_unused_3279_; 
v_unused_3279_ = lean_ctor_get(v_snd_3221_, 2);
lean_dec(v_unused_3279_);
v___x_3236_ = v_snd_3221_;
v_isShared_3237_ = v_isSharedCheck_3278_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_recursorMap_3234_);
lean_inc(v_noMDataExprs_3230_);
lean_inc(v_visitedConstants_3229_);
lean_inc(v_visitedLevels_3228_);
lean_inc(v_visitedNames_3227_);
lean_dec(v_snd_3221_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3278_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
lean_object* v_size_3238_; lean_object* v_visitedNames_3240_; lean_object* v_visitedLevels_3241_; lean_object* v_visitedExprs_3242_; lean_object* v_visitedConstants_3243_; lean_object* v_noMDataExprs_3244_; uint8_t v_exportMData_3245_; uint8_t v_exportUnsafe_3246_; uint8_t v_ignoreMissing_3247_; lean_object* v_recursorMap_3248_; lean_object* v_out_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; uint8_t v___x_3268_; 
v_size_3238_ = lean_ctor_get(v_visitedExprs_3222_, 0);
lean_inc(v_size_3238_);
v_out_3259_ = lean_ctor_get(v_a_3131_, 1);
lean_inc(v_data_3203_);
v___x_3260_ = l___private_LeanExport_Basic_0__Lean_KVMap_toJson(v_data_3203_);
v___x_3261_ = l_Lean_Json_compress(v___x_3260_);
v___x_3262_ = lean_st_ref_take(v_out_3259_);
v___x_3263_ = l_LeanExport_Scan_writeMdataLine(v_size_3238_, v___x_3261_, v_fst_3223_, v___x_3262_);
lean_dec(v_fst_3223_);
lean_dec_ref(v___x_3261_);
v___x_3264_ = lean_st_ref_put(v_out_3259_, v___x_3263_);
v___x_3265_ = lean_st_ref_get(v_out_3259_);
v___x_3266_ = lean_unsigned_to_nat(1048576u);
v___x_3267_ = lean_byte_array_size(v___x_3265_);
lean_dec(v___x_3265_);
v___x_3268_ = lean_nat_dec_le(v___x_3266_, v___x_3267_);
if (v___x_3268_ == 0)
{
v_visitedNames_3240_ = v_visitedNames_3227_;
v_visitedLevels_3241_ = v_visitedLevels_3228_;
v_visitedExprs_3242_ = v_visitedExprs_3222_;
v_visitedConstants_3243_ = v_visitedConstants_3229_;
v_noMDataExprs_3244_ = v_noMDataExprs_3230_;
v_exportMData_3245_ = v_exportMData_3231_;
v_exportUnsafe_3246_ = v_exportUnsafe_3232_;
v_ignoreMissing_3247_ = v_ignoreMissing_3233_;
v_recursorMap_3248_ = v_recursorMap_3234_;
goto v___jp_3239_;
}
else
{
lean_object* v___x_3269_; 
v___x_3269_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_3259_);
if (lean_obj_tag(v___x_3269_) == 0)
{
lean_dec_ref_known(v___x_3269_, 1);
v_visitedNames_3240_ = v_visitedNames_3227_;
v_visitedLevels_3241_ = v_visitedLevels_3228_;
v_visitedExprs_3242_ = v_visitedExprs_3222_;
v_visitedConstants_3243_ = v_visitedConstants_3229_;
v_noMDataExprs_3244_ = v_noMDataExprs_3230_;
v_exportMData_3245_ = v_exportMData_3231_;
v_exportUnsafe_3246_ = v_exportUnsafe_3232_;
v_ignoreMissing_3247_ = v_ignoreMissing_3233_;
v_recursorMap_3248_ = v_recursorMap_3234_;
goto v___jp_3239_;
}
else
{
lean_object* v_a_3270_; lean_object* v___x_3272_; uint8_t v_isShared_3273_; uint8_t v_isSharedCheck_3277_; 
lean_dec(v_size_3238_);
lean_del_object(v___x_3236_);
lean_dec(v_recursorMap_3234_);
lean_dec_ref(v_noMDataExprs_3230_);
lean_dec_ref(v_visitedConstants_3229_);
lean_dec_ref(v_visitedLevels_3228_);
lean_dec_ref(v_visitedNames_3227_);
lean_del_object(v___x_3225_);
lean_dec_ref(v_visitedExprs_3222_);
lean_del_object(v___x_3219_);
lean_dec_ref_known(v_e_3130_, 2);
v_a_3270_ = lean_ctor_get(v___x_3269_, 0);
v_isSharedCheck_3277_ = !lean_is_exclusive(v___x_3269_);
if (v_isSharedCheck_3277_ == 0)
{
v___x_3272_ = v___x_3269_;
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
else
{
lean_inc(v_a_3270_);
lean_dec(v___x_3269_);
v___x_3272_ = lean_box(0);
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
v_resetjp_3271_:
{
lean_object* v___x_3275_; 
if (v_isShared_3273_ == 0)
{
v___x_3275_ = v___x_3272_;
goto v_reusejp_3274_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v_a_3270_);
v___x_3275_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3274_;
}
v_reusejp_3274_:
{
return v___x_3275_;
}
}
}
}
v___jp_3239_:
{
lean_object* v___x_3249_; lean_object* v___x_3251_; 
lean_inc(v_size_3238_);
v___x_3249_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_3242_, v_e_3130_, v_size_3238_);
if (v_isShared_3237_ == 0)
{
lean_ctor_set(v___x_3236_, 5, v_recursorMap_3248_);
lean_ctor_set(v___x_3236_, 4, v_noMDataExprs_3244_);
lean_ctor_set(v___x_3236_, 3, v_visitedConstants_3243_);
lean_ctor_set(v___x_3236_, 2, v___x_3249_);
lean_ctor_set(v___x_3236_, 1, v_visitedLevels_3241_);
lean_ctor_set(v___x_3236_, 0, v_visitedNames_3240_);
v___x_3251_ = v___x_3236_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v_visitedNames_3240_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_visitedLevels_3241_);
lean_ctor_set(v_reuseFailAlloc_3258_, 2, v___x_3249_);
lean_ctor_set(v_reuseFailAlloc_3258_, 3, v_visitedConstants_3243_);
lean_ctor_set(v_reuseFailAlloc_3258_, 4, v_noMDataExprs_3244_);
lean_ctor_set(v_reuseFailAlloc_3258_, 5, v_recursorMap_3248_);
v___x_3251_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
lean_object* v___x_3253_; 
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*6, v_exportMData_3245_);
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*6 + 1, v_exportUnsafe_3246_);
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*6 + 2, v_ignoreMissing_3247_);
if (v_isShared_3226_ == 0)
{
lean_ctor_set(v___x_3225_, 1, v___x_3251_);
lean_ctor_set(v___x_3225_, 0, v_size_3238_);
v___x_3253_ = v___x_3225_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_size_3238_);
lean_ctor_set(v_reuseFailAlloc_3257_, 1, v___x_3251_);
v___x_3253_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
lean_object* v___x_3255_; 
if (v_isShared_3220_ == 0)
{
lean_ctor_set(v___x_3219_, 0, v___x_3253_);
v___x_3255_ = v___x_3219_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v___x_3253_);
v___x_3255_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
return v___x_3255_;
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
lean_dec_ref_known(v_e_3130_, 2);
return v___x_3216_;
}
}
}
else
{
lean_object* v_visitedNames_3283_; lean_object* v_visitedLevels_3284_; lean_object* v_visitedExprs_3285_; lean_object* v_visitedConstants_3286_; lean_object* v_noMDataExprs_3287_; uint8_t v_exportMData_3288_; uint8_t v_exportUnsafe_3289_; uint8_t v_ignoreMissing_3290_; lean_object* v_recursorMap_3291_; lean_object* v___x_3292_; 
v_visitedNames_3283_ = lean_ctor_get(v_a_3132_, 0);
v_visitedLevels_3284_ = lean_ctor_get(v_a_3132_, 1);
v_visitedExprs_3285_ = lean_ctor_get(v_a_3132_, 2);
v_visitedConstants_3286_ = lean_ctor_get(v_a_3132_, 3);
v_noMDataExprs_3287_ = lean_ctor_get(v_a_3132_, 4);
v_exportMData_3288_ = lean_ctor_get_uint8(v_a_3132_, sizeof(void*)*6);
v_exportUnsafe_3289_ = lean_ctor_get_uint8(v_a_3132_, sizeof(void*)*6 + 1);
v_ignoreMissing_3290_ = lean_ctor_get_uint8(v_a_3132_, sizeof(void*)*6 + 2);
v_recursorMap_3291_ = lean_ctor_get(v_a_3132_, 5);
v___x_3292_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__1___redArg(v_visitedExprs_3285_, v_e_3130_);
if (lean_obj_tag(v___x_3292_) == 1)
{
lean_object* v_val_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3301_; 
lean_dec_ref(v_e_3130_);
v_val_3293_ = lean_ctor_get(v___x_3292_, 0);
v_isSharedCheck_3301_ = !lean_is_exclusive(v___x_3292_);
if (v_isSharedCheck_3301_ == 0)
{
v___x_3295_ = v___x_3292_;
v_isShared_3296_ = v_isSharedCheck_3301_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_val_3293_);
lean_dec(v___x_3292_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3301_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3297_; lean_object* v___x_3299_; 
v___x_3297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3297_, 0, v_val_3293_);
lean_ctor_set(v___x_3297_, 1, v_a_3132_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set_tag(v___x_3295_, 0);
lean_ctor_set(v___x_3295_, 0, v___x_3297_);
v___x_3299_ = v___x_3295_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3300_; 
v_reuseFailAlloc_3300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3300_, 0, v___x_3297_);
v___x_3299_ = v_reuseFailAlloc_3300_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
return v___x_3299_;
}
}
}
else
{
lean_dec(v___x_3292_);
switch(lean_obj_tag(v_e_3130_))
{
case 0:
{
lean_object* v_deBruijnIndex_3302_; lean_object* v___x_3303_; 
lean_inc(v_recursorMap_3291_);
lean_inc_ref(v_noMDataExprs_3287_);
lean_inc_ref(v_visitedConstants_3286_);
lean_inc_ref(v_visitedExprs_3285_);
lean_inc_ref(v_visitedLevels_3284_);
lean_inc_ref(v_visitedNames_3283_);
lean_dec_ref(v_a_3132_);
v_deBruijnIndex_3302_ = lean_ctor_get(v_e_3130_, 0);
lean_inc(v_deBruijnIndex_3302_);
v___x_3303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3303_, 0, v_deBruijnIndex_3302_);
v_fst_3150_ = v___x_3303_;
v_visitedNames_3151_ = v_visitedNames_3283_;
v_visitedLevels_3152_ = v_visitedLevels_3284_;
v_visitedExprs_3153_ = v_visitedExprs_3285_;
v_visitedConstants_3154_ = v_visitedConstants_3286_;
v_noMDataExprs_3155_ = v_noMDataExprs_3287_;
v_exportMData_3156_ = v_exportMData_3288_;
v_exportUnsafe_3157_ = v_exportUnsafe_3289_;
v_ignoreMissing_3158_ = v_ignoreMissing_3290_;
v_recursorMap_3159_ = v_recursorMap_3291_;
goto v___jp_3149_;
}
case 3:
{
lean_object* v_u_3304_; lean_object* v___x_3305_; 
v_u_3304_ = lean_ctor_get(v_e_3130_, 0);
lean_inc(v_u_3304_);
v___x_3305_ = l___private_LeanExport_Basic_0__LeanExport_dumpLevel(v_u_3304_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3305_) == 0)
{
lean_object* v_a_3306_; lean_object* v___x_3308_; uint8_t v_isShared_3309_; uint8_t v_isSharedCheck_3315_; 
v_a_3306_ = lean_ctor_get(v___x_3305_, 0);
v_isSharedCheck_3315_ = !lean_is_exclusive(v___x_3305_);
if (v_isSharedCheck_3315_ == 0)
{
v___x_3308_ = v___x_3305_;
v_isShared_3309_ = v_isSharedCheck_3315_;
goto v_resetjp_3307_;
}
else
{
lean_inc(v_a_3306_);
lean_dec(v___x_3305_);
v___x_3308_ = lean_box(0);
v_isShared_3309_ = v_isSharedCheck_3315_;
goto v_resetjp_3307_;
}
v_resetjp_3307_:
{
lean_object* v_fst_3310_; lean_object* v_snd_3311_; lean_object* v___x_3313_; 
v_fst_3310_ = lean_ctor_get(v_a_3306_, 0);
lean_inc(v_fst_3310_);
v_snd_3311_ = lean_ctor_get(v_a_3306_, 1);
lean_inc(v_snd_3311_);
lean_dec(v_a_3306_);
if (v_isShared_3309_ == 0)
{
lean_ctor_set_tag(v___x_3308_, 1);
lean_ctor_set(v___x_3308_, 0, v_fst_3310_);
v___x_3313_ = v___x_3308_;
goto v_reusejp_3312_;
}
else
{
lean_object* v_reuseFailAlloc_3314_; 
v_reuseFailAlloc_3314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3314_, 0, v_fst_3310_);
v___x_3313_ = v_reuseFailAlloc_3314_;
goto v_reusejp_3312_;
}
v_reusejp_3312_:
{
v_fst_3179_ = v___x_3313_;
v_snd_3180_ = v_snd_3311_;
goto v___jp_3178_;
}
}
}
else
{
lean_dec_ref_known(v_e_3130_, 1);
return v___x_3305_;
}
}
case 4:
{
lean_object* v_declName_3316_; lean_object* v_us_3317_; lean_object* v___x_3318_; 
v_declName_3316_ = lean_ctor_get(v_e_3130_, 0);
v_us_3317_ = lean_ctor_get(v_e_3130_, 1);
lean_inc(v_declName_3316_);
v___x_3318_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3316_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3318_) == 0)
{
lean_object* v_a_3319_; lean_object* v_fst_3320_; lean_object* v_snd_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; 
v_a_3319_ = lean_ctor_get(v___x_3318_, 0);
lean_inc(v_a_3319_);
lean_dec_ref_known(v___x_3318_, 1);
v_fst_3320_ = lean_ctor_get(v_a_3319_, 0);
lean_inc(v_fst_3320_);
v_snd_3321_ = lean_ctor_get(v_a_3319_, 1);
lean_inc(v_snd_3321_);
lean_dec(v_a_3319_);
v___x_3322_ = lean_box(0);
lean_inc(v_us_3317_);
v___x_3323_ = l_List_mapM_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpUparams_spec__2(v_us_3317_, v___x_3322_, v_a_3131_, v_snd_3321_);
if (lean_obj_tag(v___x_3323_) == 0)
{
lean_object* v_a_3324_; lean_object* v_fst_3325_; lean_object* v_snd_3326_; lean_object* v___x_3328_; uint8_t v_isShared_3329_; uint8_t v_isSharedCheck_3333_; 
v_a_3324_ = lean_ctor_get(v___x_3323_, 0);
lean_inc(v_a_3324_);
lean_dec_ref_known(v___x_3323_, 1);
v_fst_3325_ = lean_ctor_get(v_a_3324_, 0);
v_snd_3326_ = lean_ctor_get(v_a_3324_, 1);
v_isSharedCheck_3333_ = !lean_is_exclusive(v_a_3324_);
if (v_isSharedCheck_3333_ == 0)
{
v___x_3328_ = v_a_3324_;
v_isShared_3329_ = v_isSharedCheck_3333_;
goto v_resetjp_3327_;
}
else
{
lean_inc(v_snd_3326_);
lean_inc(v_fst_3325_);
lean_dec(v_a_3324_);
v___x_3328_ = lean_box(0);
v_isShared_3329_ = v_isSharedCheck_3333_;
goto v_resetjp_3327_;
}
v_resetjp_3327_:
{
lean_object* v___x_3331_; 
if (v_isShared_3329_ == 0)
{
lean_ctor_set_tag(v___x_3328_, 2);
lean_ctor_set(v___x_3328_, 1, v_fst_3325_);
lean_ctor_set(v___x_3328_, 0, v_fst_3320_);
v___x_3331_ = v___x_3328_;
goto v_reusejp_3330_;
}
else
{
lean_object* v_reuseFailAlloc_3332_; 
v_reuseFailAlloc_3332_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3332_, 0, v_fst_3320_);
lean_ctor_set(v_reuseFailAlloc_3332_, 1, v_fst_3325_);
v___x_3331_ = v_reuseFailAlloc_3332_;
goto v_reusejp_3330_;
}
v_reusejp_3330_:
{
v_fst_3179_ = v___x_3331_;
v_snd_3180_ = v_snd_3326_;
goto v___jp_3178_;
}
}
}
else
{
lean_object* v_a_3334_; lean_object* v___x_3336_; uint8_t v_isShared_3337_; uint8_t v_isSharedCheck_3341_; 
lean_dec(v_fst_3320_);
lean_dec_ref_known(v_e_3130_, 2);
v_a_3334_ = lean_ctor_get(v___x_3323_, 0);
v_isSharedCheck_3341_ = !lean_is_exclusive(v___x_3323_);
if (v_isSharedCheck_3341_ == 0)
{
v___x_3336_ = v___x_3323_;
v_isShared_3337_ = v_isSharedCheck_3341_;
goto v_resetjp_3335_;
}
else
{
lean_inc(v_a_3334_);
lean_dec(v___x_3323_);
v___x_3336_ = lean_box(0);
v_isShared_3337_ = v_isSharedCheck_3341_;
goto v_resetjp_3335_;
}
v_resetjp_3335_:
{
lean_object* v___x_3339_; 
if (v_isShared_3337_ == 0)
{
v___x_3339_ = v___x_3336_;
goto v_reusejp_3338_;
}
else
{
lean_object* v_reuseFailAlloc_3340_; 
v_reuseFailAlloc_3340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3340_, 0, v_a_3334_);
v___x_3339_ = v_reuseFailAlloc_3340_;
goto v_reusejp_3338_;
}
v_reusejp_3338_:
{
return v___x_3339_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3130_, 2);
return v___x_3318_;
}
}
case 5:
{
lean_object* v_fn_3342_; lean_object* v_arg_3343_; lean_object* v___x_3344_; 
v_fn_3342_ = lean_ctor_get(v_e_3130_, 0);
v_arg_3343_ = lean_ctor_get(v_e_3130_, 1);
lean_inc_ref(v_fn_3342_);
v___x_3344_ = l_LeanExport_dumpExprAux(v_fn_3342_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3344_) == 0)
{
lean_object* v_a_3345_; lean_object* v_fst_3346_; lean_object* v_snd_3347_; lean_object* v___x_3348_; 
v_a_3345_ = lean_ctor_get(v___x_3344_, 0);
lean_inc(v_a_3345_);
lean_dec_ref_known(v___x_3344_, 1);
v_fst_3346_ = lean_ctor_get(v_a_3345_, 0);
lean_inc(v_fst_3346_);
v_snd_3347_ = lean_ctor_get(v_a_3345_, 1);
lean_inc(v_snd_3347_);
lean_dec(v_a_3345_);
lean_inc_ref(v_arg_3343_);
v___x_3348_ = l_LeanExport_dumpExprAux(v_arg_3343_, v_a_3131_, v_snd_3347_);
if (lean_obj_tag(v___x_3348_) == 0)
{
lean_object* v_a_3349_; lean_object* v_fst_3350_; lean_object* v_snd_3351_; lean_object* v___x_3353_; uint8_t v_isShared_3354_; uint8_t v_isSharedCheck_3358_; 
v_a_3349_ = lean_ctor_get(v___x_3348_, 0);
lean_inc(v_a_3349_);
lean_dec_ref_known(v___x_3348_, 1);
v_fst_3350_ = lean_ctor_get(v_a_3349_, 0);
v_snd_3351_ = lean_ctor_get(v_a_3349_, 1);
v_isSharedCheck_3358_ = !lean_is_exclusive(v_a_3349_);
if (v_isSharedCheck_3358_ == 0)
{
v___x_3353_ = v_a_3349_;
v_isShared_3354_ = v_isSharedCheck_3358_;
goto v_resetjp_3352_;
}
else
{
lean_inc(v_snd_3351_);
lean_inc(v_fst_3350_);
lean_dec(v_a_3349_);
v___x_3353_ = lean_box(0);
v_isShared_3354_ = v_isSharedCheck_3358_;
goto v_resetjp_3352_;
}
v_resetjp_3352_:
{
lean_object* v___x_3356_; 
if (v_isShared_3354_ == 0)
{
lean_ctor_set_tag(v___x_3353_, 3);
lean_ctor_set(v___x_3353_, 1, v_fst_3350_);
lean_ctor_set(v___x_3353_, 0, v_fst_3346_);
v___x_3356_ = v___x_3353_;
goto v_reusejp_3355_;
}
else
{
lean_object* v_reuseFailAlloc_3357_; 
v_reuseFailAlloc_3357_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3357_, 0, v_fst_3346_);
lean_ctor_set(v_reuseFailAlloc_3357_, 1, v_fst_3350_);
v___x_3356_ = v_reuseFailAlloc_3357_;
goto v_reusejp_3355_;
}
v_reusejp_3355_:
{
v_fst_3179_ = v___x_3356_;
v_snd_3180_ = v_snd_3351_;
goto v___jp_3178_;
}
}
}
else
{
lean_dec(v_fst_3346_);
lean_dec_ref_known(v_e_3130_, 2);
return v___x_3348_;
}
}
else
{
lean_dec_ref_known(v_e_3130_, 2);
return v___x_3344_;
}
}
case 6:
{
lean_object* v_binderName_3359_; lean_object* v_binderType_3360_; lean_object* v_body_3361_; uint8_t v_binderInfo_3362_; lean_object* v___x_3363_; 
v_binderName_3359_ = lean_ctor_get(v_e_3130_, 0);
v_binderType_3360_ = lean_ctor_get(v_e_3130_, 1);
v_body_3361_ = lean_ctor_get(v_e_3130_, 2);
v_binderInfo_3362_ = lean_ctor_get_uint8(v_e_3130_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3359_);
v___x_3363_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3359_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3363_) == 0)
{
lean_object* v_a_3364_; lean_object* v_fst_3365_; lean_object* v_snd_3366_; lean_object* v___x_3367_; 
v_a_3364_ = lean_ctor_get(v___x_3363_, 0);
lean_inc(v_a_3364_);
lean_dec_ref_known(v___x_3363_, 1);
v_fst_3365_ = lean_ctor_get(v_a_3364_, 0);
lean_inc(v_fst_3365_);
v_snd_3366_ = lean_ctor_get(v_a_3364_, 1);
lean_inc(v_snd_3366_);
lean_dec(v_a_3364_);
lean_inc_ref(v_binderType_3360_);
v___x_3367_ = l_LeanExport_dumpExprAux(v_binderType_3360_, v_a_3131_, v_snd_3366_);
if (lean_obj_tag(v___x_3367_) == 0)
{
lean_object* v_a_3368_; lean_object* v_fst_3369_; lean_object* v_snd_3370_; lean_object* v___x_3371_; 
v_a_3368_ = lean_ctor_get(v___x_3367_, 0);
lean_inc(v_a_3368_);
lean_dec_ref_known(v___x_3367_, 1);
v_fst_3369_ = lean_ctor_get(v_a_3368_, 0);
lean_inc(v_fst_3369_);
v_snd_3370_ = lean_ctor_get(v_a_3368_, 1);
lean_inc(v_snd_3370_);
lean_dec(v_a_3368_);
lean_inc_ref(v_body_3361_);
v___x_3371_ = l_LeanExport_dumpExprAux(v_body_3361_, v_a_3131_, v_snd_3370_);
if (lean_obj_tag(v___x_3371_) == 0)
{
lean_object* v_a_3372_; lean_object* v_fst_3373_; lean_object* v_snd_3374_; uint8_t v___x_3375_; lean_object* v___x_3376_; 
v_a_3372_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_a_3372_);
lean_dec_ref_known(v___x_3371_, 1);
v_fst_3373_ = lean_ctor_get(v_a_3372_, 0);
lean_inc(v_fst_3373_);
v_snd_3374_ = lean_ctor_get(v_a_3372_, 1);
lean_inc(v_snd_3374_);
lean_dec(v_a_3372_);
v___x_3375_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3362_);
v___x_3376_ = lean_alloc_ctor(4, 3, 1);
lean_ctor_set(v___x_3376_, 0, v_fst_3365_);
lean_ctor_set(v___x_3376_, 1, v_fst_3369_);
lean_ctor_set(v___x_3376_, 2, v_fst_3373_);
lean_ctor_set_uint8(v___x_3376_, sizeof(void*)*3, v___x_3375_);
v_fst_3179_ = v___x_3376_;
v_snd_3180_ = v_snd_3374_;
goto v___jp_3178_;
}
else
{
lean_dec(v_fst_3369_);
lean_dec(v_fst_3365_);
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3371_;
}
}
else
{
lean_dec(v_fst_3365_);
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3367_;
}
}
else
{
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3363_;
}
}
case 7:
{
lean_object* v_binderName_3377_; lean_object* v_binderType_3378_; lean_object* v_body_3379_; uint8_t v_binderInfo_3380_; lean_object* v___x_3381_; 
v_binderName_3377_ = lean_ctor_get(v_e_3130_, 0);
v_binderType_3378_ = lean_ctor_get(v_e_3130_, 1);
v_body_3379_ = lean_ctor_get(v_e_3130_, 2);
v_binderInfo_3380_ = lean_ctor_get_uint8(v_e_3130_, sizeof(void*)*3 + 8);
lean_inc(v_binderName_3377_);
v___x_3381_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_binderName_3377_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3381_) == 0)
{
lean_object* v_a_3382_; lean_object* v_fst_3383_; lean_object* v_snd_3384_; lean_object* v___x_3385_; 
v_a_3382_ = lean_ctor_get(v___x_3381_, 0);
lean_inc(v_a_3382_);
lean_dec_ref_known(v___x_3381_, 1);
v_fst_3383_ = lean_ctor_get(v_a_3382_, 0);
lean_inc(v_fst_3383_);
v_snd_3384_ = lean_ctor_get(v_a_3382_, 1);
lean_inc(v_snd_3384_);
lean_dec(v_a_3382_);
lean_inc_ref(v_binderType_3378_);
v___x_3385_ = l_LeanExport_dumpExprAux(v_binderType_3378_, v_a_3131_, v_snd_3384_);
if (lean_obj_tag(v___x_3385_) == 0)
{
lean_object* v_a_3386_; lean_object* v_fst_3387_; lean_object* v_snd_3388_; lean_object* v___x_3389_; 
v_a_3386_ = lean_ctor_get(v___x_3385_, 0);
lean_inc(v_a_3386_);
lean_dec_ref_known(v___x_3385_, 1);
v_fst_3387_ = lean_ctor_get(v_a_3386_, 0);
lean_inc(v_fst_3387_);
v_snd_3388_ = lean_ctor_get(v_a_3386_, 1);
lean_inc(v_snd_3388_);
lean_dec(v_a_3386_);
lean_inc_ref(v_body_3379_);
v___x_3389_ = l_LeanExport_dumpExprAux(v_body_3379_, v_a_3131_, v_snd_3388_);
if (lean_obj_tag(v___x_3389_) == 0)
{
lean_object* v_a_3390_; lean_object* v_fst_3391_; lean_object* v_snd_3392_; uint8_t v___x_3393_; lean_object* v___x_3394_; 
v_a_3390_ = lean_ctor_get(v___x_3389_, 0);
lean_inc(v_a_3390_);
lean_dec_ref_known(v___x_3389_, 1);
v_fst_3391_ = lean_ctor_get(v_a_3390_, 0);
lean_inc(v_fst_3391_);
v_snd_3392_ = lean_ctor_get(v_a_3390_, 1);
lean_inc(v_snd_3392_);
lean_dec(v_a_3390_);
v___x_3393_ = l___private_LeanExport_Basic_0__Lean_BinderInfo_toRec(v_binderInfo_3380_);
v___x_3394_ = lean_alloc_ctor(5, 3, 1);
lean_ctor_set(v___x_3394_, 0, v_fst_3383_);
lean_ctor_set(v___x_3394_, 1, v_fst_3387_);
lean_ctor_set(v___x_3394_, 2, v_fst_3391_);
lean_ctor_set_uint8(v___x_3394_, sizeof(void*)*3, v___x_3393_);
v_fst_3179_ = v___x_3394_;
v_snd_3180_ = v_snd_3392_;
goto v___jp_3178_;
}
else
{
lean_dec(v_fst_3387_);
lean_dec(v_fst_3383_);
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3389_;
}
}
else
{
lean_dec(v_fst_3383_);
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3385_;
}
}
else
{
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3381_;
}
}
case 8:
{
lean_object* v_declName_3395_; lean_object* v_type_3396_; lean_object* v_value_3397_; lean_object* v_body_3398_; uint8_t v_nondep_3399_; lean_object* v___x_3400_; 
v_declName_3395_ = lean_ctor_get(v_e_3130_, 0);
v_type_3396_ = lean_ctor_get(v_e_3130_, 1);
v_value_3397_ = lean_ctor_get(v_e_3130_, 2);
v_body_3398_ = lean_ctor_get(v_e_3130_, 3);
v_nondep_3399_ = lean_ctor_get_uint8(v_e_3130_, sizeof(void*)*4 + 8);
lean_inc(v_declName_3395_);
v___x_3400_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_declName_3395_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3400_) == 0)
{
lean_object* v_a_3401_; lean_object* v_fst_3402_; lean_object* v_snd_3403_; lean_object* v___x_3404_; 
v_a_3401_ = lean_ctor_get(v___x_3400_, 0);
lean_inc(v_a_3401_);
lean_dec_ref_known(v___x_3400_, 1);
v_fst_3402_ = lean_ctor_get(v_a_3401_, 0);
lean_inc(v_fst_3402_);
v_snd_3403_ = lean_ctor_get(v_a_3401_, 1);
lean_inc(v_snd_3403_);
lean_dec(v_a_3401_);
lean_inc_ref(v_type_3396_);
v___x_3404_ = l_LeanExport_dumpExprAux(v_type_3396_, v_a_3131_, v_snd_3403_);
if (lean_obj_tag(v___x_3404_) == 0)
{
lean_object* v_a_3405_; lean_object* v_fst_3406_; lean_object* v_snd_3407_; lean_object* v___x_3408_; 
v_a_3405_ = lean_ctor_get(v___x_3404_, 0);
lean_inc(v_a_3405_);
lean_dec_ref_known(v___x_3404_, 1);
v_fst_3406_ = lean_ctor_get(v_a_3405_, 0);
lean_inc(v_fst_3406_);
v_snd_3407_ = lean_ctor_get(v_a_3405_, 1);
lean_inc(v_snd_3407_);
lean_dec(v_a_3405_);
lean_inc_ref(v_value_3397_);
v___x_3408_ = l_LeanExport_dumpExprAux(v_value_3397_, v_a_3131_, v_snd_3407_);
if (lean_obj_tag(v___x_3408_) == 0)
{
lean_object* v_a_3409_; lean_object* v_fst_3410_; lean_object* v_snd_3411_; lean_object* v___x_3412_; 
v_a_3409_ = lean_ctor_get(v___x_3408_, 0);
lean_inc(v_a_3409_);
lean_dec_ref_known(v___x_3408_, 1);
v_fst_3410_ = lean_ctor_get(v_a_3409_, 0);
lean_inc(v_fst_3410_);
v_snd_3411_ = lean_ctor_get(v_a_3409_, 1);
lean_inc(v_snd_3411_);
lean_dec(v_a_3409_);
lean_inc_ref(v_body_3398_);
v___x_3412_ = l_LeanExport_dumpExprAux(v_body_3398_, v_a_3131_, v_snd_3411_);
if (lean_obj_tag(v___x_3412_) == 0)
{
lean_object* v_a_3413_; lean_object* v_fst_3414_; lean_object* v_snd_3415_; lean_object* v___x_3416_; 
v_a_3413_ = lean_ctor_get(v___x_3412_, 0);
lean_inc(v_a_3413_);
lean_dec_ref_known(v___x_3412_, 1);
v_fst_3414_ = lean_ctor_get(v_a_3413_, 0);
lean_inc(v_fst_3414_);
v_snd_3415_ = lean_ctor_get(v_a_3413_, 1);
lean_inc(v_snd_3415_);
lean_dec(v_a_3413_);
v___x_3416_ = lean_alloc_ctor(6, 4, 1);
lean_ctor_set(v___x_3416_, 0, v_fst_3402_);
lean_ctor_set(v___x_3416_, 1, v_fst_3406_);
lean_ctor_set(v___x_3416_, 2, v_fst_3410_);
lean_ctor_set(v___x_3416_, 3, v_fst_3414_);
lean_ctor_set_uint8(v___x_3416_, sizeof(void*)*4, v_nondep_3399_);
v_fst_3179_ = v___x_3416_;
v_snd_3180_ = v_snd_3415_;
goto v___jp_3178_;
}
else
{
lean_dec(v_fst_3410_);
lean_dec(v_fst_3406_);
lean_dec(v_fst_3402_);
lean_dec_ref_known(v_e_3130_, 4);
return v___x_3412_;
}
}
else
{
lean_dec(v_fst_3406_);
lean_dec(v_fst_3402_);
lean_dec_ref_known(v_e_3130_, 4);
return v___x_3408_;
}
}
else
{
lean_dec(v_fst_3402_);
lean_dec_ref_known(v_e_3130_, 4);
return v___x_3404_;
}
}
else
{
lean_dec_ref_known(v_e_3130_, 4);
return v___x_3400_;
}
}
case 9:
{
lean_object* v_a_3417_; 
v_a_3417_ = lean_ctor_get(v_e_3130_, 0);
lean_inc_ref(v_a_3417_);
switch(lean_obj_tag(v_a_3417_))
{
case 0:
{
lean_object* v_val_3418_; lean_object* v___x_3420_; uint8_t v_isShared_3421_; uint8_t v_isSharedCheck_3436_; 
v_val_3418_ = lean_ctor_get(v_a_3417_, 0);
v_isSharedCheck_3436_ = !lean_is_exclusive(v_a_3417_);
if (v_isSharedCheck_3436_ == 0)
{
v___x_3420_ = v_a_3417_;
v_isShared_3421_ = v_isSharedCheck_3436_;
goto v_resetjp_3419_;
}
else
{
lean_inc(v_val_3418_);
lean_dec(v_a_3417_);
v___x_3420_ = lean_box(0);
v_isShared_3421_ = v_isSharedCheck_3436_;
goto v_resetjp_3419_;
}
v_resetjp_3419_:
{
lean_object* v___x_3422_; 
v___x_3422_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3422_) == 0)
{
lean_object* v_a_3423_; lean_object* v_snd_3424_; lean_object* v___x_3426_; 
v_a_3423_ = lean_ctor_get(v___x_3422_, 0);
lean_inc(v_a_3423_);
lean_dec_ref_known(v___x_3422_, 1);
v_snd_3424_ = lean_ctor_get(v_a_3423_, 1);
lean_inc(v_snd_3424_);
lean_dec(v_a_3423_);
if (v_isShared_3421_ == 0)
{
lean_ctor_set_tag(v___x_3420_, 8);
v___x_3426_ = v___x_3420_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_val_3418_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
v_fst_3179_ = v___x_3426_;
v_snd_3180_ = v_snd_3424_;
goto v___jp_3178_;
}
}
else
{
lean_object* v_a_3428_; lean_object* v___x_3430_; uint8_t v_isShared_3431_; uint8_t v_isSharedCheck_3435_; 
lean_del_object(v___x_3420_);
lean_dec(v_val_3418_);
lean_dec_ref_known(v_e_3130_, 1);
v_a_3428_ = lean_ctor_get(v___x_3422_, 0);
v_isSharedCheck_3435_ = !lean_is_exclusive(v___x_3422_);
if (v_isSharedCheck_3435_ == 0)
{
v___x_3430_ = v___x_3422_;
v_isShared_3431_ = v_isSharedCheck_3435_;
goto v_resetjp_3429_;
}
else
{
lean_inc(v_a_3428_);
lean_dec(v___x_3422_);
v___x_3430_ = lean_box(0);
v_isShared_3431_ = v_isSharedCheck_3435_;
goto v_resetjp_3429_;
}
v_resetjp_3429_:
{
lean_object* v___x_3433_; 
if (v_isShared_3431_ == 0)
{
v___x_3433_ = v___x_3430_;
goto v_reusejp_3432_;
}
else
{
lean_object* v_reuseFailAlloc_3434_; 
v_reuseFailAlloc_3434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3434_, 0, v_a_3428_);
v___x_3433_ = v_reuseFailAlloc_3434_;
goto v_reusejp_3432_;
}
v_reusejp_3432_:
{
return v___x_3433_;
}
}
}
}
}
case 1:
{
lean_object* v_val_3437_; lean_object* v___x_3439_; uint8_t v_isShared_3440_; uint8_t v_isSharedCheck_3455_; 
v_val_3437_ = lean_ctor_get(v_a_3417_, 0);
v_isSharedCheck_3455_ = !lean_is_exclusive(v_a_3417_);
if (v_isSharedCheck_3455_ == 0)
{
v___x_3439_ = v_a_3417_;
v_isShared_3440_ = v_isSharedCheck_3455_;
goto v_resetjp_3438_;
}
else
{
lean_inc(v_val_3437_);
lean_dec(v_a_3417_);
v___x_3439_ = lean_box(0);
v_isShared_3440_ = v_isSharedCheck_3455_;
goto v_resetjp_3438_;
}
v_resetjp_3438_:
{
lean_object* v___x_3441_; 
v___x_3441_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3441_) == 0)
{
lean_object* v_a_3442_; lean_object* v_snd_3443_; lean_object* v___x_3445_; 
v_a_3442_ = lean_ctor_get(v___x_3441_, 0);
lean_inc(v_a_3442_);
lean_dec_ref_known(v___x_3441_, 1);
v_snd_3443_ = lean_ctor_get(v_a_3442_, 1);
lean_inc(v_snd_3443_);
lean_dec(v_a_3442_);
if (v_isShared_3440_ == 0)
{
lean_ctor_set_tag(v___x_3439_, 9);
v___x_3445_ = v___x_3439_;
goto v_reusejp_3444_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v_val_3437_);
v___x_3445_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3444_;
}
v_reusejp_3444_:
{
v_fst_3179_ = v___x_3445_;
v_snd_3180_ = v_snd_3443_;
goto v___jp_3178_;
}
}
else
{
lean_object* v_a_3447_; lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3454_; 
lean_del_object(v___x_3439_);
lean_dec_ref(v_val_3437_);
lean_dec_ref_known(v_e_3130_, 1);
v_a_3447_ = lean_ctor_get(v___x_3441_, 0);
v_isSharedCheck_3454_ = !lean_is_exclusive(v___x_3441_);
if (v_isSharedCheck_3454_ == 0)
{
v___x_3449_ = v___x_3441_;
v_isShared_3450_ = v_isSharedCheck_3454_;
goto v_resetjp_3448_;
}
else
{
lean_inc(v_a_3447_);
lean_dec(v___x_3441_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3454_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
lean_object* v___x_3452_; 
if (v_isShared_3450_ == 0)
{
v___x_3452_ = v___x_3449_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3453_; 
v_reuseFailAlloc_3453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3453_, 0, v_a_3447_);
v___x_3452_ = v_reuseFailAlloc_3453_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
return v___x_3452_;
}
}
}
}
}
default: 
{
lean_object* v_val_3456_; lean_object* v___x_3458_; uint8_t v_isShared_3459_; uint8_t v_isSharedCheck_3474_; 
v_val_3456_ = lean_ctor_get(v_a_3417_, 0);
v_isSharedCheck_3474_ = !lean_is_exclusive(v_a_3417_);
if (v_isSharedCheck_3474_ == 0)
{
v___x_3458_ = v_a_3417_;
v_isShared_3459_ = v_isSharedCheck_3474_;
goto v_resetjp_3457_;
}
else
{
lean_inc(v_val_3456_);
lean_dec(v_a_3417_);
v___x_3458_ = lean_box(0);
v_isShared_3459_ = v_isSharedCheck_3474_;
goto v_resetjp_3457_;
}
v_resetjp_3457_:
{
lean_object* v___x_3460_; 
v___x_3460_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3460_) == 0)
{
lean_object* v_a_3461_; lean_object* v_snd_3462_; lean_object* v___x_3464_; 
v_a_3461_ = lean_ctor_get(v___x_3460_, 0);
lean_inc(v_a_3461_);
lean_dec_ref_known(v___x_3460_, 1);
v_snd_3462_ = lean_ctor_get(v_a_3461_, 1);
lean_inc(v_snd_3462_);
lean_dec(v_a_3461_);
if (v_isShared_3459_ == 0)
{
lean_ctor_set_tag(v___x_3458_, 10);
v___x_3464_ = v___x_3458_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3465_; 
v_reuseFailAlloc_3465_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3465_, 0, v_val_3456_);
v___x_3464_ = v_reuseFailAlloc_3465_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
v_fst_3179_ = v___x_3464_;
v_snd_3180_ = v_snd_3462_;
goto v___jp_3178_;
}
}
else
{
lean_object* v_a_3466_; lean_object* v___x_3468_; uint8_t v_isShared_3469_; uint8_t v_isSharedCheck_3473_; 
lean_del_object(v___x_3458_);
lean_dec_ref(v_val_3456_);
lean_dec_ref_known(v_e_3130_, 1);
v_a_3466_ = lean_ctor_get(v___x_3460_, 0);
v_isSharedCheck_3473_ = !lean_is_exclusive(v___x_3460_);
if (v_isSharedCheck_3473_ == 0)
{
v___x_3468_ = v___x_3460_;
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
else
{
lean_inc(v_a_3466_);
lean_dec(v___x_3460_);
v___x_3468_ = lean_box(0);
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
v_resetjp_3467_:
{
lean_object* v___x_3471_; 
if (v_isShared_3469_ == 0)
{
v___x_3471_ = v___x_3468_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v_a_3466_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
}
}
}
}
}
case 10:
{
lean_object* v___x_3475_; lean_object* v___x_3476_; 
v___x_3475_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__1, &l_LeanExport_dumpExprAux___closed__1_once, _init_l_LeanExport_dumpExprAux___closed__1);
v___x_3476_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3475_, v_a_3131_, v_a_3132_);
v___y_3191_ = v___x_3476_;
goto v___jp_3190_;
}
case 11:
{
lean_object* v_typeName_3477_; lean_object* v_idx_3478_; lean_object* v_struct_3479_; lean_object* v___x_3480_; 
v_typeName_3477_ = lean_ctor_get(v_e_3130_, 0);
v_idx_3478_ = lean_ctor_get(v_e_3130_, 1);
v_struct_3479_ = lean_ctor_get(v_e_3130_, 2);
lean_inc(v_typeName_3477_);
v___x_3480_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_typeName_3477_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3480_) == 0)
{
lean_object* v_a_3481_; lean_object* v_fst_3482_; lean_object* v_snd_3483_; lean_object* v___x_3484_; 
v_a_3481_ = lean_ctor_get(v___x_3480_, 0);
lean_inc(v_a_3481_);
lean_dec_ref_known(v___x_3480_, 1);
v_fst_3482_ = lean_ctor_get(v_a_3481_, 0);
lean_inc(v_fst_3482_);
v_snd_3483_ = lean_ctor_get(v_a_3481_, 1);
lean_inc(v_snd_3483_);
lean_dec(v_a_3481_);
lean_inc_ref(v_struct_3479_);
v___x_3484_ = l_LeanExport_dumpExprAux(v_struct_3479_, v_a_3131_, v_snd_3483_);
if (lean_obj_tag(v___x_3484_) == 0)
{
lean_object* v_a_3485_; lean_object* v_fst_3486_; lean_object* v_snd_3487_; lean_object* v___x_3488_; 
v_a_3485_ = lean_ctor_get(v___x_3484_, 0);
lean_inc(v_a_3485_);
lean_dec_ref_known(v___x_3484_, 1);
v_fst_3486_ = lean_ctor_get(v_a_3485_, 0);
lean_inc(v_fst_3486_);
v_snd_3487_ = lean_ctor_get(v_a_3485_, 1);
lean_inc(v_snd_3487_);
lean_dec(v_a_3485_);
lean_inc(v_idx_3478_);
v___x_3488_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_3488_, 0, v_fst_3482_);
lean_ctor_set(v___x_3488_, 1, v_idx_3478_);
lean_ctor_set(v___x_3488_, 2, v_fst_3486_);
v_fst_3179_ = v___x_3488_;
v_snd_3180_ = v_snd_3487_;
goto v___jp_3178_;
}
else
{
lean_dec(v_fst_3482_);
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3484_;
}
}
else
{
lean_dec_ref_known(v_e_3130_, 3);
return v___x_3480_;
}
}
default: 
{
lean_object* v___x_3489_; lean_object* v___x_3490_; 
v___x_3489_ = lean_obj_once(&l_LeanExport_dumpExprAux___closed__3, &l_LeanExport_dumpExprAux___closed__3_once, _init_l_LeanExport_dumpExprAux___closed__3);
v___x_3490_ = l_panic___at___00LeanExport_dumpExprAux_spec__24(v___x_3489_, v_a_3131_, v_a_3132_);
v___y_3191_ = v___x_3490_;
goto v___jp_3190_;
}
}
}
}
v___jp_3134_:
{
lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; 
lean_inc(v___y_3135_);
v___x_3145_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Basic_0__LeanExport_removeMData_spec__0___redArg(v_visitedExprs_3138_, v_e_3130_, v___y_3135_);
v___x_3146_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_3146_, 0, v_visitedNames_3136_);
lean_ctor_set(v___x_3146_, 1, v_visitedLevels_3137_);
lean_ctor_set(v___x_3146_, 2, v___x_3145_);
lean_ctor_set(v___x_3146_, 3, v_visitedConstants_3139_);
lean_ctor_set(v___x_3146_, 4, v_noMDataExprs_3140_);
lean_ctor_set(v___x_3146_, 5, v_recursorMap_3144_);
lean_ctor_set_uint8(v___x_3146_, sizeof(void*)*6, v_exportMData_3141_);
lean_ctor_set_uint8(v___x_3146_, sizeof(void*)*6 + 1, v_exportUnsafe_3142_);
lean_ctor_set_uint8(v___x_3146_, sizeof(void*)*6 + 2, v_ignoreMissing_3143_);
v___x_3147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3147_, 0, v___y_3135_);
lean_ctor_set(v___x_3147_, 1, v___x_3146_);
v___x_3148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3148_, 0, v___x_3147_);
return v___x_3148_;
}
v___jp_3149_:
{
lean_object* v_size_3160_; lean_object* v_out_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; uint8_t v___x_3168_; 
v_size_3160_ = lean_ctor_get(v_visitedExprs_3153_, 0);
lean_inc(v_size_3160_);
v_out_3161_ = lean_ctor_get(v_a_3131_, 1);
v___x_3162_ = lean_st_ref_take(v_out_3161_);
v___x_3163_ = l_LeanExport_Scan_writeExprLine(v_size_3160_, v_fst_3150_, v___x_3162_);
lean_dec_ref(v_fst_3150_);
v___x_3164_ = lean_st_ref_put(v_out_3161_, v___x_3163_);
v___x_3165_ = lean_st_ref_get(v_out_3161_);
v___x_3166_ = lean_unsigned_to_nat(1048576u);
v___x_3167_ = lean_byte_array_size(v___x_3165_);
lean_dec(v___x_3165_);
v___x_3168_ = lean_nat_dec_le(v___x_3166_, v___x_3167_);
if (v___x_3168_ == 0)
{
v___y_3135_ = v_size_3160_;
v_visitedNames_3136_ = v_visitedNames_3151_;
v_visitedLevels_3137_ = v_visitedLevels_3152_;
v_visitedExprs_3138_ = v_visitedExprs_3153_;
v_visitedConstants_3139_ = v_visitedConstants_3154_;
v_noMDataExprs_3140_ = v_noMDataExprs_3155_;
v_exportMData_3141_ = v_exportMData_3156_;
v_exportUnsafe_3142_ = v_exportUnsafe_3157_;
v_ignoreMissing_3143_ = v_ignoreMissing_3158_;
v_recursorMap_3144_ = v_recursorMap_3159_;
goto v___jp_3134_;
}
else
{
lean_object* v___x_3169_; 
v___x_3169_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_3161_);
if (lean_obj_tag(v___x_3169_) == 0)
{
lean_dec_ref_known(v___x_3169_, 1);
v___y_3135_ = v_size_3160_;
v_visitedNames_3136_ = v_visitedNames_3151_;
v_visitedLevels_3137_ = v_visitedLevels_3152_;
v_visitedExprs_3138_ = v_visitedExprs_3153_;
v_visitedConstants_3139_ = v_visitedConstants_3154_;
v_noMDataExprs_3140_ = v_noMDataExprs_3155_;
v_exportMData_3141_ = v_exportMData_3156_;
v_exportUnsafe_3142_ = v_exportUnsafe_3157_;
v_ignoreMissing_3143_ = v_ignoreMissing_3158_;
v_recursorMap_3144_ = v_recursorMap_3159_;
goto v___jp_3134_;
}
else
{
lean_object* v_a_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3177_; 
lean_dec(v_size_3160_);
lean_dec(v_recursorMap_3159_);
lean_dec_ref(v_noMDataExprs_3155_);
lean_dec_ref(v_visitedConstants_3154_);
lean_dec_ref(v_visitedExprs_3153_);
lean_dec_ref(v_visitedLevels_3152_);
lean_dec_ref(v_visitedNames_3151_);
lean_dec_ref(v_e_3130_);
v_a_3170_ = lean_ctor_get(v___x_3169_, 0);
v_isSharedCheck_3177_ = !lean_is_exclusive(v___x_3169_);
if (v_isSharedCheck_3177_ == 0)
{
v___x_3172_ = v___x_3169_;
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_a_3170_);
lean_dec(v___x_3169_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
lean_object* v___x_3175_; 
if (v_isShared_3173_ == 0)
{
v___x_3175_ = v___x_3172_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3176_; 
v_reuseFailAlloc_3176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3176_, 0, v_a_3170_);
v___x_3175_ = v_reuseFailAlloc_3176_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
return v___x_3175_;
}
}
}
}
}
v___jp_3178_:
{
lean_object* v_visitedNames_3181_; lean_object* v_visitedLevels_3182_; lean_object* v_visitedExprs_3183_; lean_object* v_visitedConstants_3184_; lean_object* v_noMDataExprs_3185_; uint8_t v_exportMData_3186_; uint8_t v_exportUnsafe_3187_; uint8_t v_ignoreMissing_3188_; lean_object* v_recursorMap_3189_; 
v_visitedNames_3181_ = lean_ctor_get(v_snd_3180_, 0);
lean_inc_ref(v_visitedNames_3181_);
v_visitedLevels_3182_ = lean_ctor_get(v_snd_3180_, 1);
lean_inc_ref(v_visitedLevels_3182_);
v_visitedExprs_3183_ = lean_ctor_get(v_snd_3180_, 2);
lean_inc_ref(v_visitedExprs_3183_);
v_visitedConstants_3184_ = lean_ctor_get(v_snd_3180_, 3);
lean_inc_ref(v_visitedConstants_3184_);
v_noMDataExprs_3185_ = lean_ctor_get(v_snd_3180_, 4);
lean_inc_ref(v_noMDataExprs_3185_);
v_exportMData_3186_ = lean_ctor_get_uint8(v_snd_3180_, sizeof(void*)*6);
v_exportUnsafe_3187_ = lean_ctor_get_uint8(v_snd_3180_, sizeof(void*)*6 + 1);
v_ignoreMissing_3188_ = lean_ctor_get_uint8(v_snd_3180_, sizeof(void*)*6 + 2);
v_recursorMap_3189_ = lean_ctor_get(v_snd_3180_, 5);
lean_inc(v_recursorMap_3189_);
lean_dec_ref(v_snd_3180_);
v_fst_3150_ = v_fst_3179_;
v_visitedNames_3151_ = v_visitedNames_3181_;
v_visitedLevels_3152_ = v_visitedLevels_3182_;
v_visitedExprs_3153_ = v_visitedExprs_3183_;
v_visitedConstants_3154_ = v_visitedConstants_3184_;
v_noMDataExprs_3155_ = v_noMDataExprs_3185_;
v_exportMData_3156_ = v_exportMData_3186_;
v_exportUnsafe_3157_ = v_exportUnsafe_3187_;
v_ignoreMissing_3158_ = v_ignoreMissing_3188_;
v_recursorMap_3159_ = v_recursorMap_3189_;
goto v___jp_3149_;
}
v___jp_3190_:
{
if (lean_obj_tag(v___y_3191_) == 0)
{
lean_object* v_a_3192_; lean_object* v_fst_3193_; lean_object* v_snd_3194_; 
v_a_3192_ = lean_ctor_get(v___y_3191_, 0);
lean_inc(v_a_3192_);
lean_dec_ref_known(v___y_3191_, 1);
v_fst_3193_ = lean_ctor_get(v_a_3192_, 0);
lean_inc(v_fst_3193_);
v_snd_3194_ = lean_ctor_get(v_a_3192_, 1);
lean_inc(v_snd_3194_);
lean_dec(v_a_3192_);
v_fst_3179_ = v_fst_3193_;
v_snd_3180_ = v_snd_3194_;
goto v___jp_3178_;
}
else
{
lean_object* v_a_3195_; lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3202_; 
lean_dec_ref(v_e_3130_);
v_a_3195_ = lean_ctor_get(v___y_3191_, 0);
v_isSharedCheck_3202_ = !lean_is_exclusive(v___y_3191_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3197_ = v___y_3191_;
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
else
{
lean_inc(v_a_3195_);
lean_dec(v___y_3191_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v___x_3200_; 
if (v_isShared_3198_ == 0)
{
v___x_3200_ = v___x_3197_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_a_3195_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr(lean_object* v_e_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_){
_start:
{
uint8_t v_exportMData_3495_; 
v_exportMData_3495_ = lean_ctor_get_uint8(v_a_3493_, sizeof(void*)*6);
if (v_exportMData_3495_ == 0)
{
lean_object* v_visitedNames_3496_; lean_object* v_visitedLevels_3497_; lean_object* v_visitedExprs_3498_; lean_object* v_visitedConstants_3499_; uint8_t v_exportUnsafe_3500_; uint8_t v_ignoreMissing_3501_; lean_object* v_recursorMap_3502_; lean_object* v___x_3504_; uint8_t v_isShared_3505_; uint8_t v_isSharedCheck_3523_; 
v_visitedNames_3496_ = lean_ctor_get(v_a_3493_, 0);
v_visitedLevels_3497_ = lean_ctor_get(v_a_3493_, 1);
v_visitedExprs_3498_ = lean_ctor_get(v_a_3493_, 2);
v_visitedConstants_3499_ = lean_ctor_get(v_a_3493_, 3);
v_exportUnsafe_3500_ = lean_ctor_get_uint8(v_a_3493_, sizeof(void*)*6 + 1);
v_ignoreMissing_3501_ = lean_ctor_get_uint8(v_a_3493_, sizeof(void*)*6 + 2);
v_recursorMap_3502_ = lean_ctor_get(v_a_3493_, 5);
v_isSharedCheck_3523_ = !lean_is_exclusive(v_a_3493_);
if (v_isSharedCheck_3523_ == 0)
{
lean_object* v_unused_3524_; 
v_unused_3524_ = lean_ctor_get(v_a_3493_, 4);
lean_dec(v_unused_3524_);
v___x_3504_ = v_a_3493_;
v_isShared_3505_ = v_isSharedCheck_3523_;
goto v_resetjp_3503_;
}
else
{
lean_inc(v_recursorMap_3502_);
lean_inc(v_visitedConstants_3499_);
lean_inc(v_visitedExprs_3498_);
lean_inc(v_visitedLevels_3497_);
lean_inc(v_visitedNames_3496_);
lean_dec(v_a_3493_);
v___x_3504_ = lean_box(0);
v_isShared_3505_ = v_isSharedCheck_3523_;
goto v_resetjp_3503_;
}
v_resetjp_3503_:
{
lean_object* v___x_3506_; lean_object* v___x_3508_; 
v___x_3506_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_3505_ == 0)
{
lean_ctor_set(v___x_3504_, 4, v___x_3506_);
v___x_3508_ = v___x_3504_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v_visitedNames_3496_);
lean_ctor_set(v_reuseFailAlloc_3522_, 1, v_visitedLevels_3497_);
lean_ctor_set(v_reuseFailAlloc_3522_, 2, v_visitedExprs_3498_);
lean_ctor_set(v_reuseFailAlloc_3522_, 3, v_visitedConstants_3499_);
lean_ctor_set(v_reuseFailAlloc_3522_, 4, v___x_3506_);
lean_ctor_set(v_reuseFailAlloc_3522_, 5, v_recursorMap_3502_);
lean_ctor_set_uint8(v_reuseFailAlloc_3522_, sizeof(void*)*6, v_exportMData_3495_);
lean_ctor_set_uint8(v_reuseFailAlloc_3522_, sizeof(void*)*6 + 1, v_exportUnsafe_3500_);
lean_ctor_set_uint8(v_reuseFailAlloc_3522_, sizeof(void*)*6 + 2, v_ignoreMissing_3501_);
v___x_3508_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
lean_object* v___x_3509_; 
v___x_3509_ = l___private_LeanExport_Basic_0__LeanExport_removeMData(v_e_3491_, v_a_3492_, v___x_3508_);
if (lean_obj_tag(v___x_3509_) == 0)
{
lean_object* v_a_3510_; lean_object* v_fst_3511_; lean_object* v_snd_3512_; lean_object* v___x_3513_; 
v_a_3510_ = lean_ctor_get(v___x_3509_, 0);
lean_inc(v_a_3510_);
lean_dec_ref_known(v___x_3509_, 1);
v_fst_3511_ = lean_ctor_get(v_a_3510_, 0);
lean_inc(v_fst_3511_);
v_snd_3512_ = lean_ctor_get(v_a_3510_, 1);
lean_inc(v_snd_3512_);
lean_dec(v_a_3510_);
v___x_3513_ = l_LeanExport_dumpExprAux(v_fst_3511_, v_a_3492_, v_snd_3512_);
return v___x_3513_;
}
else
{
lean_object* v_a_3514_; lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3521_; 
v_a_3514_ = lean_ctor_get(v___x_3509_, 0);
v_isSharedCheck_3521_ = !lean_is_exclusive(v___x_3509_);
if (v_isSharedCheck_3521_ == 0)
{
v___x_3516_ = v___x_3509_;
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
else
{
lean_inc(v_a_3514_);
lean_dec(v___x_3509_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
lean_object* v___x_3519_; 
if (v_isShared_3517_ == 0)
{
v___x_3519_ = v___x_3516_;
goto v_reusejp_3518_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v_a_3514_);
v___x_3519_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3518_;
}
v_reusejp_3518_:
{
return v___x_3519_;
}
}
}
}
}
}
else
{
lean_object* v___x_3525_; 
v___x_3525_ = l_LeanExport_dumpExprAux(v_e_3491_, v_a_3492_, v_a_3493_);
return v___x_3525_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(lean_object* v_cv_3526_, lean_object* v_a_3527_, lean_object* v_a_3528_){
_start:
{
lean_object* v_name_3530_; lean_object* v_levelParams_3531_; lean_object* v_type_3532_; lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3589_; 
v_name_3530_ = lean_ctor_get(v_cv_3526_, 0);
v_levelParams_3531_ = lean_ctor_get(v_cv_3526_, 1);
v_type_3532_ = lean_ctor_get(v_cv_3526_, 2);
v_isSharedCheck_3589_ = !lean_is_exclusive(v_cv_3526_);
if (v_isSharedCheck_3589_ == 0)
{
v___x_3534_ = v_cv_3526_;
v_isShared_3535_ = v_isSharedCheck_3589_;
goto v_resetjp_3533_;
}
else
{
lean_inc(v_type_3532_);
lean_inc(v_levelParams_3531_);
lean_inc(v_name_3530_);
lean_dec(v_cv_3526_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3589_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
lean_object* v___x_3536_; 
v___x_3536_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_name_3530_, v_a_3527_, v_a_3528_);
if (lean_obj_tag(v___x_3536_) == 0)
{
lean_object* v_a_3537_; lean_object* v_fst_3538_; lean_object* v_snd_3539_; lean_object* v___x_3540_; 
v_a_3537_ = lean_ctor_get(v___x_3536_, 0);
lean_inc(v_a_3537_);
lean_dec_ref_known(v___x_3536_, 1);
v_fst_3538_ = lean_ctor_get(v_a_3537_, 0);
lean_inc(v_fst_3538_);
v_snd_3539_ = lean_ctor_get(v_a_3537_, 1);
lean_inc(v_snd_3539_);
lean_dec(v_a_3537_);
v___x_3540_ = l___private_LeanExport_Basic_0__LeanExport_dumpUparams(v_levelParams_3531_, v_a_3527_, v_snd_3539_);
if (lean_obj_tag(v___x_3540_) == 0)
{
lean_object* v_a_3541_; lean_object* v_fst_3542_; lean_object* v_snd_3543_; lean_object* v___x_3544_; 
v_a_3541_ = lean_ctor_get(v___x_3540_, 0);
lean_inc(v_a_3541_);
lean_dec_ref_known(v___x_3540_, 1);
v_fst_3542_ = lean_ctor_get(v_a_3541_, 0);
lean_inc(v_fst_3542_);
v_snd_3543_ = lean_ctor_get(v_a_3541_, 1);
lean_inc(v_snd_3543_);
lean_dec(v_a_3541_);
v___x_3544_ = l_LeanExport_dumpExpr(v_type_3532_, v_a_3527_, v_snd_3543_);
if (lean_obj_tag(v___x_3544_) == 0)
{
lean_object* v_a_3545_; lean_object* v___x_3547_; uint8_t v_isShared_3548_; uint8_t v_isSharedCheck_3564_; 
v_a_3545_ = lean_ctor_get(v___x_3544_, 0);
v_isSharedCheck_3564_ = !lean_is_exclusive(v___x_3544_);
if (v_isSharedCheck_3564_ == 0)
{
v___x_3547_ = v___x_3544_;
v_isShared_3548_ = v_isSharedCheck_3564_;
goto v_resetjp_3546_;
}
else
{
lean_inc(v_a_3545_);
lean_dec(v___x_3544_);
v___x_3547_ = lean_box(0);
v_isShared_3548_ = v_isSharedCheck_3564_;
goto v_resetjp_3546_;
}
v_resetjp_3546_:
{
lean_object* v_fst_3549_; lean_object* v_snd_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3563_; 
v_fst_3549_ = lean_ctor_get(v_a_3545_, 0);
v_snd_3550_ = lean_ctor_get(v_a_3545_, 1);
v_isSharedCheck_3563_ = !lean_is_exclusive(v_a_3545_);
if (v_isSharedCheck_3563_ == 0)
{
v___x_3552_ = v_a_3545_;
v_isShared_3553_ = v_isSharedCheck_3563_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_snd_3550_);
lean_inc(v_fst_3549_);
lean_dec(v_a_3545_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3563_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
lean_object* v___x_3555_; 
if (v_isShared_3535_ == 0)
{
lean_ctor_set(v___x_3534_, 2, v_fst_3549_);
lean_ctor_set(v___x_3534_, 1, v_fst_3542_);
lean_ctor_set(v___x_3534_, 0, v_fst_3538_);
v___x_3555_ = v___x_3534_;
goto v_reusejp_3554_;
}
else
{
lean_object* v_reuseFailAlloc_3562_; 
v_reuseFailAlloc_3562_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3562_, 0, v_fst_3538_);
lean_ctor_set(v_reuseFailAlloc_3562_, 1, v_fst_3542_);
lean_ctor_set(v_reuseFailAlloc_3562_, 2, v_fst_3549_);
v___x_3555_ = v_reuseFailAlloc_3562_;
goto v_reusejp_3554_;
}
v_reusejp_3554_:
{
lean_object* v___x_3557_; 
if (v_isShared_3553_ == 0)
{
lean_ctor_set(v___x_3552_, 0, v___x_3555_);
v___x_3557_ = v___x_3552_;
goto v_reusejp_3556_;
}
else
{
lean_object* v_reuseFailAlloc_3561_; 
v_reuseFailAlloc_3561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3561_, 0, v___x_3555_);
lean_ctor_set(v_reuseFailAlloc_3561_, 1, v_snd_3550_);
v___x_3557_ = v_reuseFailAlloc_3561_;
goto v_reusejp_3556_;
}
v_reusejp_3556_:
{
lean_object* v___x_3559_; 
if (v_isShared_3548_ == 0)
{
lean_ctor_set(v___x_3547_, 0, v___x_3557_);
v___x_3559_ = v___x_3547_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v___x_3557_);
v___x_3559_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
return v___x_3559_;
}
}
}
}
}
}
else
{
lean_object* v_a_3565_; lean_object* v___x_3567_; uint8_t v_isShared_3568_; uint8_t v_isSharedCheck_3572_; 
lean_dec(v_fst_3542_);
lean_dec(v_fst_3538_);
lean_del_object(v___x_3534_);
v_a_3565_ = lean_ctor_get(v___x_3544_, 0);
v_isSharedCheck_3572_ = !lean_is_exclusive(v___x_3544_);
if (v_isSharedCheck_3572_ == 0)
{
v___x_3567_ = v___x_3544_;
v_isShared_3568_ = v_isSharedCheck_3572_;
goto v_resetjp_3566_;
}
else
{
lean_inc(v_a_3565_);
lean_dec(v___x_3544_);
v___x_3567_ = lean_box(0);
v_isShared_3568_ = v_isSharedCheck_3572_;
goto v_resetjp_3566_;
}
v_resetjp_3566_:
{
lean_object* v___x_3570_; 
if (v_isShared_3568_ == 0)
{
v___x_3570_ = v___x_3567_;
goto v_reusejp_3569_;
}
else
{
lean_object* v_reuseFailAlloc_3571_; 
v_reuseFailAlloc_3571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3571_, 0, v_a_3565_);
v___x_3570_ = v_reuseFailAlloc_3571_;
goto v_reusejp_3569_;
}
v_reusejp_3569_:
{
return v___x_3570_;
}
}
}
}
else
{
lean_object* v_a_3573_; lean_object* v___x_3575_; uint8_t v_isShared_3576_; uint8_t v_isSharedCheck_3580_; 
lean_dec(v_fst_3538_);
lean_del_object(v___x_3534_);
lean_dec_ref(v_type_3532_);
v_a_3573_ = lean_ctor_get(v___x_3540_, 0);
v_isSharedCheck_3580_ = !lean_is_exclusive(v___x_3540_);
if (v_isSharedCheck_3580_ == 0)
{
v___x_3575_ = v___x_3540_;
v_isShared_3576_ = v_isSharedCheck_3580_;
goto v_resetjp_3574_;
}
else
{
lean_inc(v_a_3573_);
lean_dec(v___x_3540_);
v___x_3575_ = lean_box(0);
v_isShared_3576_ = v_isSharedCheck_3580_;
goto v_resetjp_3574_;
}
v_resetjp_3574_:
{
lean_object* v___x_3578_; 
if (v_isShared_3576_ == 0)
{
v___x_3578_ = v___x_3575_;
goto v_reusejp_3577_;
}
else
{
lean_object* v_reuseFailAlloc_3579_; 
v_reuseFailAlloc_3579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3579_, 0, v_a_3573_);
v___x_3578_ = v_reuseFailAlloc_3579_;
goto v_reusejp_3577_;
}
v_reusejp_3577_:
{
return v___x_3578_;
}
}
}
}
else
{
lean_object* v_a_3581_; lean_object* v___x_3583_; uint8_t v_isShared_3584_; uint8_t v_isSharedCheck_3588_; 
lean_del_object(v___x_3534_);
lean_dec_ref(v_type_3532_);
lean_dec(v_levelParams_3531_);
v_a_3581_ = lean_ctor_get(v___x_3536_, 0);
v_isSharedCheck_3588_ = !lean_is_exclusive(v___x_3536_);
if (v_isSharedCheck_3588_ == 0)
{
v___x_3583_ = v___x_3536_;
v_isShared_3584_ = v_isSharedCheck_3588_;
goto v_resetjp_3582_;
}
else
{
lean_inc(v_a_3581_);
lean_dec(v___x_3536_);
v___x_3583_ = lean_box(0);
v_isShared_3584_ = v_isSharedCheck_3588_;
goto v_resetjp_3582_;
}
v_resetjp_3582_:
{
lean_object* v___x_3586_; 
if (v_isShared_3584_ == 0)
{
v___x_3586_ = v___x_3583_;
goto v_reusejp_3585_;
}
else
{
lean_object* v_reuseFailAlloc_3587_; 
v_reuseFailAlloc_3587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3587_, 0, v_a_3581_);
v___x_3586_ = v_reuseFailAlloc_3587_;
goto v_reusejp_3585_;
}
v_reusejp_3585_:
{
return v___x_3586_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(lean_object* v_x_3590_, lean_object* v_x_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_){
_start:
{
if (lean_obj_tag(v_x_3590_) == 0)
{
lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; 
v___x_3595_ = l_List_reverse___redArg(v_x_3591_);
v___x_3596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3596_, 0, v___x_3595_);
lean_ctor_set(v___x_3596_, 1, v___y_3593_);
v___x_3597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3597_, 0, v___x_3596_);
return v___x_3597_;
}
else
{
lean_object* v_head_3598_; lean_object* v_tail_3599_; lean_object* v___x_3601_; uint8_t v_isShared_3602_; uint8_t v_isSharedCheck_3663_; 
v_head_3598_ = lean_ctor_get(v_x_3590_, 0);
v_tail_3599_ = lean_ctor_get(v_x_3590_, 1);
v_isSharedCheck_3663_ = !lean_is_exclusive(v_x_3590_);
if (v_isSharedCheck_3663_ == 0)
{
v___x_3601_ = v_x_3590_;
v_isShared_3602_ = v_isSharedCheck_3663_;
goto v_resetjp_3600_;
}
else
{
lean_inc(v_tail_3599_);
lean_inc(v_head_3598_);
lean_dec(v_x_3590_);
v___x_3601_ = lean_box(0);
v_isShared_3602_ = v_isSharedCheck_3663_;
goto v_resetjp_3600_;
}
v_resetjp_3600_:
{
lean_object* v_toConstantVal_3603_; lean_object* v_numParams_3604_; lean_object* v_numIndices_3605_; lean_object* v_all_3606_; lean_object* v_ctors_3607_; lean_object* v_numNested_3608_; uint8_t v_isRec_3609_; uint8_t v_isUnsafe_3610_; uint8_t v_isImpredicative_3611_; uint8_t v_isK_3612_; uint8_t v_hasProjections_3613_; uint8_t v_hasEta_3614_; uint8_t v_hasLargeElim_3615_; lean_object* v___x_3617_; uint8_t v_isShared_3618_; uint8_t v_isSharedCheck_3662_; 
v_toConstantVal_3603_ = lean_ctor_get(v_head_3598_, 0);
v_numParams_3604_ = lean_ctor_get(v_head_3598_, 1);
v_numIndices_3605_ = lean_ctor_get(v_head_3598_, 2);
v_all_3606_ = lean_ctor_get(v_head_3598_, 3);
v_ctors_3607_ = lean_ctor_get(v_head_3598_, 4);
v_numNested_3608_ = lean_ctor_get(v_head_3598_, 5);
v_isRec_3609_ = lean_ctor_get_uint8(v_head_3598_, sizeof(void*)*6);
v_isUnsafe_3610_ = lean_ctor_get_uint8(v_head_3598_, sizeof(void*)*6 + 1);
v_isImpredicative_3611_ = lean_ctor_get_uint8(v_head_3598_, sizeof(void*)*6 + 2);
v_isK_3612_ = lean_ctor_get_uint8(v_head_3598_, sizeof(void*)*6 + 3);
v_hasProjections_3613_ = lean_ctor_get_uint8(v_head_3598_, sizeof(void*)*6 + 4);
v_hasEta_3614_ = lean_ctor_get_uint8(v_head_3598_, sizeof(void*)*6 + 5);
v_hasLargeElim_3615_ = lean_ctor_get_uint8(v_head_3598_, sizeof(void*)*6 + 6);
v_isSharedCheck_3662_ = !lean_is_exclusive(v_head_3598_);
if (v_isSharedCheck_3662_ == 0)
{
v___x_3617_ = v_head_3598_;
v_isShared_3618_ = v_isSharedCheck_3662_;
goto v_resetjp_3616_;
}
else
{
lean_inc(v_numNested_3608_);
lean_inc(v_ctors_3607_);
lean_inc(v_all_3606_);
lean_inc(v_numIndices_3605_);
lean_inc(v_numParams_3604_);
lean_inc(v_toConstantVal_3603_);
lean_dec(v_head_3598_);
v___x_3617_ = lean_box(0);
v_isShared_3618_ = v_isSharedCheck_3662_;
goto v_resetjp_3616_;
}
v_resetjp_3616_:
{
lean_object* v___x_3619_; 
v___x_3619_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3603_, v___y_3592_, v___y_3593_);
if (lean_obj_tag(v___x_3619_) == 0)
{
lean_object* v_a_3620_; lean_object* v_fst_3621_; lean_object* v_snd_3622_; lean_object* v___x_3623_; 
v_a_3620_ = lean_ctor_get(v___x_3619_, 0);
lean_inc(v_a_3620_);
lean_dec_ref_known(v___x_3619_, 1);
v_fst_3621_ = lean_ctor_get(v_a_3620_, 0);
lean_inc(v_fst_3621_);
v_snd_3622_ = lean_ctor_get(v_a_3620_, 1);
lean_inc(v_snd_3622_);
lean_dec(v_a_3620_);
v___x_3623_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3606_, v___y_3592_, v_snd_3622_);
if (lean_obj_tag(v___x_3623_) == 0)
{
lean_object* v_a_3624_; lean_object* v_fst_3625_; lean_object* v_snd_3626_; lean_object* v___x_3627_; 
v_a_3624_ = lean_ctor_get(v___x_3623_, 0);
lean_inc(v_a_3624_);
lean_dec_ref_known(v___x_3623_, 1);
v_fst_3625_ = lean_ctor_get(v_a_3624_, 0);
lean_inc(v_fst_3625_);
v_snd_3626_ = lean_ctor_get(v_a_3624_, 1);
lean_inc(v_snd_3626_);
lean_dec(v_a_3624_);
v___x_3627_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_ctors_3607_, v___y_3592_, v_snd_3626_);
if (lean_obj_tag(v___x_3627_) == 0)
{
lean_object* v_a_3628_; lean_object* v_fst_3629_; lean_object* v_snd_3630_; lean_object* v___x_3632_; 
v_a_3628_ = lean_ctor_get(v___x_3627_, 0);
lean_inc(v_a_3628_);
lean_dec_ref_known(v___x_3627_, 1);
v_fst_3629_ = lean_ctor_get(v_a_3628_, 0);
lean_inc(v_fst_3629_);
v_snd_3630_ = lean_ctor_get(v_a_3628_, 1);
lean_inc(v_snd_3630_);
lean_dec(v_a_3628_);
if (v_isShared_3618_ == 0)
{
lean_ctor_set(v___x_3617_, 5, v_fst_3625_);
lean_ctor_set(v___x_3617_, 4, v_numParams_3604_);
lean_ctor_set(v___x_3617_, 3, v_numNested_3608_);
lean_ctor_set(v___x_3617_, 1, v_fst_3629_);
lean_ctor_set(v___x_3617_, 0, v_fst_3621_);
v___x_3632_ = v___x_3617_;
goto v_reusejp_3631_;
}
else
{
lean_object* v_reuseFailAlloc_3637_; 
v_reuseFailAlloc_3637_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_3637_, 0, v_fst_3621_);
lean_ctor_set(v_reuseFailAlloc_3637_, 1, v_fst_3629_);
lean_ctor_set(v_reuseFailAlloc_3637_, 2, v_numIndices_3605_);
lean_ctor_set(v_reuseFailAlloc_3637_, 3, v_numNested_3608_);
lean_ctor_set(v_reuseFailAlloc_3637_, 4, v_numParams_3604_);
lean_ctor_set(v_reuseFailAlloc_3637_, 5, v_fst_3625_);
lean_ctor_set_uint8(v_reuseFailAlloc_3637_, sizeof(void*)*6, v_isRec_3609_);
lean_ctor_set_uint8(v_reuseFailAlloc_3637_, sizeof(void*)*6 + 1, v_isUnsafe_3610_);
lean_ctor_set_uint8(v_reuseFailAlloc_3637_, sizeof(void*)*6 + 2, v_isImpredicative_3611_);
lean_ctor_set_uint8(v_reuseFailAlloc_3637_, sizeof(void*)*6 + 3, v_isK_3612_);
lean_ctor_set_uint8(v_reuseFailAlloc_3637_, sizeof(void*)*6 + 4, v_hasProjections_3613_);
lean_ctor_set_uint8(v_reuseFailAlloc_3637_, sizeof(void*)*6 + 5, v_hasEta_3614_);
lean_ctor_set_uint8(v_reuseFailAlloc_3637_, sizeof(void*)*6 + 6, v_hasLargeElim_3615_);
v___x_3632_ = v_reuseFailAlloc_3637_;
goto v_reusejp_3631_;
}
v_reusejp_3631_:
{
lean_object* v___x_3634_; 
if (v_isShared_3602_ == 0)
{
lean_ctor_set(v___x_3601_, 1, v_x_3591_);
lean_ctor_set(v___x_3601_, 0, v___x_3632_);
v___x_3634_ = v___x_3601_;
goto v_reusejp_3633_;
}
else
{
lean_object* v_reuseFailAlloc_3636_; 
v_reuseFailAlloc_3636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3636_, 0, v___x_3632_);
lean_ctor_set(v_reuseFailAlloc_3636_, 1, v_x_3591_);
v___x_3634_ = v_reuseFailAlloc_3636_;
goto v_reusejp_3633_;
}
v_reusejp_3633_:
{
v_x_3590_ = v_tail_3599_;
v_x_3591_ = v___x_3634_;
v___y_3593_ = v_snd_3630_;
goto _start;
}
}
}
else
{
lean_object* v_a_3638_; lean_object* v___x_3640_; uint8_t v_isShared_3641_; uint8_t v_isSharedCheck_3645_; 
lean_dec(v_fst_3625_);
lean_dec(v_fst_3621_);
lean_del_object(v___x_3617_);
lean_dec(v_numNested_3608_);
lean_dec(v_numIndices_3605_);
lean_dec(v_numParams_3604_);
lean_del_object(v___x_3601_);
lean_dec(v_tail_3599_);
lean_dec(v_x_3591_);
v_a_3638_ = lean_ctor_get(v___x_3627_, 0);
v_isSharedCheck_3645_ = !lean_is_exclusive(v___x_3627_);
if (v_isSharedCheck_3645_ == 0)
{
v___x_3640_ = v___x_3627_;
v_isShared_3641_ = v_isSharedCheck_3645_;
goto v_resetjp_3639_;
}
else
{
lean_inc(v_a_3638_);
lean_dec(v___x_3627_);
v___x_3640_ = lean_box(0);
v_isShared_3641_ = v_isSharedCheck_3645_;
goto v_resetjp_3639_;
}
v_resetjp_3639_:
{
lean_object* v___x_3643_; 
if (v_isShared_3641_ == 0)
{
v___x_3643_ = v___x_3640_;
goto v_reusejp_3642_;
}
else
{
lean_object* v_reuseFailAlloc_3644_; 
v_reuseFailAlloc_3644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3644_, 0, v_a_3638_);
v___x_3643_ = v_reuseFailAlloc_3644_;
goto v_reusejp_3642_;
}
v_reusejp_3642_:
{
return v___x_3643_;
}
}
}
}
else
{
lean_object* v_a_3646_; lean_object* v___x_3648_; uint8_t v_isShared_3649_; uint8_t v_isSharedCheck_3653_; 
lean_dec(v_fst_3621_);
lean_del_object(v___x_3617_);
lean_dec(v_numNested_3608_);
lean_dec(v_ctors_3607_);
lean_dec(v_numIndices_3605_);
lean_dec(v_numParams_3604_);
lean_del_object(v___x_3601_);
lean_dec(v_tail_3599_);
lean_dec(v_x_3591_);
v_a_3646_ = lean_ctor_get(v___x_3623_, 0);
v_isSharedCheck_3653_ = !lean_is_exclusive(v___x_3623_);
if (v_isSharedCheck_3653_ == 0)
{
v___x_3648_ = v___x_3623_;
v_isShared_3649_ = v_isSharedCheck_3653_;
goto v_resetjp_3647_;
}
else
{
lean_inc(v_a_3646_);
lean_dec(v___x_3623_);
v___x_3648_ = lean_box(0);
v_isShared_3649_ = v_isSharedCheck_3653_;
goto v_resetjp_3647_;
}
v_resetjp_3647_:
{
lean_object* v___x_3651_; 
if (v_isShared_3649_ == 0)
{
v___x_3651_ = v___x_3648_;
goto v_reusejp_3650_;
}
else
{
lean_object* v_reuseFailAlloc_3652_; 
v_reuseFailAlloc_3652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3652_, 0, v_a_3646_);
v___x_3651_ = v_reuseFailAlloc_3652_;
goto v_reusejp_3650_;
}
v_reusejp_3650_:
{
return v___x_3651_;
}
}
}
}
else
{
lean_object* v_a_3654_; lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3661_; 
lean_del_object(v___x_3617_);
lean_dec(v_numNested_3608_);
lean_dec(v_ctors_3607_);
lean_dec(v_all_3606_);
lean_dec(v_numIndices_3605_);
lean_dec(v_numParams_3604_);
lean_del_object(v___x_3601_);
lean_dec(v_tail_3599_);
lean_dec(v_x_3591_);
v_a_3654_ = lean_ctor_get(v___x_3619_, 0);
v_isSharedCheck_3661_ = !lean_is_exclusive(v___x_3619_);
if (v_isSharedCheck_3661_ == 0)
{
v___x_3656_ = v___x_3619_;
v_isShared_3657_ = v_isSharedCheck_3661_;
goto v_resetjp_3655_;
}
else
{
lean_inc(v_a_3654_);
lean_dec(v___x_3619_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3661_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
lean_object* v___x_3659_; 
if (v_isShared_3657_ == 0)
{
v___x_3659_ = v___x_3656_;
goto v_reusejp_3658_;
}
else
{
lean_object* v_reuseFailAlloc_3660_; 
v_reuseFailAlloc_3660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3660_, 0, v_a_3654_);
v___x_3659_ = v_reuseFailAlloc_3660_;
goto v_reusejp_3658_;
}
v_reusejp_3658_:
{
return v___x_3659_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(lean_object* v_x_3664_, lean_object* v_x_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_){
_start:
{
if (lean_obj_tag(v_x_3664_) == 0)
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3669_ = l_List_reverse___redArg(v_x_3665_);
v___x_3670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3670_, 0, v___x_3669_);
lean_ctor_set(v___x_3670_, 1, v___y_3667_);
v___x_3671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3671_, 0, v___x_3670_);
return v___x_3671_;
}
else
{
lean_object* v_head_3672_; lean_object* v_tail_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3718_; 
v_head_3672_ = lean_ctor_get(v_x_3664_, 0);
v_tail_3673_ = lean_ctor_get(v_x_3664_, 1);
v_isSharedCheck_3718_ = !lean_is_exclusive(v_x_3664_);
if (v_isSharedCheck_3718_ == 0)
{
v___x_3675_ = v_x_3664_;
v_isShared_3676_ = v_isSharedCheck_3718_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_tail_3673_);
lean_inc(v_head_3672_);
lean_dec(v_x_3664_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3718_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v_toConstantVal_3677_; lean_object* v_induct_3678_; lean_object* v_cidx_3679_; lean_object* v_numParams_3680_; lean_object* v_numFields_3681_; uint8_t v_isUnsafe_3682_; lean_object* v___x_3684_; uint8_t v_isShared_3685_; uint8_t v_isSharedCheck_3717_; 
v_toConstantVal_3677_ = lean_ctor_get(v_head_3672_, 0);
v_induct_3678_ = lean_ctor_get(v_head_3672_, 1);
v_cidx_3679_ = lean_ctor_get(v_head_3672_, 2);
v_numParams_3680_ = lean_ctor_get(v_head_3672_, 3);
v_numFields_3681_ = lean_ctor_get(v_head_3672_, 4);
v_isUnsafe_3682_ = lean_ctor_get_uint8(v_head_3672_, sizeof(void*)*5);
v_isSharedCheck_3717_ = !lean_is_exclusive(v_head_3672_);
if (v_isSharedCheck_3717_ == 0)
{
v___x_3684_ = v_head_3672_;
v_isShared_3685_ = v_isSharedCheck_3717_;
goto v_resetjp_3683_;
}
else
{
lean_inc(v_numFields_3681_);
lean_inc(v_numParams_3680_);
lean_inc(v_cidx_3679_);
lean_inc(v_induct_3678_);
lean_inc(v_toConstantVal_3677_);
lean_dec(v_head_3672_);
v___x_3684_ = lean_box(0);
v_isShared_3685_ = v_isSharedCheck_3717_;
goto v_resetjp_3683_;
}
v_resetjp_3683_:
{
lean_object* v___x_3686_; 
v___x_3686_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3677_, v___y_3666_, v___y_3667_);
if (lean_obj_tag(v___x_3686_) == 0)
{
lean_object* v_a_3687_; lean_object* v_fst_3688_; lean_object* v_snd_3689_; lean_object* v___x_3690_; 
v_a_3687_ = lean_ctor_get(v___x_3686_, 0);
lean_inc(v_a_3687_);
lean_dec_ref_known(v___x_3686_, 1);
v_fst_3688_ = lean_ctor_get(v_a_3687_, 0);
lean_inc(v_fst_3688_);
v_snd_3689_ = lean_ctor_get(v_a_3687_, 1);
lean_inc(v_snd_3689_);
lean_dec(v_a_3687_);
v___x_3690_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_induct_3678_, v___y_3666_, v_snd_3689_);
if (lean_obj_tag(v___x_3690_) == 0)
{
lean_object* v_a_3691_; lean_object* v_fst_3692_; lean_object* v_snd_3693_; lean_object* v___x_3695_; 
v_a_3691_ = lean_ctor_get(v___x_3690_, 0);
lean_inc(v_a_3691_);
lean_dec_ref_known(v___x_3690_, 1);
v_fst_3692_ = lean_ctor_get(v_a_3691_, 0);
lean_inc(v_fst_3692_);
v_snd_3693_ = lean_ctor_get(v_a_3691_, 1);
lean_inc(v_snd_3693_);
lean_dec(v_a_3691_);
if (v_isShared_3685_ == 0)
{
lean_ctor_set(v___x_3684_, 4, v_fst_3692_);
lean_ctor_set(v___x_3684_, 3, v_cidx_3679_);
lean_ctor_set(v___x_3684_, 2, v_numParams_3680_);
lean_ctor_set(v___x_3684_, 1, v_numFields_3681_);
lean_ctor_set(v___x_3684_, 0, v_fst_3688_);
v___x_3695_ = v___x_3684_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v_fst_3688_);
lean_ctor_set(v_reuseFailAlloc_3700_, 1, v_numFields_3681_);
lean_ctor_set(v_reuseFailAlloc_3700_, 2, v_numParams_3680_);
lean_ctor_set(v_reuseFailAlloc_3700_, 3, v_cidx_3679_);
lean_ctor_set(v_reuseFailAlloc_3700_, 4, v_fst_3692_);
lean_ctor_set_uint8(v_reuseFailAlloc_3700_, sizeof(void*)*5, v_isUnsafe_3682_);
v___x_3695_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
lean_object* v___x_3697_; 
if (v_isShared_3676_ == 0)
{
lean_ctor_set(v___x_3675_, 1, v_x_3665_);
lean_ctor_set(v___x_3675_, 0, v___x_3695_);
v___x_3697_ = v___x_3675_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v___x_3695_);
lean_ctor_set(v_reuseFailAlloc_3699_, 1, v_x_3665_);
v___x_3697_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
v_x_3664_ = v_tail_3673_;
v_x_3665_ = v___x_3697_;
v___y_3667_ = v_snd_3693_;
goto _start;
}
}
}
else
{
lean_object* v_a_3701_; lean_object* v___x_3703_; uint8_t v_isShared_3704_; uint8_t v_isSharedCheck_3708_; 
lean_dec(v_fst_3688_);
lean_del_object(v___x_3684_);
lean_dec(v_numFields_3681_);
lean_dec(v_numParams_3680_);
lean_dec(v_cidx_3679_);
lean_del_object(v___x_3675_);
lean_dec(v_tail_3673_);
lean_dec(v_x_3665_);
v_a_3701_ = lean_ctor_get(v___x_3690_, 0);
v_isSharedCheck_3708_ = !lean_is_exclusive(v___x_3690_);
if (v_isSharedCheck_3708_ == 0)
{
v___x_3703_ = v___x_3690_;
v_isShared_3704_ = v_isSharedCheck_3708_;
goto v_resetjp_3702_;
}
else
{
lean_inc(v_a_3701_);
lean_dec(v___x_3690_);
v___x_3703_ = lean_box(0);
v_isShared_3704_ = v_isSharedCheck_3708_;
goto v_resetjp_3702_;
}
v_resetjp_3702_:
{
lean_object* v___x_3706_; 
if (v_isShared_3704_ == 0)
{
v___x_3706_ = v___x_3703_;
goto v_reusejp_3705_;
}
else
{
lean_object* v_reuseFailAlloc_3707_; 
v_reuseFailAlloc_3707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3707_, 0, v_a_3701_);
v___x_3706_ = v_reuseFailAlloc_3707_;
goto v_reusejp_3705_;
}
v_reusejp_3705_:
{
return v___x_3706_;
}
}
}
}
else
{
lean_object* v_a_3709_; lean_object* v___x_3711_; uint8_t v_isShared_3712_; uint8_t v_isSharedCheck_3716_; 
lean_del_object(v___x_3684_);
lean_dec(v_numFields_3681_);
lean_dec(v_numParams_3680_);
lean_dec(v_cidx_3679_);
lean_dec(v_induct_3678_);
lean_del_object(v___x_3675_);
lean_dec(v_tail_3673_);
lean_dec(v_x_3665_);
v_a_3709_ = lean_ctor_get(v___x_3686_, 0);
v_isSharedCheck_3716_ = !lean_is_exclusive(v___x_3686_);
if (v_isSharedCheck_3716_ == 0)
{
v___x_3711_ = v___x_3686_;
v_isShared_3712_ = v_isSharedCheck_3716_;
goto v_resetjp_3710_;
}
else
{
lean_inc(v_a_3709_);
lean_dec(v___x_3686_);
v___x_3711_ = lean_box(0);
v_isShared_3712_ = v_isSharedCheck_3716_;
goto v_resetjp_3710_;
}
v_resetjp_3710_:
{
lean_object* v___x_3714_; 
if (v_isShared_3712_ == 0)
{
v___x_3714_ = v___x_3711_;
goto v_reusejp_3713_;
}
else
{
lean_object* v_reuseFailAlloc_3715_; 
v_reuseFailAlloc_3715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3715_, 0, v_a_3709_);
v___x_3714_ = v_reuseFailAlloc_3715_;
goto v_reusejp_3713_;
}
v_reusejp_3713_:
{
return v___x_3714_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(lean_object* v_rule_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_){
_start:
{
lean_object* v_ctor_3723_; lean_object* v_nfields_3724_; lean_object* v_rhs_3725_; lean_object* v___x_3727_; uint8_t v_isShared_3728_; uint8_t v_isSharedCheck_3770_; 
v_ctor_3723_ = lean_ctor_get(v_rule_3719_, 0);
v_nfields_3724_ = lean_ctor_get(v_rule_3719_, 1);
v_rhs_3725_ = lean_ctor_get(v_rule_3719_, 2);
v_isSharedCheck_3770_ = !lean_is_exclusive(v_rule_3719_);
if (v_isSharedCheck_3770_ == 0)
{
v___x_3727_ = v_rule_3719_;
v_isShared_3728_ = v_isSharedCheck_3770_;
goto v_resetjp_3726_;
}
else
{
lean_inc(v_rhs_3725_);
lean_inc(v_nfields_3724_);
lean_inc(v_ctor_3723_);
lean_dec(v_rule_3719_);
v___x_3727_ = lean_box(0);
v_isShared_3728_ = v_isSharedCheck_3770_;
goto v_resetjp_3726_;
}
v_resetjp_3726_:
{
lean_object* v___x_3729_; 
v___x_3729_ = l___private_LeanExport_Basic_0__LeanExport_dumpName(v_ctor_3723_, v_a_3720_, v_a_3721_);
if (lean_obj_tag(v___x_3729_) == 0)
{
lean_object* v_a_3730_; lean_object* v_fst_3731_; lean_object* v_snd_3732_; lean_object* v___x_3733_; 
v_a_3730_ = lean_ctor_get(v___x_3729_, 0);
lean_inc(v_a_3730_);
lean_dec_ref_known(v___x_3729_, 1);
v_fst_3731_ = lean_ctor_get(v_a_3730_, 0);
lean_inc(v_fst_3731_);
v_snd_3732_ = lean_ctor_get(v_a_3730_, 1);
lean_inc(v_snd_3732_);
lean_dec(v_a_3730_);
v___x_3733_ = l_LeanExport_dumpExpr(v_rhs_3725_, v_a_3720_, v_snd_3732_);
if (lean_obj_tag(v___x_3733_) == 0)
{
lean_object* v_a_3734_; lean_object* v___x_3736_; uint8_t v_isShared_3737_; uint8_t v_isSharedCheck_3753_; 
v_a_3734_ = lean_ctor_get(v___x_3733_, 0);
v_isSharedCheck_3753_ = !lean_is_exclusive(v___x_3733_);
if (v_isSharedCheck_3753_ == 0)
{
v___x_3736_ = v___x_3733_;
v_isShared_3737_ = v_isSharedCheck_3753_;
goto v_resetjp_3735_;
}
else
{
lean_inc(v_a_3734_);
lean_dec(v___x_3733_);
v___x_3736_ = lean_box(0);
v_isShared_3737_ = v_isSharedCheck_3753_;
goto v_resetjp_3735_;
}
v_resetjp_3735_:
{
lean_object* v_fst_3738_; lean_object* v_snd_3739_; lean_object* v___x_3741_; uint8_t v_isShared_3742_; uint8_t v_isSharedCheck_3752_; 
v_fst_3738_ = lean_ctor_get(v_a_3734_, 0);
v_snd_3739_ = lean_ctor_get(v_a_3734_, 1);
v_isSharedCheck_3752_ = !lean_is_exclusive(v_a_3734_);
if (v_isSharedCheck_3752_ == 0)
{
v___x_3741_ = v_a_3734_;
v_isShared_3742_ = v_isSharedCheck_3752_;
goto v_resetjp_3740_;
}
else
{
lean_inc(v_snd_3739_);
lean_inc(v_fst_3738_);
lean_dec(v_a_3734_);
v___x_3741_ = lean_box(0);
v_isShared_3742_ = v_isSharedCheck_3752_;
goto v_resetjp_3740_;
}
v_resetjp_3740_:
{
lean_object* v___x_3744_; 
if (v_isShared_3728_ == 0)
{
lean_ctor_set(v___x_3727_, 2, v_fst_3738_);
lean_ctor_set(v___x_3727_, 0, v_fst_3731_);
v___x_3744_ = v___x_3727_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v_fst_3731_);
lean_ctor_set(v_reuseFailAlloc_3751_, 1, v_nfields_3724_);
lean_ctor_set(v_reuseFailAlloc_3751_, 2, v_fst_3738_);
v___x_3744_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3743_;
}
v_reusejp_3743_:
{
lean_object* v___x_3746_; 
if (v_isShared_3742_ == 0)
{
lean_ctor_set(v___x_3741_, 0, v___x_3744_);
v___x_3746_ = v___x_3741_;
goto v_reusejp_3745_;
}
else
{
lean_object* v_reuseFailAlloc_3750_; 
v_reuseFailAlloc_3750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3750_, 0, v___x_3744_);
lean_ctor_set(v_reuseFailAlloc_3750_, 1, v_snd_3739_);
v___x_3746_ = v_reuseFailAlloc_3750_;
goto v_reusejp_3745_;
}
v_reusejp_3745_:
{
lean_object* v___x_3748_; 
if (v_isShared_3737_ == 0)
{
lean_ctor_set(v___x_3736_, 0, v___x_3746_);
v___x_3748_ = v___x_3736_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3749_; 
v_reuseFailAlloc_3749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3749_, 0, v___x_3746_);
v___x_3748_ = v_reuseFailAlloc_3749_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
return v___x_3748_;
}
}
}
}
}
}
else
{
lean_object* v_a_3754_; lean_object* v___x_3756_; uint8_t v_isShared_3757_; uint8_t v_isSharedCheck_3761_; 
lean_dec(v_fst_3731_);
lean_del_object(v___x_3727_);
lean_dec(v_nfields_3724_);
v_a_3754_ = lean_ctor_get(v___x_3733_, 0);
v_isSharedCheck_3761_ = !lean_is_exclusive(v___x_3733_);
if (v_isSharedCheck_3761_ == 0)
{
v___x_3756_ = v___x_3733_;
v_isShared_3757_ = v_isSharedCheck_3761_;
goto v_resetjp_3755_;
}
else
{
lean_inc(v_a_3754_);
lean_dec(v___x_3733_);
v___x_3756_ = lean_box(0);
v_isShared_3757_ = v_isSharedCheck_3761_;
goto v_resetjp_3755_;
}
v_resetjp_3755_:
{
lean_object* v___x_3759_; 
if (v_isShared_3757_ == 0)
{
v___x_3759_ = v___x_3756_;
goto v_reusejp_3758_;
}
else
{
lean_object* v_reuseFailAlloc_3760_; 
v_reuseFailAlloc_3760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3760_, 0, v_a_3754_);
v___x_3759_ = v_reuseFailAlloc_3760_;
goto v_reusejp_3758_;
}
v_reusejp_3758_:
{
return v___x_3759_;
}
}
}
}
else
{
lean_object* v_a_3762_; lean_object* v___x_3764_; uint8_t v_isShared_3765_; uint8_t v_isSharedCheck_3769_; 
lean_del_object(v___x_3727_);
lean_dec_ref(v_rhs_3725_);
lean_dec(v_nfields_3724_);
v_a_3762_ = lean_ctor_get(v___x_3729_, 0);
v_isSharedCheck_3769_ = !lean_is_exclusive(v___x_3729_);
if (v_isSharedCheck_3769_ == 0)
{
v___x_3764_ = v___x_3729_;
v_isShared_3765_ = v_isSharedCheck_3769_;
goto v_resetjp_3763_;
}
else
{
lean_inc(v_a_3762_);
lean_dec(v___x_3729_);
v___x_3764_ = lean_box(0);
v_isShared_3765_ = v_isSharedCheck_3769_;
goto v_resetjp_3763_;
}
v_resetjp_3763_:
{
lean_object* v___x_3767_; 
if (v_isShared_3765_ == 0)
{
v___x_3767_ = v___x_3764_;
goto v_reusejp_3766_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v_a_3762_);
v___x_3767_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3766_;
}
v_reusejp_3766_:
{
return v___x_3767_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(lean_object* v_x_3771_, lean_object* v_x_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_){
_start:
{
if (lean_obj_tag(v_x_3771_) == 0)
{
lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; 
v___x_3776_ = l_List_reverse___redArg(v_x_3772_);
v___x_3777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3777_, 0, v___x_3776_);
lean_ctor_set(v___x_3777_, 1, v___y_3774_);
v___x_3778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3778_, 0, v___x_3777_);
return v___x_3778_;
}
else
{
lean_object* v_head_3779_; lean_object* v_tail_3780_; lean_object* v___x_3782_; uint8_t v_isShared_3783_; uint8_t v_isSharedCheck_3800_; 
v_head_3779_ = lean_ctor_get(v_x_3771_, 0);
v_tail_3780_ = lean_ctor_get(v_x_3771_, 1);
v_isSharedCheck_3800_ = !lean_is_exclusive(v_x_3771_);
if (v_isSharedCheck_3800_ == 0)
{
v___x_3782_ = v_x_3771_;
v_isShared_3783_ = v_isSharedCheck_3800_;
goto v_resetjp_3781_;
}
else
{
lean_inc(v_tail_3780_);
lean_inc(v_head_3779_);
lean_dec(v_x_3771_);
v___x_3782_ = lean_box(0);
v_isShared_3783_ = v_isSharedCheck_3800_;
goto v_resetjp_3781_;
}
v_resetjp_3781_:
{
lean_object* v___x_3784_; 
v___x_3784_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_head_3779_, v___y_3773_, v___y_3774_);
if (lean_obj_tag(v___x_3784_) == 0)
{
lean_object* v_a_3785_; lean_object* v_fst_3786_; lean_object* v_snd_3787_; lean_object* v___x_3789_; 
v_a_3785_ = lean_ctor_get(v___x_3784_, 0);
lean_inc(v_a_3785_);
lean_dec_ref_known(v___x_3784_, 1);
v_fst_3786_ = lean_ctor_get(v_a_3785_, 0);
lean_inc(v_fst_3786_);
v_snd_3787_ = lean_ctor_get(v_a_3785_, 1);
lean_inc(v_snd_3787_);
lean_dec(v_a_3785_);
if (v_isShared_3783_ == 0)
{
lean_ctor_set(v___x_3782_, 1, v_x_3772_);
lean_ctor_set(v___x_3782_, 0, v_fst_3786_);
v___x_3789_ = v___x_3782_;
goto v_reusejp_3788_;
}
else
{
lean_object* v_reuseFailAlloc_3791_; 
v_reuseFailAlloc_3791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3791_, 0, v_fst_3786_);
lean_ctor_set(v_reuseFailAlloc_3791_, 1, v_x_3772_);
v___x_3789_ = v_reuseFailAlloc_3791_;
goto v_reusejp_3788_;
}
v_reusejp_3788_:
{
v_x_3771_ = v_tail_3780_;
v_x_3772_ = v___x_3789_;
v___y_3774_ = v_snd_3787_;
goto _start;
}
}
else
{
lean_object* v_a_3792_; lean_object* v___x_3794_; uint8_t v_isShared_3795_; uint8_t v_isSharedCheck_3799_; 
lean_del_object(v___x_3782_);
lean_dec(v_tail_3780_);
lean_dec(v_x_3772_);
v_a_3792_ = lean_ctor_get(v___x_3784_, 0);
v_isSharedCheck_3799_ = !lean_is_exclusive(v___x_3784_);
if (v_isSharedCheck_3799_ == 0)
{
v___x_3794_ = v___x_3784_;
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
else
{
lean_inc(v_a_3792_);
lean_dec(v___x_3784_);
v___x_3794_ = lean_box(0);
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
v_resetjp_3793_:
{
lean_object* v___x_3797_; 
if (v_isShared_3795_ == 0)
{
v___x_3797_ = v___x_3794_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v_a_3792_);
v___x_3797_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
return v___x_3797_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(lean_object* v_x_3801_, lean_object* v_x_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_){
_start:
{
if (lean_obj_tag(v_x_3801_) == 0)
{
lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3806_ = l_List_reverse___redArg(v_x_3802_);
v___x_3807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3807_, 0, v___x_3806_);
lean_ctor_set(v___x_3807_, 1, v___y_3804_);
v___x_3808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3808_, 0, v___x_3807_);
return v___x_3808_;
}
else
{
lean_object* v_head_3809_; lean_object* v_tail_3810_; lean_object* v___x_3812_; uint8_t v_isShared_3813_; uint8_t v_isSharedCheck_3871_; 
v_head_3809_ = lean_ctor_get(v_x_3801_, 0);
v_tail_3810_ = lean_ctor_get(v_x_3801_, 1);
v_isSharedCheck_3871_ = !lean_is_exclusive(v_x_3801_);
if (v_isSharedCheck_3871_ == 0)
{
v___x_3812_ = v_x_3801_;
v_isShared_3813_ = v_isSharedCheck_3871_;
goto v_resetjp_3811_;
}
else
{
lean_inc(v_tail_3810_);
lean_inc(v_head_3809_);
lean_dec(v_x_3801_);
v___x_3812_ = lean_box(0);
v_isShared_3813_ = v_isSharedCheck_3871_;
goto v_resetjp_3811_;
}
v_resetjp_3811_:
{
lean_object* v_toConstantVal_3814_; lean_object* v_all_3815_; lean_object* v_numParams_3816_; lean_object* v_numIndices_3817_; lean_object* v_numMotives_3818_; lean_object* v_numMinors_3819_; lean_object* v_rules_3820_; uint8_t v_k_3821_; uint8_t v_isUnsafe_3822_; lean_object* v___x_3824_; uint8_t v_isShared_3825_; uint8_t v_isSharedCheck_3870_; 
v_toConstantVal_3814_ = lean_ctor_get(v_head_3809_, 0);
v_all_3815_ = lean_ctor_get(v_head_3809_, 1);
v_numParams_3816_ = lean_ctor_get(v_head_3809_, 2);
v_numIndices_3817_ = lean_ctor_get(v_head_3809_, 3);
v_numMotives_3818_ = lean_ctor_get(v_head_3809_, 4);
v_numMinors_3819_ = lean_ctor_get(v_head_3809_, 5);
v_rules_3820_ = lean_ctor_get(v_head_3809_, 6);
v_k_3821_ = lean_ctor_get_uint8(v_head_3809_, sizeof(void*)*7);
v_isUnsafe_3822_ = lean_ctor_get_uint8(v_head_3809_, sizeof(void*)*7 + 1);
v_isSharedCheck_3870_ = !lean_is_exclusive(v_head_3809_);
if (v_isSharedCheck_3870_ == 0)
{
v___x_3824_ = v_head_3809_;
v_isShared_3825_ = v_isSharedCheck_3870_;
goto v_resetjp_3823_;
}
else
{
lean_inc(v_rules_3820_);
lean_inc(v_numMinors_3819_);
lean_inc(v_numMotives_3818_);
lean_inc(v_numIndices_3817_);
lean_inc(v_numParams_3816_);
lean_inc(v_all_3815_);
lean_inc(v_toConstantVal_3814_);
lean_dec(v_head_3809_);
v___x_3824_ = lean_box(0);
v_isShared_3825_ = v_isSharedCheck_3870_;
goto v_resetjp_3823_;
}
v_resetjp_3823_:
{
lean_object* v___x_3826_; 
v___x_3826_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3814_, v___y_3803_, v___y_3804_);
if (lean_obj_tag(v___x_3826_) == 0)
{
lean_object* v_a_3827_; lean_object* v_fst_3828_; lean_object* v_snd_3829_; lean_object* v___x_3830_; 
v_a_3827_ = lean_ctor_get(v___x_3826_, 0);
lean_inc(v_a_3827_);
lean_dec_ref_known(v___x_3826_, 1);
v_fst_3828_ = lean_ctor_get(v_a_3827_, 0);
lean_inc(v_fst_3828_);
v_snd_3829_ = lean_ctor_get(v_a_3827_, 1);
lean_inc(v_snd_3829_);
lean_dec(v_a_3827_);
v___x_3830_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_3815_, v___y_3803_, v_snd_3829_);
if (lean_obj_tag(v___x_3830_) == 0)
{
lean_object* v_a_3831_; lean_object* v_fst_3832_; lean_object* v_snd_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; 
v_a_3831_ = lean_ctor_get(v___x_3830_, 0);
lean_inc(v_a_3831_);
lean_dec_ref_known(v___x_3830_, 1);
v_fst_3832_ = lean_ctor_get(v_a_3831_, 0);
lean_inc(v_fst_3832_);
v_snd_3833_ = lean_ctor_get(v_a_3831_, 1);
lean_inc(v_snd_3833_);
lean_dec(v_a_3831_);
v___x_3834_ = lean_box(0);
v___x_3835_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_rules_3820_, v___x_3834_, v___y_3803_, v_snd_3833_);
if (lean_obj_tag(v___x_3835_) == 0)
{
lean_object* v_a_3836_; lean_object* v_fst_3837_; lean_object* v_snd_3838_; lean_object* v___x_3840_; 
v_a_3836_ = lean_ctor_get(v___x_3835_, 0);
lean_inc(v_a_3836_);
lean_dec_ref_known(v___x_3835_, 1);
v_fst_3837_ = lean_ctor_get(v_a_3836_, 0);
lean_inc(v_fst_3837_);
v_snd_3838_ = lean_ctor_get(v_a_3836_, 1);
lean_inc(v_snd_3838_);
lean_dec(v_a_3836_);
if (v_isShared_3825_ == 0)
{
lean_ctor_set(v___x_3824_, 6, v_fst_3832_);
lean_ctor_set(v___x_3824_, 5, v_fst_3837_);
lean_ctor_set(v___x_3824_, 4, v_numParams_3816_);
lean_ctor_set(v___x_3824_, 3, v_numMotives_3818_);
lean_ctor_set(v___x_3824_, 2, v_numMinors_3819_);
lean_ctor_set(v___x_3824_, 1, v_numIndices_3817_);
lean_ctor_set(v___x_3824_, 0, v_fst_3828_);
v___x_3840_ = v___x_3824_;
goto v_reusejp_3839_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v_fst_3828_);
lean_ctor_set(v_reuseFailAlloc_3845_, 1, v_numIndices_3817_);
lean_ctor_set(v_reuseFailAlloc_3845_, 2, v_numMinors_3819_);
lean_ctor_set(v_reuseFailAlloc_3845_, 3, v_numMotives_3818_);
lean_ctor_set(v_reuseFailAlloc_3845_, 4, v_numParams_3816_);
lean_ctor_set(v_reuseFailAlloc_3845_, 5, v_fst_3837_);
lean_ctor_set(v_reuseFailAlloc_3845_, 6, v_fst_3832_);
v___x_3840_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3839_;
}
v_reusejp_3839_:
{
lean_object* v___x_3842_; 
lean_ctor_set_uint8(v___x_3840_, sizeof(void*)*7, v_isUnsafe_3822_);
lean_ctor_set_uint8(v___x_3840_, sizeof(void*)*7 + 1, v_k_3821_);
if (v_isShared_3813_ == 0)
{
lean_ctor_set(v___x_3812_, 1, v_x_3802_);
lean_ctor_set(v___x_3812_, 0, v___x_3840_);
v___x_3842_ = v___x_3812_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3844_; 
v_reuseFailAlloc_3844_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3844_, 0, v___x_3840_);
lean_ctor_set(v_reuseFailAlloc_3844_, 1, v_x_3802_);
v___x_3842_ = v_reuseFailAlloc_3844_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
v_x_3801_ = v_tail_3810_;
v_x_3802_ = v___x_3842_;
v___y_3804_ = v_snd_3838_;
goto _start;
}
}
}
else
{
lean_object* v_a_3846_; lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3853_; 
lean_dec(v_fst_3832_);
lean_dec(v_fst_3828_);
lean_del_object(v___x_3824_);
lean_dec(v_numMinors_3819_);
lean_dec(v_numMotives_3818_);
lean_dec(v_numIndices_3817_);
lean_dec(v_numParams_3816_);
lean_del_object(v___x_3812_);
lean_dec(v_tail_3810_);
lean_dec(v_x_3802_);
v_a_3846_ = lean_ctor_get(v___x_3835_, 0);
v_isSharedCheck_3853_ = !lean_is_exclusive(v___x_3835_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3848_ = v___x_3835_;
v_isShared_3849_ = v_isSharedCheck_3853_;
goto v_resetjp_3847_;
}
else
{
lean_inc(v_a_3846_);
lean_dec(v___x_3835_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3853_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
lean_object* v___x_3851_; 
if (v_isShared_3849_ == 0)
{
v___x_3851_ = v___x_3848_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3852_; 
v_reuseFailAlloc_3852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3852_, 0, v_a_3846_);
v___x_3851_ = v_reuseFailAlloc_3852_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
return v___x_3851_;
}
}
}
}
else
{
lean_object* v_a_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3861_; 
lean_dec(v_fst_3828_);
lean_del_object(v___x_3824_);
lean_dec(v_rules_3820_);
lean_dec(v_numMinors_3819_);
lean_dec(v_numMotives_3818_);
lean_dec(v_numIndices_3817_);
lean_dec(v_numParams_3816_);
lean_del_object(v___x_3812_);
lean_dec(v_tail_3810_);
lean_dec(v_x_3802_);
v_a_3854_ = lean_ctor_get(v___x_3830_, 0);
v_isSharedCheck_3861_ = !lean_is_exclusive(v___x_3830_);
if (v_isSharedCheck_3861_ == 0)
{
v___x_3856_ = v___x_3830_;
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_a_3854_);
lean_dec(v___x_3830_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3859_; 
if (v_isShared_3857_ == 0)
{
v___x_3859_ = v___x_3856_;
goto v_reusejp_3858_;
}
else
{
lean_object* v_reuseFailAlloc_3860_; 
v_reuseFailAlloc_3860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3860_, 0, v_a_3854_);
v___x_3859_ = v_reuseFailAlloc_3860_;
goto v_reusejp_3858_;
}
v_reusejp_3858_:
{
return v___x_3859_;
}
}
}
}
else
{
lean_object* v_a_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3869_; 
lean_del_object(v___x_3824_);
lean_dec(v_rules_3820_);
lean_dec(v_numMinors_3819_);
lean_dec(v_numMotives_3818_);
lean_dec(v_numIndices_3817_);
lean_dec(v_numParams_3816_);
lean_dec(v_all_3815_);
lean_del_object(v___x_3812_);
lean_dec(v_tail_3810_);
lean_dec(v_x_3802_);
v_a_3862_ = lean_ctor_get(v___x_3826_, 0);
v_isSharedCheck_3869_ = !lean_is_exclusive(v___x_3826_);
if (v_isSharedCheck_3869_ == 0)
{
v___x_3864_ = v___x_3826_;
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_a_3862_);
lean_dec(v___x_3826_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3867_; 
if (v_isShared_3865_ == 0)
{
v___x_3867_ = v___x_3864_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3868_; 
v_reuseFailAlloc_3868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3868_, 0, v_a_3862_);
v___x_3867_ = v_reuseFailAlloc_3868_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
return v___x_3867_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(uint8_t v___x_3910_, lean_object* v_as_x27_3911_, lean_object* v_b_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_){
_start:
{
if (lean_obj_tag(v_as_x27_3911_) == 0)
{
lean_object* v___x_3916_; lean_object* v___x_3917_; 
v___x_3916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3916_, 0, v_b_3912_);
lean_ctor_set(v___x_3916_, 1, v___y_3914_);
v___x_3917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3916_);
return v___x_3917_;
}
else
{
lean_object* v_head_3918_; lean_object* v_tail_3919_; lean_object* v_env_3920_; lean_object* v___x_3921_; lean_object* v___y_3923_; lean_object* v___y_3924_; lean_object* v___x_3952_; 
lean_dec_ref(v_b_3912_);
v_head_3918_ = lean_ctor_get(v_as_x27_3911_, 0);
v_tail_3919_ = lean_ctor_get(v_as_x27_3911_, 1);
v_env_3920_ = lean_ctor_get(v___y_3913_, 0);
v___x_3921_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
lean_inc(v_head_3918_);
lean_inc_ref(v_env_3920_);
v___x_3952_ = l_Lean_Environment_find_x3f(v_env_3920_, v_head_3918_, v___x_3910_);
if (lean_obj_tag(v___x_3952_) == 1)
{
lean_object* v_val_3953_; 
v_val_3953_ = lean_ctor_get(v___x_3952_, 0);
lean_inc(v_val_3953_);
lean_dec_ref_known(v___x_3952_, 1);
if (lean_obj_tag(v_val_3953_) == 4)
{
lean_object* v_val_3954_; lean_object* v_visitedNames_3955_; lean_object* v_visitedLevels_3956_; lean_object* v_visitedExprs_3957_; lean_object* v_visitedConstants_3958_; lean_object* v_noMDataExprs_3959_; uint8_t v_exportMData_3960_; uint8_t v_exportUnsafe_3961_; uint8_t v_ignoreMissing_3962_; lean_object* v_recursorMap_3963_; lean_object* v___x_3965_; uint8_t v_isShared_3966_; uint8_t v_isSharedCheck_4005_; 
v_val_3954_ = lean_ctor_get(v_val_3953_, 0);
lean_inc_ref(v_val_3954_);
lean_dec_ref_known(v_val_3953_, 1);
v_visitedNames_3955_ = lean_ctor_get(v___y_3914_, 0);
v_visitedLevels_3956_ = lean_ctor_get(v___y_3914_, 1);
v_visitedExprs_3957_ = lean_ctor_get(v___y_3914_, 2);
v_visitedConstants_3958_ = lean_ctor_get(v___y_3914_, 3);
v_noMDataExprs_3959_ = lean_ctor_get(v___y_3914_, 4);
v_exportMData_3960_ = lean_ctor_get_uint8(v___y_3914_, sizeof(void*)*6);
v_exportUnsafe_3961_ = lean_ctor_get_uint8(v___y_3914_, sizeof(void*)*6 + 1);
v_ignoreMissing_3962_ = lean_ctor_get_uint8(v___y_3914_, sizeof(void*)*6 + 2);
v_recursorMap_3963_ = lean_ctor_get(v___y_3914_, 5);
v_isSharedCheck_4005_ = !lean_is_exclusive(v___y_3914_);
if (v_isSharedCheck_4005_ == 0)
{
v___x_3965_ = v___y_3914_;
v_isShared_3966_ = v_isSharedCheck_4005_;
goto v_resetjp_3964_;
}
else
{
lean_inc(v_recursorMap_3963_);
lean_inc(v_noMDataExprs_3959_);
lean_inc(v_visitedConstants_3958_);
lean_inc(v_visitedExprs_3957_);
lean_inc(v_visitedLevels_3956_);
lean_inc(v_visitedNames_3955_);
lean_dec(v___y_3914_);
v___x_3965_ = lean_box(0);
v_isShared_3966_ = v_isSharedCheck_4005_;
goto v_resetjp_3964_;
}
v_resetjp_3964_:
{
lean_object* v_toConstantVal_3967_; uint8_t v_kind_3968_; lean_object* v___x_3969_; lean_object* v___x_3971_; 
v_toConstantVal_3967_ = lean_ctor_get(v_val_3954_, 0);
lean_inc_ref(v_toConstantVal_3967_);
v_kind_3968_ = lean_ctor_get_uint8(v_val_3954_, sizeof(void*)*1);
lean_dec_ref(v_val_3954_);
lean_inc(v_head_3918_);
v___x_3969_ = l_Lean_NameHashSet_insert(v_visitedConstants_3958_, v_head_3918_);
if (v_isShared_3966_ == 0)
{
lean_ctor_set(v___x_3965_, 3, v___x_3969_);
v___x_3971_ = v___x_3965_;
goto v_reusejp_3970_;
}
else
{
lean_object* v_reuseFailAlloc_4004_; 
v_reuseFailAlloc_4004_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4004_, 0, v_visitedNames_3955_);
lean_ctor_set(v_reuseFailAlloc_4004_, 1, v_visitedLevels_3956_);
lean_ctor_set(v_reuseFailAlloc_4004_, 2, v_visitedExprs_3957_);
lean_ctor_set(v_reuseFailAlloc_4004_, 3, v___x_3969_);
lean_ctor_set(v_reuseFailAlloc_4004_, 4, v_noMDataExprs_3959_);
lean_ctor_set(v_reuseFailAlloc_4004_, 5, v_recursorMap_3963_);
lean_ctor_set_uint8(v_reuseFailAlloc_4004_, sizeof(void*)*6, v_exportMData_3960_);
lean_ctor_set_uint8(v_reuseFailAlloc_4004_, sizeof(void*)*6 + 1, v_exportUnsafe_3961_);
lean_ctor_set_uint8(v_reuseFailAlloc_4004_, sizeof(void*)*6 + 2, v_ignoreMissing_3962_);
v___x_3971_ = v_reuseFailAlloc_4004_;
goto v_reusejp_3970_;
}
v_reusejp_3970_:
{
lean_object* v___x_3972_; 
v___x_3972_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_3967_, v___y_3913_, v___x_3971_);
if (lean_obj_tag(v___x_3972_) == 0)
{
lean_object* v_a_3973_; lean_object* v_fst_3974_; lean_object* v_snd_3975_; lean_object* v___x_3977_; uint8_t v_isShared_3978_; uint8_t v_isSharedCheck_3995_; 
v_a_3973_ = lean_ctor_get(v___x_3972_, 0);
lean_inc(v_a_3973_);
lean_dec_ref_known(v___x_3972_, 1);
v_fst_3974_ = lean_ctor_get(v_a_3973_, 0);
v_snd_3975_ = lean_ctor_get(v_a_3973_, 1);
v_isSharedCheck_3995_ = !lean_is_exclusive(v_a_3973_);
if (v_isSharedCheck_3995_ == 0)
{
v___x_3977_ = v_a_3973_;
v_isShared_3978_ = v_isSharedCheck_3995_;
goto v_resetjp_3976_;
}
else
{
lean_inc(v_snd_3975_);
lean_inc(v_fst_3974_);
lean_dec(v_a_3973_);
v___x_3977_ = lean_box(0);
v_isShared_3978_ = v_isSharedCheck_3995_;
goto v_resetjp_3976_;
}
v_resetjp_3976_:
{
lean_object* v___x_3979_; lean_object* v___x_3981_; 
v___x_3979_ = l___private_LeanExport_Basic_0__Lean_QuotKind_spelling(v_kind_3968_);
if (v_isShared_3978_ == 0)
{
lean_ctor_set_tag(v___x_3977_, 4);
lean_ctor_set(v___x_3977_, 1, v___x_3979_);
v___x_3981_ = v___x_3977_;
goto v_reusejp_3980_;
}
else
{
lean_object* v_reuseFailAlloc_3994_; 
v_reuseFailAlloc_3994_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3994_, 0, v_fst_3974_);
lean_ctor_set(v_reuseFailAlloc_3994_, 1, v___x_3979_);
v___x_3981_ = v_reuseFailAlloc_3994_;
goto v_reusejp_3980_;
}
v_reusejp_3980_:
{
lean_object* v___x_3982_; 
v___x_3982_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_3981_, v___y_3913_, v_snd_3975_);
if (lean_obj_tag(v___x_3982_) == 0)
{
lean_object* v_a_3983_; lean_object* v_snd_3984_; 
v_a_3983_ = lean_ctor_get(v___x_3982_, 0);
lean_inc(v_a_3983_);
lean_dec_ref_known(v___x_3982_, 1);
v_snd_3984_ = lean_ctor_get(v_a_3983_, 1);
lean_inc(v_snd_3984_);
lean_dec(v_a_3983_);
v_as_x27_3911_ = v_tail_3919_;
v_b_3912_ = v___x_3921_;
v___y_3914_ = v_snd_3984_;
goto _start;
}
else
{
lean_object* v_a_3986_; lean_object* v___x_3988_; uint8_t v_isShared_3989_; uint8_t v_isSharedCheck_3993_; 
v_a_3986_ = lean_ctor_get(v___x_3982_, 0);
v_isSharedCheck_3993_ = !lean_is_exclusive(v___x_3982_);
if (v_isSharedCheck_3993_ == 0)
{
v___x_3988_ = v___x_3982_;
v_isShared_3989_ = v_isSharedCheck_3993_;
goto v_resetjp_3987_;
}
else
{
lean_inc(v_a_3986_);
lean_dec(v___x_3982_);
v___x_3988_ = lean_box(0);
v_isShared_3989_ = v_isSharedCheck_3993_;
goto v_resetjp_3987_;
}
v_resetjp_3987_:
{
lean_object* v___x_3991_; 
if (v_isShared_3989_ == 0)
{
v___x_3991_ = v___x_3988_;
goto v_reusejp_3990_;
}
else
{
lean_object* v_reuseFailAlloc_3992_; 
v_reuseFailAlloc_3992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3992_, 0, v_a_3986_);
v___x_3991_ = v_reuseFailAlloc_3992_;
goto v_reusejp_3990_;
}
v_reusejp_3990_:
{
return v___x_3991_;
}
}
}
}
}
}
else
{
lean_object* v_a_3996_; lean_object* v___x_3998_; uint8_t v_isShared_3999_; uint8_t v_isSharedCheck_4003_; 
v_a_3996_ = lean_ctor_get(v___x_3972_, 0);
v_isSharedCheck_4003_ = !lean_is_exclusive(v___x_3972_);
if (v_isSharedCheck_4003_ == 0)
{
v___x_3998_ = v___x_3972_;
v_isShared_3999_ = v_isSharedCheck_4003_;
goto v_resetjp_3997_;
}
else
{
lean_inc(v_a_3996_);
lean_dec(v___x_3972_);
v___x_3998_ = lean_box(0);
v_isShared_3999_ = v_isSharedCheck_4003_;
goto v_resetjp_3997_;
}
v_resetjp_3997_:
{
lean_object* v___x_4001_; 
if (v_isShared_3999_ == 0)
{
v___x_4001_ = v___x_3998_;
goto v_reusejp_4000_;
}
else
{
lean_object* v_reuseFailAlloc_4002_; 
v_reuseFailAlloc_4002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4002_, 0, v_a_3996_);
v___x_4001_ = v_reuseFailAlloc_4002_;
goto v_reusejp_4000_;
}
v_reusejp_4000_:
{
return v___x_4001_;
}
}
}
}
}
}
else
{
lean_dec(v_val_3953_);
v___y_3923_ = v___y_3913_;
v___y_3924_ = v___y_3914_;
goto v___jp_3922_;
}
}
else
{
lean_dec(v___x_3952_);
v___y_3923_ = v___y_3913_;
v___y_3924_ = v___y_3914_;
goto v___jp_3922_;
}
v___jp_3922_:
{
uint8_t v_ignoreMissing_3925_; 
v_ignoreMissing_3925_ = lean_ctor_get_uint8(v___y_3924_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_3925_ == 0)
{
lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; uint8_t v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; 
v___x_3926_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_3927_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_3928_ = lean_unsigned_to_nat(289u);
v___x_3929_ = lean_unsigned_to_nat(52u);
v___x_3930_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_3931_ = 1;
lean_inc(v_head_3918_);
v___x_3932_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_head_3918_, v___x_3931_);
v___x_3933_ = lean_string_append(v___x_3930_, v___x_3932_);
lean_dec_ref(v___x_3932_);
v___x_3934_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2));
v___x_3935_ = lean_string_append(v___x_3933_, v___x_3934_);
v___x_3936_ = l_mkPanicMessageWithDecl(v___x_3926_, v___x_3927_, v___x_3928_, v___x_3929_, v___x_3935_);
lean_dec_ref(v___x_3935_);
v___x_3937_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_3936_, v___y_3923_, v___y_3924_);
if (lean_obj_tag(v___x_3937_) == 0)
{
lean_object* v_a_3938_; lean_object* v_snd_3939_; 
v_a_3938_ = lean_ctor_get(v___x_3937_, 0);
lean_inc(v_a_3938_);
lean_dec_ref_known(v___x_3937_, 1);
v_snd_3939_ = lean_ctor_get(v_a_3938_, 1);
lean_inc(v_snd_3939_);
lean_dec(v_a_3938_);
v_as_x27_3911_ = v_tail_3919_;
v_b_3912_ = v___x_3921_;
v___y_3914_ = v_snd_3939_;
goto _start;
}
else
{
lean_object* v_a_3941_; lean_object* v___x_3943_; uint8_t v_isShared_3944_; uint8_t v_isSharedCheck_3948_; 
v_a_3941_ = lean_ctor_get(v___x_3937_, 0);
v_isSharedCheck_3948_ = !lean_is_exclusive(v___x_3937_);
if (v_isSharedCheck_3948_ == 0)
{
v___x_3943_ = v___x_3937_;
v_isShared_3944_ = v_isSharedCheck_3948_;
goto v_resetjp_3942_;
}
else
{
lean_inc(v_a_3941_);
lean_dec(v___x_3937_);
v___x_3943_ = lean_box(0);
v_isShared_3944_ = v_isSharedCheck_3948_;
goto v_resetjp_3942_;
}
v_resetjp_3942_:
{
lean_object* v___x_3946_; 
if (v_isShared_3944_ == 0)
{
v___x_3946_ = v___x_3943_;
goto v_reusejp_3945_;
}
else
{
lean_object* v_reuseFailAlloc_3947_; 
v_reuseFailAlloc_3947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3947_, 0, v_a_3941_);
v___x_3946_ = v_reuseFailAlloc_3947_;
goto v_reusejp_3945_;
}
v_reusejp_3945_:
{
return v___x_3946_;
}
}
}
}
else
{
lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
v___x_3949_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__4));
v___x_3950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3950_, 0, v___x_3949_);
lean_ctor_set(v___x_3950_, 1, v___y_3924_);
v___x_3951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3950_);
return v___x_3951_;
}
}
}
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__13(void){
_start:
{
lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; 
v___x_4008_ = l_Lean_NameSet_empty;
v___x_4009_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4010_, 0, v___x_4009_);
lean_ctor_set(v___x_4010_, 1, v___x_4008_);
return v___x_4010_;
}
}
static lean_object* _init_l_LeanExport_dumpConstant___closed__14(void){
_start:
{
lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; 
v___x_4011_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__13, &l_LeanExport_dumpConstant___closed__13_once, _init_l_LeanExport_dumpConstant___closed__13);
v___x_4012_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4013_, 0, v___x_4012_);
lean_ctor_set(v___x_4013_, 1, v___x_4011_);
return v___x_4013_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; 
v___x_4016_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__1));
v___x_4017_ = lean_unsigned_to_nat(11u);
v___x_4018_ = lean_unsigned_to_nat(310u);
v___x_4019_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4020_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4021_ = l_mkPanicMessageWithDecl(v___x_4020_, v___x_4019_, v___x_4018_, v___x_4017_, v___x_4016_);
return v___x_4021_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; 
v___x_4023_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__3));
v___x_4024_ = lean_unsigned_to_nat(6u);
v___x_4025_ = lean_unsigned_to_nat(298u);
v___x_4026_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4027_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4028_ = l_mkPanicMessageWithDecl(v___x_4027_, v___x_4026_, v___x_4025_, v___x_4024_, v___x_4023_);
return v___x_4028_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(uint8_t v___x_4029_, lean_object* v_val_4030_, lean_object* v_as_x27_4031_, lean_object* v_b_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_){
_start:
{
if (lean_obj_tag(v_as_x27_4031_) == 0)
{
lean_object* v___x_4036_; lean_object* v___x_4037_; 
v___x_4036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4036_, 0, v_b_4032_);
lean_ctor_set(v___x_4036_, 1, v___y_4034_);
v___x_4037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4037_, 0, v___x_4036_);
return v___x_4037_;
}
else
{
lean_object* v_head_4038_; lean_object* v_tail_4039_; lean_object* v___y_4041_; lean_object* v_snd_4072_; lean_object* v_fst_4073_; lean_object* v_fst_4074_; lean_object* v_snd_4075_; lean_object* v___y_4077_; lean_object* v_toConstantVal_4078_; lean_object* v_ctors_4079_; uint8_t v___y_4080_; lean_object* v___y_4159_; lean_object* v_env_4170_; lean_object* v___x_4171_; 
v_head_4038_ = lean_ctor_get(v_as_x27_4031_, 0);
v_tail_4039_ = lean_ctor_get(v_as_x27_4031_, 1);
v_snd_4072_ = lean_ctor_get(v_b_4032_, 1);
lean_inc(v_snd_4072_);
v_fst_4073_ = lean_ctor_get(v_b_4032_, 0);
lean_inc(v_fst_4073_);
lean_dec_ref(v_b_4032_);
v_fst_4074_ = lean_ctor_get(v_snd_4072_, 0);
lean_inc(v_fst_4074_);
v_snd_4075_ = lean_ctor_get(v_snd_4072_, 1);
lean_inc(v_snd_4075_);
lean_dec(v_snd_4072_);
v_env_4170_ = lean_ctor_get(v___y_4033_, 0);
lean_inc(v_head_4038_);
lean_inc_ref(v_env_4170_);
v___x_4171_ = l_Lean_Environment_find_x3f(v_env_4170_, v_head_4038_, v___x_4029_);
if (lean_obj_tag(v___x_4171_) == 0)
{
lean_object* v___x_4172_; lean_object* v___x_4173_; 
v___x_4172_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__8);
v___x_4173_ = l_panic___at___00LeanExport_dumpConstant_spec__5(v___x_4172_);
v___y_4159_ = v___x_4173_;
goto v___jp_4158_;
}
else
{
lean_object* v_val_4174_; 
v_val_4174_ = lean_ctor_get(v___x_4171_, 0);
lean_inc(v_val_4174_);
lean_dec_ref_known(v___x_4171_, 1);
v___y_4159_ = v_val_4174_;
goto v___jp_4158_;
}
v___jp_4040_:
{
if (lean_obj_tag(v___y_4041_) == 0)
{
lean_object* v_a_4042_; lean_object* v___x_4044_; uint8_t v_isShared_4045_; uint8_t v_isSharedCheck_4063_; 
v_a_4042_ = lean_ctor_get(v___y_4041_, 0);
v_isSharedCheck_4063_ = !lean_is_exclusive(v___y_4041_);
if (v_isSharedCheck_4063_ == 0)
{
v___x_4044_ = v___y_4041_;
v_isShared_4045_ = v_isSharedCheck_4063_;
goto v_resetjp_4043_;
}
else
{
lean_inc(v_a_4042_);
lean_dec(v___y_4041_);
v___x_4044_ = lean_box(0);
v_isShared_4045_ = v_isSharedCheck_4063_;
goto v_resetjp_4043_;
}
v_resetjp_4043_:
{
lean_object* v_fst_4046_; 
v_fst_4046_ = lean_ctor_get(v_a_4042_, 0);
lean_inc(v_fst_4046_);
if (lean_obj_tag(v_fst_4046_) == 0)
{
lean_object* v_snd_4047_; lean_object* v___x_4049_; uint8_t v_isShared_4050_; uint8_t v_isSharedCheck_4058_; 
v_snd_4047_ = lean_ctor_get(v_a_4042_, 1);
v_isSharedCheck_4058_ = !lean_is_exclusive(v_a_4042_);
if (v_isSharedCheck_4058_ == 0)
{
lean_object* v_unused_4059_; 
v_unused_4059_ = lean_ctor_get(v_a_4042_, 0);
lean_dec(v_unused_4059_);
v___x_4049_ = v_a_4042_;
v_isShared_4050_ = v_isSharedCheck_4058_;
goto v_resetjp_4048_;
}
else
{
lean_inc(v_snd_4047_);
lean_dec(v_a_4042_);
v___x_4049_ = lean_box(0);
v_isShared_4050_ = v_isSharedCheck_4058_;
goto v_resetjp_4048_;
}
v_resetjp_4048_:
{
lean_object* v_a_4051_; lean_object* v___x_4053_; 
v_a_4051_ = lean_ctor_get(v_fst_4046_, 0);
lean_inc(v_a_4051_);
lean_dec_ref_known(v_fst_4046_, 1);
if (v_isShared_4050_ == 0)
{
lean_ctor_set(v___x_4049_, 0, v_a_4051_);
v___x_4053_ = v___x_4049_;
goto v_reusejp_4052_;
}
else
{
lean_object* v_reuseFailAlloc_4057_; 
v_reuseFailAlloc_4057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4057_, 0, v_a_4051_);
lean_ctor_set(v_reuseFailAlloc_4057_, 1, v_snd_4047_);
v___x_4053_ = v_reuseFailAlloc_4057_;
goto v_reusejp_4052_;
}
v_reusejp_4052_:
{
lean_object* v___x_4055_; 
if (v_isShared_4045_ == 0)
{
lean_ctor_set(v___x_4044_, 0, v___x_4053_);
v___x_4055_ = v___x_4044_;
goto v_reusejp_4054_;
}
else
{
lean_object* v_reuseFailAlloc_4056_; 
v_reuseFailAlloc_4056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4056_, 0, v___x_4053_);
v___x_4055_ = v_reuseFailAlloc_4056_;
goto v_reusejp_4054_;
}
v_reusejp_4054_:
{
return v___x_4055_;
}
}
}
}
else
{
lean_object* v_snd_4060_; lean_object* v_a_4061_; 
lean_del_object(v___x_4044_);
v_snd_4060_ = lean_ctor_get(v_a_4042_, 1);
lean_inc(v_snd_4060_);
lean_dec(v_a_4042_);
v_a_4061_ = lean_ctor_get(v_fst_4046_, 0);
lean_inc(v_a_4061_);
lean_dec_ref_known(v_fst_4046_, 1);
v_as_x27_4031_ = v_tail_4039_;
v_b_4032_ = v_a_4061_;
v___y_4034_ = v_snd_4060_;
goto _start;
}
}
}
else
{
lean_object* v_a_4064_; lean_object* v___x_4066_; uint8_t v_isShared_4067_; uint8_t v_isSharedCheck_4071_; 
v_a_4064_ = lean_ctor_get(v___y_4041_, 0);
v_isSharedCheck_4071_ = !lean_is_exclusive(v___y_4041_);
if (v_isSharedCheck_4071_ == 0)
{
v___x_4066_ = v___y_4041_;
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
else
{
lean_inc(v_a_4064_);
lean_dec(v___y_4041_);
v___x_4066_ = lean_box(0);
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
v_resetjp_4065_:
{
lean_object* v___x_4069_; 
if (v_isShared_4067_ == 0)
{
v___x_4069_ = v___x_4066_;
goto v_reusejp_4068_;
}
else
{
lean_object* v_reuseFailAlloc_4070_; 
v_reuseFailAlloc_4070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4070_, 0, v_a_4064_);
v___x_4069_ = v_reuseFailAlloc_4070_;
goto v_reusejp_4068_;
}
v_reusejp_4068_:
{
return v___x_4069_;
}
}
}
}
v___jp_4076_:
{
lean_object* v___x_4081_; lean_object* v___x_4082_; 
v___x_4081_ = lean_array_push(v_fst_4073_, v___y_4077_);
v___x_4082_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_4080_, v___x_4029_, v_ctors_4079_, v_fst_4074_, v___y_4033_, v___y_4034_);
lean_dec(v_ctors_4079_);
if (lean_obj_tag(v___x_4082_) == 0)
{
lean_object* v_a_4083_; lean_object* v_snd_4084_; lean_object* v_fst_4085_; lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4149_; 
v_a_4083_ = lean_ctor_get(v___x_4082_, 0);
lean_inc(v_a_4083_);
lean_dec_ref_known(v___x_4082_, 1);
v_snd_4084_ = lean_ctor_get(v_a_4083_, 1);
v_fst_4085_ = lean_ctor_get(v_a_4083_, 0);
v_isSharedCheck_4149_ = !lean_is_exclusive(v_a_4083_);
if (v_isSharedCheck_4149_ == 0)
{
v___x_4087_ = v_a_4083_;
v_isShared_4088_ = v_isSharedCheck_4149_;
goto v_resetjp_4086_;
}
else
{
lean_inc(v_snd_4084_);
lean_inc(v_fst_4085_);
lean_dec(v_a_4083_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4149_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v_visitedNames_4089_; lean_object* v_visitedLevels_4090_; lean_object* v_visitedExprs_4091_; lean_object* v_visitedConstants_4092_; lean_object* v_noMDataExprs_4093_; uint8_t v_exportMData_4094_; uint8_t v_exportUnsafe_4095_; uint8_t v_ignoreMissing_4096_; lean_object* v_recursorMap_4097_; lean_object* v___x_4099_; uint8_t v_isShared_4100_; uint8_t v_isSharedCheck_4148_; 
v_visitedNames_4089_ = lean_ctor_get(v_snd_4084_, 0);
v_visitedLevels_4090_ = lean_ctor_get(v_snd_4084_, 1);
v_visitedExprs_4091_ = lean_ctor_get(v_snd_4084_, 2);
v_visitedConstants_4092_ = lean_ctor_get(v_snd_4084_, 3);
v_noMDataExprs_4093_ = lean_ctor_get(v_snd_4084_, 4);
v_exportMData_4094_ = lean_ctor_get_uint8(v_snd_4084_, sizeof(void*)*6);
v_exportUnsafe_4095_ = lean_ctor_get_uint8(v_snd_4084_, sizeof(void*)*6 + 1);
v_ignoreMissing_4096_ = lean_ctor_get_uint8(v_snd_4084_, sizeof(void*)*6 + 2);
v_recursorMap_4097_ = lean_ctor_get(v_snd_4084_, 5);
v_isSharedCheck_4148_ = !lean_is_exclusive(v_snd_4084_);
if (v_isSharedCheck_4148_ == 0)
{
v___x_4099_ = v_snd_4084_;
v_isShared_4100_ = v_isSharedCheck_4148_;
goto v_resetjp_4098_;
}
else
{
lean_inc(v_recursorMap_4097_);
lean_inc(v_noMDataExprs_4093_);
lean_inc(v_visitedConstants_4092_);
lean_inc(v_visitedExprs_4091_);
lean_inc(v_visitedLevels_4090_);
lean_inc(v_visitedNames_4089_);
lean_dec(v_snd_4084_);
v___x_4099_ = lean_box(0);
v_isShared_4100_ = v_isSharedCheck_4148_;
goto v_resetjp_4098_;
}
v_resetjp_4098_:
{
lean_object* v_type_4101_; lean_object* v___x_4102_; lean_object* v___x_4104_; 
v_type_4101_ = lean_ctor_get(v_toConstantVal_4078_, 2);
lean_inc_ref(v_type_4101_);
lean_dec_ref(v_toConstantVal_4078_);
lean_inc(v_head_4038_);
v___x_4102_ = l_Lean_NameHashSet_insert(v_visitedConstants_4092_, v_head_4038_);
if (v_isShared_4100_ == 0)
{
lean_ctor_set(v___x_4099_, 3, v___x_4102_);
v___x_4104_ = v___x_4099_;
goto v_reusejp_4103_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v_visitedNames_4089_);
lean_ctor_set(v_reuseFailAlloc_4147_, 1, v_visitedLevels_4090_);
lean_ctor_set(v_reuseFailAlloc_4147_, 2, v_visitedExprs_4091_);
lean_ctor_set(v_reuseFailAlloc_4147_, 3, v___x_4102_);
lean_ctor_set(v_reuseFailAlloc_4147_, 4, v_noMDataExprs_4093_);
lean_ctor_set(v_reuseFailAlloc_4147_, 5, v_recursorMap_4097_);
lean_ctor_set_uint8(v_reuseFailAlloc_4147_, sizeof(void*)*6, v_exportMData_4094_);
lean_ctor_set_uint8(v_reuseFailAlloc_4147_, sizeof(void*)*6 + 1, v_exportUnsafe_4095_);
lean_ctor_set_uint8(v_reuseFailAlloc_4147_, sizeof(void*)*6 + 2, v_ignoreMissing_4096_);
v___x_4104_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4103_;
}
v_reusejp_4103_:
{
lean_object* v___x_4105_; 
v___x_4105_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4101_, v___y_4033_, v___x_4104_);
if (lean_obj_tag(v___x_4105_) == 0)
{
lean_object* v_a_4106_; lean_object* v_snd_4107_; lean_object* v___x_4109_; uint8_t v_isShared_4110_; uint8_t v_isSharedCheck_4137_; 
v_a_4106_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4106_);
lean_dec_ref_known(v___x_4105_, 1);
v_snd_4107_ = lean_ctor_get(v_a_4106_, 1);
v_isSharedCheck_4137_ = !lean_is_exclusive(v_a_4106_);
if (v_isSharedCheck_4137_ == 0)
{
lean_object* v_unused_4138_; 
v_unused_4138_ = lean_ctor_get(v_a_4106_, 0);
lean_dec(v_unused_4138_);
v___x_4109_ = v_a_4106_;
v_isShared_4110_ = v_isSharedCheck_4137_;
goto v_resetjp_4108_;
}
else
{
lean_inc(v_snd_4107_);
lean_dec(v_a_4106_);
v___x_4109_ = lean_box(0);
v_isShared_4110_ = v_isSharedCheck_4137_;
goto v_resetjp_4108_;
}
v_resetjp_4108_:
{
lean_object* v_toConstantVal_4111_; lean_object* v_recursorMap_4112_; lean_object* v_name_4113_; lean_object* v___x_4114_; 
v_toConstantVal_4111_ = lean_ctor_get(v_val_4030_, 0);
v_recursorMap_4112_ = lean_ctor_get(v_snd_4107_, 5);
v_name_4113_ = lean_ctor_get(v_toConstantVal_4111_, 0);
v___x_4114_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_recursorMap_4112_, v_name_4113_);
if (lean_obj_tag(v___x_4114_) == 1)
{
lean_object* v_val_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4119_; 
v_val_4115_ = lean_ctor_get(v___x_4114_, 0);
lean_inc(v_val_4115_);
lean_dec_ref_known(v___x_4114_, 1);
v___x_4116_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__0));
v___x_4117_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___x_4116_, v_snd_4075_, v_val_4115_);
if (v_isShared_4110_ == 0)
{
lean_ctor_set(v___x_4109_, 1, v___x_4117_);
lean_ctor_set(v___x_4109_, 0, v_fst_4085_);
v___x_4119_ = v___x_4109_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4124_; 
v_reuseFailAlloc_4124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4124_, 0, v_fst_4085_);
lean_ctor_set(v_reuseFailAlloc_4124_, 1, v___x_4117_);
v___x_4119_ = v_reuseFailAlloc_4124_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
lean_object* v___x_4121_; 
if (v_isShared_4088_ == 0)
{
lean_ctor_set(v___x_4087_, 1, v___x_4119_);
lean_ctor_set(v___x_4087_, 0, v___x_4081_);
v___x_4121_ = v___x_4087_;
goto v_reusejp_4120_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v___x_4081_);
lean_ctor_set(v_reuseFailAlloc_4123_, 1, v___x_4119_);
v___x_4121_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4120_;
}
v_reusejp_4120_:
{
v_as_x27_4031_ = v_tail_4039_;
v_b_4032_ = v___x_4121_;
v___y_4034_ = v_snd_4107_;
goto _start;
}
}
}
else
{
lean_object* v___x_4125_; lean_object* v___x_4126_; uint8_t v___x_4127_; 
lean_dec(v___x_4114_);
v___x_4125_ = lean_array_get_size(v_fst_4085_);
v___x_4126_ = lean_unsigned_to_nat(0u);
v___x_4127_ = lean_nat_dec_eq(v___x_4125_, v___x_4126_);
if (v___x_4127_ == 0)
{
lean_object* v___x_4128_; lean_object* v___x_4129_; 
lean_del_object(v___x_4109_);
lean_del_object(v___x_4087_);
lean_dec(v_fst_4085_);
lean_dec_ref(v___x_4081_);
lean_dec(v_snd_4075_);
v___x_4128_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__2);
v___x_4129_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_4128_, v___y_4033_, v_snd_4107_);
v___y_4041_ = v___x_4129_;
goto v___jp_4040_;
}
else
{
lean_object* v___x_4131_; 
if (v_isShared_4110_ == 0)
{
lean_ctor_set(v___x_4109_, 1, v_snd_4075_);
lean_ctor_set(v___x_4109_, 0, v_fst_4085_);
v___x_4131_ = v___x_4109_;
goto v_reusejp_4130_;
}
else
{
lean_object* v_reuseFailAlloc_4136_; 
v_reuseFailAlloc_4136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4136_, 0, v_fst_4085_);
lean_ctor_set(v_reuseFailAlloc_4136_, 1, v_snd_4075_);
v___x_4131_ = v_reuseFailAlloc_4136_;
goto v_reusejp_4130_;
}
v_reusejp_4130_:
{
lean_object* v___x_4133_; 
if (v_isShared_4088_ == 0)
{
lean_ctor_set(v___x_4087_, 1, v___x_4131_);
lean_ctor_set(v___x_4087_, 0, v___x_4081_);
v___x_4133_ = v___x_4087_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4135_; 
v_reuseFailAlloc_4135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4135_, 0, v___x_4081_);
lean_ctor_set(v_reuseFailAlloc_4135_, 1, v___x_4131_);
v___x_4133_ = v_reuseFailAlloc_4135_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
v_as_x27_4031_ = v_tail_4039_;
v_b_4032_ = v___x_4133_;
v___y_4034_ = v_snd_4107_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_a_4139_; lean_object* v___x_4141_; uint8_t v_isShared_4142_; uint8_t v_isSharedCheck_4146_; 
lean_del_object(v___x_4087_);
lean_dec(v_fst_4085_);
lean_dec_ref(v___x_4081_);
lean_dec(v_snd_4075_);
v_a_4139_ = lean_ctor_get(v___x_4105_, 0);
v_isSharedCheck_4146_ = !lean_is_exclusive(v___x_4105_);
if (v_isSharedCheck_4146_ == 0)
{
v___x_4141_ = v___x_4105_;
v_isShared_4142_ = v_isSharedCheck_4146_;
goto v_resetjp_4140_;
}
else
{
lean_inc(v_a_4139_);
lean_dec(v___x_4105_);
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
}
}
}
else
{
lean_object* v_a_4150_; lean_object* v___x_4152_; uint8_t v_isShared_4153_; uint8_t v_isSharedCheck_4157_; 
lean_dec_ref(v___x_4081_);
lean_dec_ref(v_toConstantVal_4078_);
lean_dec(v_snd_4075_);
v_a_4150_ = lean_ctor_get(v___x_4082_, 0);
v_isSharedCheck_4157_ = !lean_is_exclusive(v___x_4082_);
if (v_isSharedCheck_4157_ == 0)
{
v___x_4152_ = v___x_4082_;
v_isShared_4153_ = v_isSharedCheck_4157_;
goto v_resetjp_4151_;
}
else
{
lean_inc(v_a_4150_);
lean_dec(v___x_4082_);
v___x_4152_ = lean_box(0);
v_isShared_4153_ = v_isSharedCheck_4157_;
goto v_resetjp_4151_;
}
v_resetjp_4151_:
{
lean_object* v___x_4155_; 
if (v_isShared_4153_ == 0)
{
v___x_4155_ = v___x_4152_;
goto v_reusejp_4154_;
}
else
{
lean_object* v_reuseFailAlloc_4156_; 
v_reuseFailAlloc_4156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4156_, 0, v_a_4150_);
v___x_4155_ = v_reuseFailAlloc_4156_;
goto v_reusejp_4154_;
}
v_reusejp_4154_:
{
return v___x_4155_;
}
}
}
}
v___jp_4158_:
{
lean_object* v___x_4160_; uint8_t v_isUnsafe_4161_; 
v___x_4160_ = l_Lean_ConstantInfo_inductiveVal_x21(v___y_4159_);
lean_dec_ref(v___y_4159_);
v_isUnsafe_4161_ = lean_ctor_get_uint8(v___x_4160_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4161_ == 0)
{
lean_object* v_toConstantVal_4162_; lean_object* v_ctors_4163_; uint8_t v___x_4164_; 
v_toConstantVal_4162_ = lean_ctor_get(v___x_4160_, 0);
lean_inc_ref(v_toConstantVal_4162_);
v_ctors_4163_ = lean_ctor_get(v___x_4160_, 4);
lean_inc(v_ctors_4163_);
v___x_4164_ = 1;
v___y_4077_ = v___x_4160_;
v_toConstantVal_4078_ = v_toConstantVal_4162_;
v_ctors_4079_ = v_ctors_4163_;
v___y_4080_ = v___x_4164_;
goto v___jp_4076_;
}
else
{
uint8_t v_exportUnsafe_4165_; 
v_exportUnsafe_4165_ = lean_ctor_get_uint8(v___y_4034_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_4165_ == 0)
{
lean_object* v___x_4166_; lean_object* v___x_4167_; 
lean_dec_ref(v___x_4160_);
lean_dec(v_snd_4075_);
lean_dec(v_fst_4074_);
lean_dec(v_fst_4073_);
v___x_4166_ = lean_obj_once(&l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4, &l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___closed__4);
v___x_4167_ = l_panic___at___00LeanExport_dumpConstant_spec__10(v___x_4166_, v___y_4033_, v___y_4034_);
v___y_4041_ = v___x_4167_;
goto v___jp_4040_;
}
else
{
lean_object* v_toConstantVal_4168_; lean_object* v_ctors_4169_; 
v_toConstantVal_4168_ = lean_ctor_get(v___x_4160_, 0);
lean_inc_ref(v_toConstantVal_4168_);
v_ctors_4169_ = lean_ctor_get(v___x_4160_, 4);
lean_inc(v_ctors_4169_);
v___y_4077_ = v___x_4160_;
v_toConstantVal_4078_ = v_toConstantVal_4168_;
v_ctors_4079_ = v_ctors_4169_;
v___y_4080_ = v_exportUnsafe_4165_;
goto v___jp_4076_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(lean_object* v_as_4175_, size_t v_sz_4176_, size_t v_i_4177_, lean_object* v_b_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_){
_start:
{
uint8_t v___x_4182_; 
v___x_4182_ = lean_usize_dec_lt(v_i_4177_, v_sz_4176_);
if (v___x_4182_ == 0)
{
lean_object* v___x_4183_; lean_object* v___x_4184_; 
v___x_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4183_, 0, v_b_4178_);
lean_ctor_set(v___x_4183_, 1, v___y_4180_);
v___x_4184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4184_, 0, v___x_4183_);
return v___x_4184_;
}
else
{
lean_object* v_visitedNames_4185_; lean_object* v_visitedLevels_4186_; lean_object* v_visitedExprs_4187_; lean_object* v_visitedConstants_4188_; lean_object* v_noMDataExprs_4189_; uint8_t v_exportMData_4190_; uint8_t v_exportUnsafe_4191_; uint8_t v_ignoreMissing_4192_; lean_object* v_recursorMap_4193_; lean_object* v___x_4195_; uint8_t v_isShared_4196_; uint8_t v_isSharedCheck_4212_; 
v_visitedNames_4185_ = lean_ctor_get(v___y_4180_, 0);
v_visitedLevels_4186_ = lean_ctor_get(v___y_4180_, 1);
v_visitedExprs_4187_ = lean_ctor_get(v___y_4180_, 2);
v_visitedConstants_4188_ = lean_ctor_get(v___y_4180_, 3);
v_noMDataExprs_4189_ = lean_ctor_get(v___y_4180_, 4);
v_exportMData_4190_ = lean_ctor_get_uint8(v___y_4180_, sizeof(void*)*6);
v_exportUnsafe_4191_ = lean_ctor_get_uint8(v___y_4180_, sizeof(void*)*6 + 1);
v_ignoreMissing_4192_ = lean_ctor_get_uint8(v___y_4180_, sizeof(void*)*6 + 2);
v_recursorMap_4193_ = lean_ctor_get(v___y_4180_, 5);
v_isSharedCheck_4212_ = !lean_is_exclusive(v___y_4180_);
if (v_isSharedCheck_4212_ == 0)
{
v___x_4195_ = v___y_4180_;
v_isShared_4196_ = v_isSharedCheck_4212_;
goto v_resetjp_4194_;
}
else
{
lean_inc(v_recursorMap_4193_);
lean_inc(v_noMDataExprs_4189_);
lean_inc(v_visitedConstants_4188_);
lean_inc(v_visitedExprs_4187_);
lean_inc(v_visitedLevels_4186_);
lean_inc(v_visitedNames_4185_);
lean_dec(v___y_4180_);
v___x_4195_ = lean_box(0);
v_isShared_4196_ = v_isSharedCheck_4212_;
goto v_resetjp_4194_;
}
v_resetjp_4194_:
{
lean_object* v_a_4197_; lean_object* v_toConstantVal_4198_; lean_object* v_name_4199_; lean_object* v_type_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4204_; 
v_a_4197_ = lean_array_uget_borrowed(v_as_4175_, v_i_4177_);
v_toConstantVal_4198_ = lean_ctor_get(v_a_4197_, 0);
v_name_4199_ = lean_ctor_get(v_toConstantVal_4198_, 0);
v_type_4200_ = lean_ctor_get(v_toConstantVal_4198_, 2);
v___x_4201_ = lean_box(0);
lean_inc(v_name_4199_);
v___x_4202_ = l_Lean_NameHashSet_insert(v_visitedConstants_4188_, v_name_4199_);
if (v_isShared_4196_ == 0)
{
lean_ctor_set(v___x_4195_, 3, v___x_4202_);
v___x_4204_ = v___x_4195_;
goto v_reusejp_4203_;
}
else
{
lean_object* v_reuseFailAlloc_4211_; 
v_reuseFailAlloc_4211_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4211_, 0, v_visitedNames_4185_);
lean_ctor_set(v_reuseFailAlloc_4211_, 1, v_visitedLevels_4186_);
lean_ctor_set(v_reuseFailAlloc_4211_, 2, v_visitedExprs_4187_);
lean_ctor_set(v_reuseFailAlloc_4211_, 3, v___x_4202_);
lean_ctor_set(v_reuseFailAlloc_4211_, 4, v_noMDataExprs_4189_);
lean_ctor_set(v_reuseFailAlloc_4211_, 5, v_recursorMap_4193_);
lean_ctor_set_uint8(v_reuseFailAlloc_4211_, sizeof(void*)*6, v_exportMData_4190_);
lean_ctor_set_uint8(v_reuseFailAlloc_4211_, sizeof(void*)*6 + 1, v_exportUnsafe_4191_);
lean_ctor_set_uint8(v_reuseFailAlloc_4211_, sizeof(void*)*6 + 2, v_ignoreMissing_4192_);
v___x_4204_ = v_reuseFailAlloc_4211_;
goto v_reusejp_4203_;
}
v_reusejp_4203_:
{
lean_object* v___x_4205_; 
lean_inc_ref(v_type_4200_);
v___x_4205_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4200_, v___y_4179_, v___x_4204_);
if (lean_obj_tag(v___x_4205_) == 0)
{
lean_object* v_a_4206_; lean_object* v_snd_4207_; size_t v___x_4208_; size_t v___x_4209_; 
v_a_4206_ = lean_ctor_get(v___x_4205_, 0);
lean_inc(v_a_4206_);
lean_dec_ref_known(v___x_4205_, 1);
v_snd_4207_ = lean_ctor_get(v_a_4206_, 1);
lean_inc(v_snd_4207_);
lean_dec(v_a_4206_);
v___x_4208_ = ((size_t)1ULL);
v___x_4209_ = lean_usize_add(v_i_4177_, v___x_4208_);
v_i_4177_ = v___x_4209_;
v_b_4178_ = v___x_4201_;
v___y_4180_ = v_snd_4207_;
goto _start;
}
else
{
return v___x_4205_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(lean_object* v_as_x27_4213_, lean_object* v_b_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_){
_start:
{
if (lean_obj_tag(v_as_x27_4213_) == 0)
{
lean_object* v___x_4218_; lean_object* v___x_4219_; 
v___x_4218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4218_, 0, v_b_4214_);
lean_ctor_set(v___x_4218_, 1, v___y_4216_);
v___x_4219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4219_, 0, v___x_4218_);
return v___x_4219_;
}
else
{
lean_object* v_head_4220_; lean_object* v_tail_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; 
v_head_4220_ = lean_ctor_get(v_as_x27_4213_, 0);
v_tail_4221_ = lean_ctor_get(v_as_x27_4213_, 1);
v___x_4222_ = lean_box(0);
lean_inc(v_head_4220_);
v___x_4223_ = l_LeanExport_dumpConstant(v_head_4220_, v___y_4215_, v___y_4216_);
if (lean_obj_tag(v___x_4223_) == 0)
{
lean_object* v_a_4224_; lean_object* v_snd_4225_; 
v_a_4224_ = lean_ctor_get(v___x_4223_, 0);
lean_inc(v_a_4224_);
lean_dec_ref_known(v___x_4223_, 1);
v_snd_4225_ = lean_ctor_get(v_a_4224_, 1);
lean_inc(v_snd_4225_);
lean_dec(v_a_4224_);
v_as_x27_4213_ = v_tail_4221_;
v_b_4214_ = v___x_4222_;
v___y_4216_ = v_snd_4225_;
goto _start;
}
else
{
return v___x_4223_;
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant(lean_object* v_c_4227_, lean_object* v_a_4228_, lean_object* v_a_4229_){
_start:
{
lean_object* v___y_4236_; lean_object* v___y_4237_; lean_object* v___y_4238_; lean_object* v_fst_4239_; lean_object* v_snd_4240_; lean_object* v_env_4291_; uint8_t v___x_4292_; lean_object* v___x_4293_; 
v_env_4291_ = lean_ctor_get(v_a_4228_, 0);
v___x_4292_ = 0;
lean_inc(v_c_4227_);
lean_inc_ref(v_env_4291_);
v___x_4293_ = l_Lean_Environment_find_x3f(v_env_4291_, v_c_4227_, v___x_4292_);
if (lean_obj_tag(v___x_4293_) == 1)
{
lean_object* v_val_4294_; uint8_t v___x_4619_; 
v_val_4294_ = lean_ctor_get(v___x_4293_, 0);
lean_inc(v_val_4294_);
lean_dec_ref_known(v___x_4293_, 1);
v___x_4619_ = l_Lean_ConstantInfo_isUnsafe(v_val_4294_);
if (v___x_4619_ == 0)
{
uint8_t v___x_4620_; 
v___x_4620_ = l_Lean_ConstantInfo_isPartial(v_val_4294_);
if (v___x_4620_ == 0)
{
goto v___jp_4295_;
}
else
{
goto v___jp_4617_;
}
}
else
{
goto v___jp_4617_;
}
v___jp_4295_:
{
lean_object* v_visitedNames_4296_; lean_object* v_visitedLevels_4297_; lean_object* v_visitedExprs_4298_; lean_object* v_visitedConstants_4299_; lean_object* v_noMDataExprs_4300_; uint8_t v_exportMData_4301_; uint8_t v_exportUnsafe_4302_; uint8_t v_ignoreMissing_4303_; lean_object* v_recursorMap_4304_; uint8_t v___x_4305_; 
v_visitedNames_4296_ = lean_ctor_get(v_a_4229_, 0);
v_visitedLevels_4297_ = lean_ctor_get(v_a_4229_, 1);
v_visitedExprs_4298_ = lean_ctor_get(v_a_4229_, 2);
v_visitedConstants_4299_ = lean_ctor_get(v_a_4229_, 3);
v_noMDataExprs_4300_ = lean_ctor_get(v_a_4229_, 4);
v_exportMData_4301_ = lean_ctor_get_uint8(v_a_4229_, sizeof(void*)*6);
v_exportUnsafe_4302_ = lean_ctor_get_uint8(v_a_4229_, sizeof(void*)*6 + 1);
v_ignoreMissing_4303_ = lean_ctor_get_uint8(v_a_4229_, sizeof(void*)*6 + 2);
v_recursorMap_4304_ = lean_ctor_get(v_a_4229_, 5);
v___x_4305_ = l_Lean_NameHashSet_contains(v_visitedConstants_4299_, v_c_4227_);
if (v___x_4305_ == 0)
{
lean_object* v___x_4307_; uint8_t v_isShared_4308_; uint8_t v_isSharedCheck_4610_; 
lean_inc(v_recursorMap_4304_);
lean_inc_ref(v_noMDataExprs_4300_);
lean_inc_ref(v_visitedConstants_4299_);
lean_inc_ref(v_visitedExprs_4298_);
lean_inc_ref(v_visitedLevels_4297_);
lean_inc_ref(v_visitedNames_4296_);
v_isSharedCheck_4610_ = !lean_is_exclusive(v_a_4229_);
if (v_isSharedCheck_4610_ == 0)
{
lean_object* v_unused_4611_; lean_object* v_unused_4612_; lean_object* v_unused_4613_; lean_object* v_unused_4614_; lean_object* v_unused_4615_; lean_object* v_unused_4616_; 
v_unused_4611_ = lean_ctor_get(v_a_4229_, 5);
lean_dec(v_unused_4611_);
v_unused_4612_ = lean_ctor_get(v_a_4229_, 4);
lean_dec(v_unused_4612_);
v_unused_4613_ = lean_ctor_get(v_a_4229_, 3);
lean_dec(v_unused_4613_);
v_unused_4614_ = lean_ctor_get(v_a_4229_, 2);
lean_dec(v_unused_4614_);
v_unused_4615_ = lean_ctor_get(v_a_4229_, 1);
lean_dec(v_unused_4615_);
v_unused_4616_ = lean_ctor_get(v_a_4229_, 0);
lean_dec(v_unused_4616_);
v___x_4307_ = v_a_4229_;
v_isShared_4308_ = v_isSharedCheck_4610_;
goto v_resetjp_4306_;
}
else
{
lean_dec(v_a_4229_);
v___x_4307_ = lean_box(0);
v_isShared_4308_ = v_isSharedCheck_4610_;
goto v_resetjp_4306_;
}
v_resetjp_4306_:
{
lean_object* v___x_4309_; lean_object* v___x_4311_; 
v___x_4309_ = l_Lean_NameHashSet_insert(v_visitedConstants_4299_, v_c_4227_);
if (v_isShared_4308_ == 0)
{
lean_ctor_set(v___x_4307_, 3, v___x_4309_);
v___x_4311_ = v___x_4307_;
goto v_reusejp_4310_;
}
else
{
lean_object* v_reuseFailAlloc_4609_; 
v_reuseFailAlloc_4609_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_4609_, 0, v_visitedNames_4296_);
lean_ctor_set(v_reuseFailAlloc_4609_, 1, v_visitedLevels_4297_);
lean_ctor_set(v_reuseFailAlloc_4609_, 2, v_visitedExprs_4298_);
lean_ctor_set(v_reuseFailAlloc_4609_, 3, v___x_4309_);
lean_ctor_set(v_reuseFailAlloc_4609_, 4, v_noMDataExprs_4300_);
lean_ctor_set(v_reuseFailAlloc_4609_, 5, v_recursorMap_4304_);
lean_ctor_set_uint8(v_reuseFailAlloc_4609_, sizeof(void*)*6, v_exportMData_4301_);
lean_ctor_set_uint8(v_reuseFailAlloc_4609_, sizeof(void*)*6 + 1, v_exportUnsafe_4302_);
lean_ctor_set_uint8(v_reuseFailAlloc_4609_, sizeof(void*)*6 + 2, v_ignoreMissing_4303_);
v___x_4311_ = v_reuseFailAlloc_4609_;
goto v_reusejp_4310_;
}
v_reusejp_4310_:
{
switch(lean_obj_tag(v_val_4294_))
{
case 0:
{
lean_object* v_val_4312_; lean_object* v_toConstantVal_4313_; uint8_t v_isUnsafe_4314_; lean_object* v___x_4316_; uint8_t v_isShared_4317_; uint8_t v_isSharedCheck_4338_; 
v_val_4312_ = lean_ctor_get(v_val_4294_, 0);
lean_inc_ref(v_val_4312_);
lean_dec_ref_known(v_val_4294_, 1);
v_toConstantVal_4313_ = lean_ctor_get(v_val_4312_, 0);
v_isUnsafe_4314_ = lean_ctor_get_uint8(v_val_4312_, sizeof(void*)*1);
v_isSharedCheck_4338_ = !lean_is_exclusive(v_val_4312_);
if (v_isSharedCheck_4338_ == 0)
{
v___x_4316_ = v_val_4312_;
v_isShared_4317_ = v_isSharedCheck_4338_;
goto v_resetjp_4315_;
}
else
{
lean_inc(v_toConstantVal_4313_);
lean_dec(v_val_4312_);
v___x_4316_ = lean_box(0);
v_isShared_4317_ = v_isSharedCheck_4338_;
goto v_resetjp_4315_;
}
v_resetjp_4315_:
{
lean_object* v_type_4318_; lean_object* v___x_4319_; 
v_type_4318_ = lean_ctor_get(v_toConstantVal_4313_, 2);
lean_inc_ref(v_type_4318_);
v___x_4319_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4318_, v_a_4228_, v___x_4311_);
if (lean_obj_tag(v___x_4319_) == 0)
{
lean_object* v_a_4320_; lean_object* v_snd_4321_; lean_object* v___x_4322_; 
v_a_4320_ = lean_ctor_get(v___x_4319_, 0);
lean_inc(v_a_4320_);
lean_dec_ref_known(v___x_4319_, 1);
v_snd_4321_ = lean_ctor_get(v_a_4320_, 1);
lean_inc(v_snd_4321_);
lean_dec(v_a_4320_);
v___x_4322_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4313_, v_a_4228_, v_snd_4321_);
if (lean_obj_tag(v___x_4322_) == 0)
{
lean_object* v_a_4323_; lean_object* v_fst_4324_; lean_object* v_snd_4325_; lean_object* v___x_4327_; 
v_a_4323_ = lean_ctor_get(v___x_4322_, 0);
lean_inc(v_a_4323_);
lean_dec_ref_known(v___x_4322_, 1);
v_fst_4324_ = lean_ctor_get(v_a_4323_, 0);
lean_inc(v_fst_4324_);
v_snd_4325_ = lean_ctor_get(v_a_4323_, 1);
lean_inc(v_snd_4325_);
lean_dec(v_a_4323_);
if (v_isShared_4317_ == 0)
{
lean_ctor_set(v___x_4316_, 0, v_fst_4324_);
v___x_4327_ = v___x_4316_;
goto v_reusejp_4326_;
}
else
{
lean_object* v_reuseFailAlloc_4329_; 
v_reuseFailAlloc_4329_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4329_, 0, v_fst_4324_);
lean_ctor_set_uint8(v_reuseFailAlloc_4329_, sizeof(void*)*1, v_isUnsafe_4314_);
v___x_4327_ = v_reuseFailAlloc_4329_;
goto v_reusejp_4326_;
}
v_reusejp_4326_:
{
lean_object* v___x_4328_; 
v___x_4328_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4327_, v_a_4228_, v_snd_4325_);
return v___x_4328_;
}
}
else
{
lean_object* v_a_4330_; lean_object* v___x_4332_; uint8_t v_isShared_4333_; uint8_t v_isSharedCheck_4337_; 
lean_del_object(v___x_4316_);
v_a_4330_ = lean_ctor_get(v___x_4322_, 0);
v_isSharedCheck_4337_ = !lean_is_exclusive(v___x_4322_);
if (v_isSharedCheck_4337_ == 0)
{
v___x_4332_ = v___x_4322_;
v_isShared_4333_ = v_isSharedCheck_4337_;
goto v_resetjp_4331_;
}
else
{
lean_inc(v_a_4330_);
lean_dec(v___x_4322_);
v___x_4332_ = lean_box(0);
v_isShared_4333_ = v_isSharedCheck_4337_;
goto v_resetjp_4331_;
}
v_resetjp_4331_:
{
lean_object* v___x_4335_; 
if (v_isShared_4333_ == 0)
{
v___x_4335_ = v___x_4332_;
goto v_reusejp_4334_;
}
else
{
lean_object* v_reuseFailAlloc_4336_; 
v_reuseFailAlloc_4336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4336_, 0, v_a_4330_);
v___x_4335_ = v_reuseFailAlloc_4336_;
goto v_reusejp_4334_;
}
v_reusejp_4334_:
{
return v___x_4335_;
}
}
}
}
else
{
lean_del_object(v___x_4316_);
lean_dec_ref(v_toConstantVal_4313_);
return v___x_4319_;
}
}
}
case 1:
{
lean_object* v_val_4339_; lean_object* v_toConstantVal_4340_; lean_object* v_value_4341_; lean_object* v_hints_4342_; uint8_t v_safety_4343_; lean_object* v_all_4344_; lean_object* v_type_4345_; lean_object* v___x_4346_; 
v_val_4339_ = lean_ctor_get(v_val_4294_, 0);
lean_inc_ref(v_val_4339_);
lean_dec_ref_known(v_val_4294_, 1);
v_toConstantVal_4340_ = lean_ctor_get(v_val_4339_, 0);
lean_inc_ref(v_toConstantVal_4340_);
v_value_4341_ = lean_ctor_get(v_val_4339_, 1);
lean_inc_ref(v_value_4341_);
v_hints_4342_ = lean_ctor_get(v_val_4339_, 2);
lean_inc(v_hints_4342_);
v_safety_4343_ = lean_ctor_get_uint8(v_val_4339_, sizeof(void*)*4);
v_all_4344_ = lean_ctor_get(v_val_4339_, 3);
lean_inc(v_all_4344_);
lean_dec_ref(v_val_4339_);
v_type_4345_ = lean_ctor_get(v_toConstantVal_4340_, 2);
lean_inc_ref(v_type_4345_);
v___x_4346_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4345_, v_a_4228_, v___x_4311_);
if (lean_obj_tag(v___x_4346_) == 0)
{
lean_object* v_a_4347_; lean_object* v_snd_4348_; lean_object* v___x_4349_; 
v_a_4347_ = lean_ctor_get(v___x_4346_, 0);
lean_inc(v_a_4347_);
lean_dec_ref_known(v___x_4346_, 1);
v_snd_4348_ = lean_ctor_get(v_a_4347_, 1);
lean_inc(v_snd_4348_);
lean_dec(v_a_4347_);
lean_inc_ref(v_value_4341_);
v___x_4349_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4341_, v_a_4228_, v_snd_4348_);
if (lean_obj_tag(v___x_4349_) == 0)
{
lean_object* v_a_4350_; lean_object* v_snd_4351_; lean_object* v___x_4352_; 
v_a_4350_ = lean_ctor_get(v___x_4349_, 0);
lean_inc(v_a_4350_);
lean_dec_ref_known(v___x_4349_, 1);
v_snd_4351_ = lean_ctor_get(v_a_4350_, 1);
lean_inc(v_snd_4351_);
lean_dec(v_a_4350_);
v___x_4352_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4340_, v_a_4228_, v_snd_4351_);
if (lean_obj_tag(v___x_4352_) == 0)
{
lean_object* v_a_4353_; lean_object* v_fst_4354_; lean_object* v_snd_4355_; lean_object* v___x_4356_; 
v_a_4353_ = lean_ctor_get(v___x_4352_, 0);
lean_inc(v_a_4353_);
lean_dec_ref_known(v___x_4352_, 1);
v_fst_4354_ = lean_ctor_get(v_a_4353_, 0);
lean_inc(v_fst_4354_);
v_snd_4355_ = lean_ctor_get(v_a_4353_, 1);
lean_inc(v_snd_4355_);
lean_dec(v_a_4353_);
v___x_4356_ = l_LeanExport_dumpExpr(v_value_4341_, v_a_4228_, v_snd_4355_);
if (lean_obj_tag(v___x_4356_) == 0)
{
lean_object* v_a_4357_; lean_object* v_fst_4358_; lean_object* v_snd_4359_; lean_object* v___x_4360_; 
v_a_4357_ = lean_ctor_get(v___x_4356_, 0);
lean_inc(v_a_4357_);
lean_dec_ref_known(v___x_4356_, 1);
v_fst_4358_ = lean_ctor_get(v_a_4357_, 0);
lean_inc(v_fst_4358_);
v_snd_4359_ = lean_ctor_get(v_a_4357_, 1);
lean_inc(v_snd_4359_);
lean_dec(v_a_4357_);
v___x_4360_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4344_, v_a_4228_, v_snd_4359_);
if (lean_obj_tag(v___x_4360_) == 0)
{
lean_object* v_a_4361_; lean_object* v_fst_4362_; lean_object* v_snd_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v_a_4361_ = lean_ctor_get(v___x_4360_, 0);
lean_inc(v_a_4361_);
lean_dec_ref_known(v___x_4360_, 1);
v_fst_4362_ = lean_ctor_get(v_a_4361_, 0);
lean_inc(v_fst_4362_);
v_snd_4363_ = lean_ctor_get(v_a_4361_, 1);
lean_inc(v_snd_4363_);
lean_dec(v_a_4361_);
v___x_4364_ = l___private_LeanExport_Basic_0__Lean_ReducibilityHints_toRec(v_hints_4342_);
lean_dec(v_hints_4342_);
v___x_4365_ = l___private_LeanExport_Basic_0__Lean_DefinitionSafety_spelling(v_safety_4343_);
v___x_4366_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_4366_, 0, v_fst_4354_);
lean_ctor_set(v___x_4366_, 1, v_fst_4358_);
lean_ctor_set(v___x_4366_, 2, v___x_4364_);
lean_ctor_set(v___x_4366_, 3, v___x_4365_);
lean_ctor_set(v___x_4366_, 4, v_fst_4362_);
v___x_4367_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4366_, v_a_4228_, v_snd_4363_);
return v___x_4367_;
}
else
{
lean_object* v_a_4368_; lean_object* v___x_4370_; uint8_t v_isShared_4371_; uint8_t v_isSharedCheck_4375_; 
lean_dec(v_fst_4358_);
lean_dec(v_fst_4354_);
lean_dec(v_hints_4342_);
v_a_4368_ = lean_ctor_get(v___x_4360_, 0);
v_isSharedCheck_4375_ = !lean_is_exclusive(v___x_4360_);
if (v_isSharedCheck_4375_ == 0)
{
v___x_4370_ = v___x_4360_;
v_isShared_4371_ = v_isSharedCheck_4375_;
goto v_resetjp_4369_;
}
else
{
lean_inc(v_a_4368_);
lean_dec(v___x_4360_);
v___x_4370_ = lean_box(0);
v_isShared_4371_ = v_isSharedCheck_4375_;
goto v_resetjp_4369_;
}
v_resetjp_4369_:
{
lean_object* v___x_4373_; 
if (v_isShared_4371_ == 0)
{
v___x_4373_ = v___x_4370_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4374_; 
v_reuseFailAlloc_4374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4374_, 0, v_a_4368_);
v___x_4373_ = v_reuseFailAlloc_4374_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
return v___x_4373_;
}
}
}
}
else
{
lean_object* v_a_4376_; lean_object* v___x_4378_; uint8_t v_isShared_4379_; uint8_t v_isSharedCheck_4383_; 
lean_dec(v_fst_4354_);
lean_dec(v_all_4344_);
lean_dec(v_hints_4342_);
v_a_4376_ = lean_ctor_get(v___x_4356_, 0);
v_isSharedCheck_4383_ = !lean_is_exclusive(v___x_4356_);
if (v_isSharedCheck_4383_ == 0)
{
v___x_4378_ = v___x_4356_;
v_isShared_4379_ = v_isSharedCheck_4383_;
goto v_resetjp_4377_;
}
else
{
lean_inc(v_a_4376_);
lean_dec(v___x_4356_);
v___x_4378_ = lean_box(0);
v_isShared_4379_ = v_isSharedCheck_4383_;
goto v_resetjp_4377_;
}
v_resetjp_4377_:
{
lean_object* v___x_4381_; 
if (v_isShared_4379_ == 0)
{
v___x_4381_ = v___x_4378_;
goto v_reusejp_4380_;
}
else
{
lean_object* v_reuseFailAlloc_4382_; 
v_reuseFailAlloc_4382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4382_, 0, v_a_4376_);
v___x_4381_ = v_reuseFailAlloc_4382_;
goto v_reusejp_4380_;
}
v_reusejp_4380_:
{
return v___x_4381_;
}
}
}
}
else
{
lean_object* v_a_4384_; lean_object* v___x_4386_; uint8_t v_isShared_4387_; uint8_t v_isSharedCheck_4391_; 
lean_dec(v_all_4344_);
lean_dec(v_hints_4342_);
lean_dec_ref(v_value_4341_);
v_a_4384_ = lean_ctor_get(v___x_4352_, 0);
v_isSharedCheck_4391_ = !lean_is_exclusive(v___x_4352_);
if (v_isSharedCheck_4391_ == 0)
{
v___x_4386_ = v___x_4352_;
v_isShared_4387_ = v_isSharedCheck_4391_;
goto v_resetjp_4385_;
}
else
{
lean_inc(v_a_4384_);
lean_dec(v___x_4352_);
v___x_4386_ = lean_box(0);
v_isShared_4387_ = v_isSharedCheck_4391_;
goto v_resetjp_4385_;
}
v_resetjp_4385_:
{
lean_object* v___x_4389_; 
if (v_isShared_4387_ == 0)
{
v___x_4389_ = v___x_4386_;
goto v_reusejp_4388_;
}
else
{
lean_object* v_reuseFailAlloc_4390_; 
v_reuseFailAlloc_4390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4390_, 0, v_a_4384_);
v___x_4389_ = v_reuseFailAlloc_4390_;
goto v_reusejp_4388_;
}
v_reusejp_4388_:
{
return v___x_4389_;
}
}
}
}
else
{
lean_dec(v_all_4344_);
lean_dec(v_hints_4342_);
lean_dec_ref(v_value_4341_);
lean_dec_ref(v_toConstantVal_4340_);
return v___x_4349_;
}
}
else
{
lean_dec(v_all_4344_);
lean_dec(v_hints_4342_);
lean_dec_ref(v_value_4341_);
lean_dec_ref(v_toConstantVal_4340_);
return v___x_4346_;
}
}
case 2:
{
lean_object* v_val_4392_; lean_object* v_toConstantVal_4393_; lean_object* v_value_4394_; lean_object* v_all_4395_; lean_object* v___x_4397_; uint8_t v_isShared_4398_; uint8_t v_isSharedCheck_4446_; 
v_val_4392_ = lean_ctor_get(v_val_4294_, 0);
lean_inc_ref(v_val_4392_);
lean_dec_ref_known(v_val_4294_, 1);
v_toConstantVal_4393_ = lean_ctor_get(v_val_4392_, 0);
v_value_4394_ = lean_ctor_get(v_val_4392_, 1);
v_all_4395_ = lean_ctor_get(v_val_4392_, 2);
v_isSharedCheck_4446_ = !lean_is_exclusive(v_val_4392_);
if (v_isSharedCheck_4446_ == 0)
{
v___x_4397_ = v_val_4392_;
v_isShared_4398_ = v_isSharedCheck_4446_;
goto v_resetjp_4396_;
}
else
{
lean_inc(v_all_4395_);
lean_inc(v_value_4394_);
lean_inc(v_toConstantVal_4393_);
lean_dec(v_val_4392_);
v___x_4397_ = lean_box(0);
v_isShared_4398_ = v_isSharedCheck_4446_;
goto v_resetjp_4396_;
}
v_resetjp_4396_:
{
lean_object* v_type_4399_; lean_object* v___x_4400_; 
v_type_4399_ = lean_ctor_get(v_toConstantVal_4393_, 2);
lean_inc_ref(v_type_4399_);
v___x_4400_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4399_, v_a_4228_, v___x_4311_);
if (lean_obj_tag(v___x_4400_) == 0)
{
lean_object* v_a_4401_; lean_object* v_snd_4402_; lean_object* v___x_4403_; 
v_a_4401_ = lean_ctor_get(v___x_4400_, 0);
lean_inc(v_a_4401_);
lean_dec_ref_known(v___x_4400_, 1);
v_snd_4402_ = lean_ctor_get(v_a_4401_, 1);
lean_inc(v_snd_4402_);
lean_dec(v_a_4401_);
lean_inc_ref(v_value_4394_);
v___x_4403_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4394_, v_a_4228_, v_snd_4402_);
if (lean_obj_tag(v___x_4403_) == 0)
{
lean_object* v_a_4404_; lean_object* v_snd_4405_; lean_object* v___x_4406_; 
v_a_4404_ = lean_ctor_get(v___x_4403_, 0);
lean_inc(v_a_4404_);
lean_dec_ref_known(v___x_4403_, 1);
v_snd_4405_ = lean_ctor_get(v_a_4404_, 1);
lean_inc(v_snd_4405_);
lean_dec(v_a_4404_);
v___x_4406_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4393_, v_a_4228_, v_snd_4405_);
if (lean_obj_tag(v___x_4406_) == 0)
{
lean_object* v_a_4407_; lean_object* v_fst_4408_; lean_object* v_snd_4409_; lean_object* v___x_4410_; 
v_a_4407_ = lean_ctor_get(v___x_4406_, 0);
lean_inc(v_a_4407_);
lean_dec_ref_known(v___x_4406_, 1);
v_fst_4408_ = lean_ctor_get(v_a_4407_, 0);
lean_inc(v_fst_4408_);
v_snd_4409_ = lean_ctor_get(v_a_4407_, 1);
lean_inc(v_snd_4409_);
lean_dec(v_a_4407_);
v___x_4410_ = l_LeanExport_dumpExpr(v_value_4394_, v_a_4228_, v_snd_4409_);
if (lean_obj_tag(v___x_4410_) == 0)
{
lean_object* v_a_4411_; lean_object* v_fst_4412_; lean_object* v_snd_4413_; lean_object* v___x_4414_; 
v_a_4411_ = lean_ctor_get(v___x_4410_, 0);
lean_inc(v_a_4411_);
lean_dec_ref_known(v___x_4410_, 1);
v_fst_4412_ = lean_ctor_get(v_a_4411_, 0);
lean_inc(v_fst_4412_);
v_snd_4413_ = lean_ctor_get(v_a_4411_, 1);
lean_inc(v_snd_4413_);
lean_dec(v_a_4411_);
v___x_4414_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4395_, v_a_4228_, v_snd_4413_);
if (lean_obj_tag(v___x_4414_) == 0)
{
lean_object* v_a_4415_; lean_object* v_fst_4416_; lean_object* v_snd_4417_; lean_object* v___x_4419_; 
v_a_4415_ = lean_ctor_get(v___x_4414_, 0);
lean_inc(v_a_4415_);
lean_dec_ref_known(v___x_4414_, 1);
v_fst_4416_ = lean_ctor_get(v_a_4415_, 0);
lean_inc(v_fst_4416_);
v_snd_4417_ = lean_ctor_get(v_a_4415_, 1);
lean_inc(v_snd_4417_);
lean_dec(v_a_4415_);
if (v_isShared_4398_ == 0)
{
lean_ctor_set_tag(v___x_4397_, 2);
lean_ctor_set(v___x_4397_, 2, v_fst_4416_);
lean_ctor_set(v___x_4397_, 1, v_fst_4412_);
lean_ctor_set(v___x_4397_, 0, v_fst_4408_);
v___x_4419_ = v___x_4397_;
goto v_reusejp_4418_;
}
else
{
lean_object* v_reuseFailAlloc_4421_; 
v_reuseFailAlloc_4421_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4421_, 0, v_fst_4408_);
lean_ctor_set(v_reuseFailAlloc_4421_, 1, v_fst_4412_);
lean_ctor_set(v_reuseFailAlloc_4421_, 2, v_fst_4416_);
v___x_4419_ = v_reuseFailAlloc_4421_;
goto v_reusejp_4418_;
}
v_reusejp_4418_:
{
lean_object* v___x_4420_; 
v___x_4420_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4419_, v_a_4228_, v_snd_4417_);
return v___x_4420_;
}
}
else
{
lean_object* v_a_4422_; lean_object* v___x_4424_; uint8_t v_isShared_4425_; uint8_t v_isSharedCheck_4429_; 
lean_dec(v_fst_4412_);
lean_dec(v_fst_4408_);
lean_del_object(v___x_4397_);
v_a_4422_ = lean_ctor_get(v___x_4414_, 0);
v_isSharedCheck_4429_ = !lean_is_exclusive(v___x_4414_);
if (v_isSharedCheck_4429_ == 0)
{
v___x_4424_ = v___x_4414_;
v_isShared_4425_ = v_isSharedCheck_4429_;
goto v_resetjp_4423_;
}
else
{
lean_inc(v_a_4422_);
lean_dec(v___x_4414_);
v___x_4424_ = lean_box(0);
v_isShared_4425_ = v_isSharedCheck_4429_;
goto v_resetjp_4423_;
}
v_resetjp_4423_:
{
lean_object* v___x_4427_; 
if (v_isShared_4425_ == 0)
{
v___x_4427_ = v___x_4424_;
goto v_reusejp_4426_;
}
else
{
lean_object* v_reuseFailAlloc_4428_; 
v_reuseFailAlloc_4428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4428_, 0, v_a_4422_);
v___x_4427_ = v_reuseFailAlloc_4428_;
goto v_reusejp_4426_;
}
v_reusejp_4426_:
{
return v___x_4427_;
}
}
}
}
else
{
lean_object* v_a_4430_; lean_object* v___x_4432_; uint8_t v_isShared_4433_; uint8_t v_isSharedCheck_4437_; 
lean_dec(v_fst_4408_);
lean_del_object(v___x_4397_);
lean_dec(v_all_4395_);
v_a_4430_ = lean_ctor_get(v___x_4410_, 0);
v_isSharedCheck_4437_ = !lean_is_exclusive(v___x_4410_);
if (v_isSharedCheck_4437_ == 0)
{
v___x_4432_ = v___x_4410_;
v_isShared_4433_ = v_isSharedCheck_4437_;
goto v_resetjp_4431_;
}
else
{
lean_inc(v_a_4430_);
lean_dec(v___x_4410_);
v___x_4432_ = lean_box(0);
v_isShared_4433_ = v_isSharedCheck_4437_;
goto v_resetjp_4431_;
}
v_resetjp_4431_:
{
lean_object* v___x_4435_; 
if (v_isShared_4433_ == 0)
{
v___x_4435_ = v___x_4432_;
goto v_reusejp_4434_;
}
else
{
lean_object* v_reuseFailAlloc_4436_; 
v_reuseFailAlloc_4436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4436_, 0, v_a_4430_);
v___x_4435_ = v_reuseFailAlloc_4436_;
goto v_reusejp_4434_;
}
v_reusejp_4434_:
{
return v___x_4435_;
}
}
}
}
else
{
lean_object* v_a_4438_; lean_object* v___x_4440_; uint8_t v_isShared_4441_; uint8_t v_isSharedCheck_4445_; 
lean_del_object(v___x_4397_);
lean_dec(v_all_4395_);
lean_dec_ref(v_value_4394_);
v_a_4438_ = lean_ctor_get(v___x_4406_, 0);
v_isSharedCheck_4445_ = !lean_is_exclusive(v___x_4406_);
if (v_isSharedCheck_4445_ == 0)
{
v___x_4440_ = v___x_4406_;
v_isShared_4441_ = v_isSharedCheck_4445_;
goto v_resetjp_4439_;
}
else
{
lean_inc(v_a_4438_);
lean_dec(v___x_4406_);
v___x_4440_ = lean_box(0);
v_isShared_4441_ = v_isSharedCheck_4445_;
goto v_resetjp_4439_;
}
v_resetjp_4439_:
{
lean_object* v___x_4443_; 
if (v_isShared_4441_ == 0)
{
v___x_4443_ = v___x_4440_;
goto v_reusejp_4442_;
}
else
{
lean_object* v_reuseFailAlloc_4444_; 
v_reuseFailAlloc_4444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4444_, 0, v_a_4438_);
v___x_4443_ = v_reuseFailAlloc_4444_;
goto v_reusejp_4442_;
}
v_reusejp_4442_:
{
return v___x_4443_;
}
}
}
}
else
{
lean_del_object(v___x_4397_);
lean_dec(v_all_4395_);
lean_dec_ref(v_value_4394_);
lean_dec_ref(v_toConstantVal_4393_);
return v___x_4403_;
}
}
else
{
lean_del_object(v___x_4397_);
lean_dec(v_all_4395_);
lean_dec_ref(v_value_4394_);
lean_dec_ref(v_toConstantVal_4393_);
return v___x_4400_;
}
}
}
case 3:
{
lean_object* v_val_4447_; lean_object* v_toConstantVal_4448_; lean_object* v_value_4449_; uint8_t v_isUnsafe_4450_; lean_object* v_all_4451_; lean_object* v___x_4453_; uint8_t v_isShared_4454_; uint8_t v_isSharedCheck_4502_; 
v_val_4447_ = lean_ctor_get(v_val_4294_, 0);
lean_inc_ref(v_val_4447_);
lean_dec_ref_known(v_val_4294_, 1);
v_toConstantVal_4448_ = lean_ctor_get(v_val_4447_, 0);
v_value_4449_ = lean_ctor_get(v_val_4447_, 1);
v_isUnsafe_4450_ = lean_ctor_get_uint8(v_val_4447_, sizeof(void*)*3);
v_all_4451_ = lean_ctor_get(v_val_4447_, 2);
v_isSharedCheck_4502_ = !lean_is_exclusive(v_val_4447_);
if (v_isSharedCheck_4502_ == 0)
{
v___x_4453_ = v_val_4447_;
v_isShared_4454_ = v_isSharedCheck_4502_;
goto v_resetjp_4452_;
}
else
{
lean_inc(v_all_4451_);
lean_inc(v_value_4449_);
lean_inc(v_toConstantVal_4448_);
lean_dec(v_val_4447_);
v___x_4453_ = lean_box(0);
v_isShared_4454_ = v_isSharedCheck_4502_;
goto v_resetjp_4452_;
}
v_resetjp_4452_:
{
lean_object* v_type_4455_; lean_object* v___x_4456_; 
v_type_4455_ = lean_ctor_get(v_toConstantVal_4448_, 2);
lean_inc_ref(v_type_4455_);
v___x_4456_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_type_4455_, v_a_4228_, v___x_4311_);
if (lean_obj_tag(v___x_4456_) == 0)
{
lean_object* v_a_4457_; lean_object* v_snd_4458_; lean_object* v___x_4459_; 
v_a_4457_ = lean_ctor_get(v___x_4456_, 0);
lean_inc(v_a_4457_);
lean_dec_ref_known(v___x_4456_, 1);
v_snd_4458_ = lean_ctor_get(v_a_4457_, 1);
lean_inc(v_snd_4458_);
lean_dec(v_a_4457_);
lean_inc_ref(v_value_4449_);
v___x_4459_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_value_4449_, v_a_4228_, v_snd_4458_);
if (lean_obj_tag(v___x_4459_) == 0)
{
lean_object* v_a_4460_; lean_object* v_snd_4461_; lean_object* v___x_4462_; 
v_a_4460_ = lean_ctor_get(v___x_4459_, 0);
lean_inc(v_a_4460_);
lean_dec_ref_known(v___x_4459_, 1);
v_snd_4461_ = lean_ctor_get(v_a_4460_, 1);
lean_inc(v_snd_4461_);
lean_dec(v_a_4460_);
v___x_4462_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_toConstantVal_4448_, v_a_4228_, v_snd_4461_);
if (lean_obj_tag(v___x_4462_) == 0)
{
lean_object* v_a_4463_; lean_object* v_fst_4464_; lean_object* v_snd_4465_; lean_object* v___x_4466_; 
v_a_4463_ = lean_ctor_get(v___x_4462_, 0);
lean_inc(v_a_4463_);
lean_dec_ref_known(v___x_4462_, 1);
v_fst_4464_ = lean_ctor_get(v_a_4463_, 0);
lean_inc(v_fst_4464_);
v_snd_4465_ = lean_ctor_get(v_a_4463_, 1);
lean_inc(v_snd_4465_);
lean_dec(v_a_4463_);
v___x_4466_ = l_LeanExport_dumpExpr(v_value_4449_, v_a_4228_, v_snd_4465_);
if (lean_obj_tag(v___x_4466_) == 0)
{
lean_object* v_a_4467_; lean_object* v_fst_4468_; lean_object* v_snd_4469_; lean_object* v___x_4470_; 
v_a_4467_ = lean_ctor_get(v___x_4466_, 0);
lean_inc(v_a_4467_);
lean_dec_ref_known(v___x_4466_, 1);
v_fst_4468_ = lean_ctor_get(v_a_4467_, 0);
lean_inc(v_fst_4468_);
v_snd_4469_ = lean_ctor_get(v_a_4467_, 1);
lean_inc(v_snd_4469_);
lean_dec(v_a_4467_);
v___x_4470_ = l___private_LeanExport_Basic_0__LeanExport_dumpNames(v_all_4451_, v_a_4228_, v_snd_4469_);
if (lean_obj_tag(v___x_4470_) == 0)
{
lean_object* v_a_4471_; lean_object* v_fst_4472_; lean_object* v_snd_4473_; lean_object* v___x_4475_; 
v_a_4471_ = lean_ctor_get(v___x_4470_, 0);
lean_inc(v_a_4471_);
lean_dec_ref_known(v___x_4470_, 1);
v_fst_4472_ = lean_ctor_get(v_a_4471_, 0);
lean_inc(v_fst_4472_);
v_snd_4473_ = lean_ctor_get(v_a_4471_, 1);
lean_inc(v_snd_4473_);
lean_dec(v_a_4471_);
if (v_isShared_4454_ == 0)
{
lean_ctor_set_tag(v___x_4453_, 3);
lean_ctor_set(v___x_4453_, 2, v_fst_4472_);
lean_ctor_set(v___x_4453_, 1, v_fst_4468_);
lean_ctor_set(v___x_4453_, 0, v_fst_4464_);
v___x_4475_ = v___x_4453_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4477_; 
v_reuseFailAlloc_4477_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4477_, 0, v_fst_4464_);
lean_ctor_set(v_reuseFailAlloc_4477_, 1, v_fst_4468_);
lean_ctor_set(v_reuseFailAlloc_4477_, 2, v_fst_4472_);
lean_ctor_set_uint8(v_reuseFailAlloc_4477_, sizeof(void*)*3, v_isUnsafe_4450_);
v___x_4475_ = v_reuseFailAlloc_4477_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
lean_object* v___x_4476_; 
v___x_4476_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4475_, v_a_4228_, v_snd_4473_);
return v___x_4476_;
}
}
else
{
lean_object* v_a_4478_; lean_object* v___x_4480_; uint8_t v_isShared_4481_; uint8_t v_isSharedCheck_4485_; 
lean_dec(v_fst_4468_);
lean_dec(v_fst_4464_);
lean_del_object(v___x_4453_);
v_a_4478_ = lean_ctor_get(v___x_4470_, 0);
v_isSharedCheck_4485_ = !lean_is_exclusive(v___x_4470_);
if (v_isSharedCheck_4485_ == 0)
{
v___x_4480_ = v___x_4470_;
v_isShared_4481_ = v_isSharedCheck_4485_;
goto v_resetjp_4479_;
}
else
{
lean_inc(v_a_4478_);
lean_dec(v___x_4470_);
v___x_4480_ = lean_box(0);
v_isShared_4481_ = v_isSharedCheck_4485_;
goto v_resetjp_4479_;
}
v_resetjp_4479_:
{
lean_object* v___x_4483_; 
if (v_isShared_4481_ == 0)
{
v___x_4483_ = v___x_4480_;
goto v_reusejp_4482_;
}
else
{
lean_object* v_reuseFailAlloc_4484_; 
v_reuseFailAlloc_4484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4484_, 0, v_a_4478_);
v___x_4483_ = v_reuseFailAlloc_4484_;
goto v_reusejp_4482_;
}
v_reusejp_4482_:
{
return v___x_4483_;
}
}
}
}
else
{
lean_object* v_a_4486_; lean_object* v___x_4488_; uint8_t v_isShared_4489_; uint8_t v_isSharedCheck_4493_; 
lean_dec(v_fst_4464_);
lean_del_object(v___x_4453_);
lean_dec(v_all_4451_);
v_a_4486_ = lean_ctor_get(v___x_4466_, 0);
v_isSharedCheck_4493_ = !lean_is_exclusive(v___x_4466_);
if (v_isSharedCheck_4493_ == 0)
{
v___x_4488_ = v___x_4466_;
v_isShared_4489_ = v_isSharedCheck_4493_;
goto v_resetjp_4487_;
}
else
{
lean_inc(v_a_4486_);
lean_dec(v___x_4466_);
v___x_4488_ = lean_box(0);
v_isShared_4489_ = v_isSharedCheck_4493_;
goto v_resetjp_4487_;
}
v_resetjp_4487_:
{
lean_object* v___x_4491_; 
if (v_isShared_4489_ == 0)
{
v___x_4491_ = v___x_4488_;
goto v_reusejp_4490_;
}
else
{
lean_object* v_reuseFailAlloc_4492_; 
v_reuseFailAlloc_4492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4492_, 0, v_a_4486_);
v___x_4491_ = v_reuseFailAlloc_4492_;
goto v_reusejp_4490_;
}
v_reusejp_4490_:
{
return v___x_4491_;
}
}
}
}
else
{
lean_object* v_a_4494_; lean_object* v___x_4496_; uint8_t v_isShared_4497_; uint8_t v_isSharedCheck_4501_; 
lean_del_object(v___x_4453_);
lean_dec(v_all_4451_);
lean_dec_ref(v_value_4449_);
v_a_4494_ = lean_ctor_get(v___x_4462_, 0);
v_isSharedCheck_4501_ = !lean_is_exclusive(v___x_4462_);
if (v_isSharedCheck_4501_ == 0)
{
v___x_4496_ = v___x_4462_;
v_isShared_4497_ = v_isSharedCheck_4501_;
goto v_resetjp_4495_;
}
else
{
lean_inc(v_a_4494_);
lean_dec(v___x_4462_);
v___x_4496_ = lean_box(0);
v_isShared_4497_ = v_isSharedCheck_4501_;
goto v_resetjp_4495_;
}
v_resetjp_4495_:
{
lean_object* v___x_4499_; 
if (v_isShared_4497_ == 0)
{
v___x_4499_ = v___x_4496_;
goto v_reusejp_4498_;
}
else
{
lean_object* v_reuseFailAlloc_4500_; 
v_reuseFailAlloc_4500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4500_, 0, v_a_4494_);
v___x_4499_ = v_reuseFailAlloc_4500_;
goto v_reusejp_4498_;
}
v_reusejp_4498_:
{
return v___x_4499_;
}
}
}
}
else
{
lean_del_object(v___x_4453_);
lean_dec(v_all_4451_);
lean_dec_ref(v_value_4449_);
lean_dec_ref(v_toConstantVal_4448_);
return v___x_4459_;
}
}
else
{
lean_del_object(v___x_4453_);
lean_dec(v_all_4451_);
lean_dec_ref(v_value_4449_);
lean_dec_ref(v_toConstantVal_4448_);
return v___x_4456_;
}
}
}
case 4:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; 
lean_dec_ref_known(v_val_4294_, 1);
v___x_4503_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__1));
v___x_4504_ = l_LeanExport_dumpConstant(v___x_4503_, v_a_4228_, v___x_4311_);
if (lean_obj_tag(v___x_4504_) == 0)
{
lean_object* v_a_4505_; lean_object* v_snd_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; 
v_a_4505_ = lean_ctor_get(v___x_4504_, 0);
lean_inc(v_a_4505_);
lean_dec_ref_known(v___x_4504_, 1);
v_snd_4506_ = lean_ctor_get(v_a_4505_, 1);
lean_inc(v_snd_4506_);
lean_dec(v_a_4505_);
v___x_4507_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__11));
v___x_4508_ = lean_box(0);
v___x_4509_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__0));
v___x_4510_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_4305_, v___x_4507_, v___x_4509_, v_a_4228_, v_snd_4506_);
if (lean_obj_tag(v___x_4510_) == 0)
{
lean_object* v_a_4511_; lean_object* v___x_4513_; uint8_t v_isShared_4514_; uint8_t v_isSharedCheck_4537_; 
v_a_4511_ = lean_ctor_get(v___x_4510_, 0);
v_isSharedCheck_4537_ = !lean_is_exclusive(v___x_4510_);
if (v_isSharedCheck_4537_ == 0)
{
v___x_4513_ = v___x_4510_;
v_isShared_4514_ = v_isSharedCheck_4537_;
goto v_resetjp_4512_;
}
else
{
lean_inc(v_a_4511_);
lean_dec(v___x_4510_);
v___x_4513_ = lean_box(0);
v_isShared_4514_ = v_isSharedCheck_4537_;
goto v_resetjp_4512_;
}
v_resetjp_4512_:
{
lean_object* v_fst_4515_; lean_object* v_fst_4516_; lean_object* v___x_4518_; uint8_t v_isShared_4519_; uint8_t v_isSharedCheck_4535_; 
v_fst_4515_ = lean_ctor_get(v_a_4511_, 0);
lean_inc(v_fst_4515_);
v_fst_4516_ = lean_ctor_get(v_fst_4515_, 0);
v_isSharedCheck_4535_ = !lean_is_exclusive(v_fst_4515_);
if (v_isSharedCheck_4535_ == 0)
{
lean_object* v_unused_4536_; 
v_unused_4536_ = lean_ctor_get(v_fst_4515_, 1);
lean_dec(v_unused_4536_);
v___x_4518_ = v_fst_4515_;
v_isShared_4519_ = v_isSharedCheck_4535_;
goto v_resetjp_4517_;
}
else
{
lean_inc(v_fst_4516_);
lean_dec(v_fst_4515_);
v___x_4518_ = lean_box(0);
v_isShared_4519_ = v_isSharedCheck_4535_;
goto v_resetjp_4517_;
}
v_resetjp_4517_:
{
if (lean_obj_tag(v_fst_4516_) == 0)
{
lean_object* v_snd_4520_; lean_object* v___x_4522_; 
v_snd_4520_ = lean_ctor_get(v_a_4511_, 1);
lean_inc(v_snd_4520_);
lean_dec(v_a_4511_);
if (v_isShared_4519_ == 0)
{
lean_ctor_set(v___x_4518_, 1, v_snd_4520_);
lean_ctor_set(v___x_4518_, 0, v___x_4508_);
v___x_4522_ = v___x_4518_;
goto v_reusejp_4521_;
}
else
{
lean_object* v_reuseFailAlloc_4526_; 
v_reuseFailAlloc_4526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4526_, 0, v___x_4508_);
lean_ctor_set(v_reuseFailAlloc_4526_, 1, v_snd_4520_);
v___x_4522_ = v_reuseFailAlloc_4526_;
goto v_reusejp_4521_;
}
v_reusejp_4521_:
{
lean_object* v___x_4524_; 
if (v_isShared_4514_ == 0)
{
lean_ctor_set(v___x_4513_, 0, v___x_4522_);
v___x_4524_ = v___x_4513_;
goto v_reusejp_4523_;
}
else
{
lean_object* v_reuseFailAlloc_4525_; 
v_reuseFailAlloc_4525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4525_, 0, v___x_4522_);
v___x_4524_ = v_reuseFailAlloc_4525_;
goto v_reusejp_4523_;
}
v_reusejp_4523_:
{
return v___x_4524_;
}
}
}
else
{
lean_object* v_snd_4527_; lean_object* v_val_4528_; lean_object* v___x_4530_; 
v_snd_4527_ = lean_ctor_get(v_a_4511_, 1);
lean_inc(v_snd_4527_);
lean_dec(v_a_4511_);
v_val_4528_ = lean_ctor_get(v_fst_4516_, 0);
lean_inc(v_val_4528_);
lean_dec_ref_known(v_fst_4516_, 1);
if (v_isShared_4519_ == 0)
{
lean_ctor_set(v___x_4518_, 1, v_snd_4527_);
lean_ctor_set(v___x_4518_, 0, v_val_4528_);
v___x_4530_ = v___x_4518_;
goto v_reusejp_4529_;
}
else
{
lean_object* v_reuseFailAlloc_4534_; 
v_reuseFailAlloc_4534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4534_, 0, v_val_4528_);
lean_ctor_set(v_reuseFailAlloc_4534_, 1, v_snd_4527_);
v___x_4530_ = v_reuseFailAlloc_4534_;
goto v_reusejp_4529_;
}
v_reusejp_4529_:
{
lean_object* v___x_4532_; 
if (v_isShared_4514_ == 0)
{
lean_ctor_set(v___x_4513_, 0, v___x_4530_);
v___x_4532_ = v___x_4513_;
goto v_reusejp_4531_;
}
else
{
lean_object* v_reuseFailAlloc_4533_; 
v_reuseFailAlloc_4533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4533_, 0, v___x_4530_);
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
}
}
else
{
lean_object* v_a_4538_; lean_object* v___x_4540_; uint8_t v_isShared_4541_; uint8_t v_isSharedCheck_4545_; 
v_a_4538_ = lean_ctor_get(v___x_4510_, 0);
v_isSharedCheck_4545_ = !lean_is_exclusive(v___x_4510_);
if (v_isSharedCheck_4545_ == 0)
{
v___x_4540_ = v___x_4510_;
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
else
{
lean_inc(v_a_4538_);
lean_dec(v___x_4510_);
v___x_4540_ = lean_box(0);
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
v_resetjp_4539_:
{
lean_object* v___x_4543_; 
if (v_isShared_4541_ == 0)
{
v___x_4543_ = v___x_4540_;
goto v_reusejp_4542_;
}
else
{
lean_object* v_reuseFailAlloc_4544_; 
v_reuseFailAlloc_4544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4544_, 0, v_a_4538_);
v___x_4543_ = v_reuseFailAlloc_4544_;
goto v_reusejp_4542_;
}
v_reusejp_4542_:
{
return v___x_4543_;
}
}
}
}
else
{
return v___x_4504_;
}
}
case 5:
{
lean_object* v_val_4546_; lean_object* v_all_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; 
v_val_4546_ = lean_ctor_get(v_val_4294_, 0);
lean_inc_ref(v_val_4546_);
lean_dec_ref_known(v_val_4294_, 1);
v_all_4547_ = lean_ctor_get(v_val_4546_, 3);
lean_inc(v_all_4547_);
v___x_4548_ = ((lean_object*)(l_LeanExport_dumpConstant___closed__12));
v___x_4549_ = lean_obj_once(&l_LeanExport_dumpConstant___closed__14, &l_LeanExport_dumpConstant___closed__14_once, _init_l_LeanExport_dumpConstant___closed__14);
v___x_4550_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_4305_, v_val_4546_, v_all_4547_, v___x_4549_, v_a_4228_, v___x_4311_);
lean_dec(v_all_4547_);
lean_dec_ref(v_val_4546_);
if (lean_obj_tag(v___x_4550_) == 0)
{
lean_object* v_a_4551_; lean_object* v_fst_4552_; lean_object* v_snd_4553_; lean_object* v_snd_4554_; lean_object* v_fst_4555_; lean_object* v_fst_4556_; lean_object* v_snd_4557_; lean_object* v___x_4558_; size_t v_sz_4559_; size_t v___x_4560_; lean_object* v___x_4561_; 
v_a_4551_ = lean_ctor_get(v___x_4550_, 0);
lean_inc(v_a_4551_);
lean_dec_ref_known(v___x_4550_, 1);
v_fst_4552_ = lean_ctor_get(v_a_4551_, 0);
lean_inc(v_fst_4552_);
v_snd_4553_ = lean_ctor_get(v_fst_4552_, 1);
lean_inc(v_snd_4553_);
v_snd_4554_ = lean_ctor_get(v_a_4551_, 1);
lean_inc(v_snd_4554_);
lean_dec(v_a_4551_);
v_fst_4555_ = lean_ctor_get(v_fst_4552_, 0);
lean_inc(v_fst_4555_);
lean_dec(v_fst_4552_);
v_fst_4556_ = lean_ctor_get(v_snd_4553_, 0);
lean_inc(v_fst_4556_);
v_snd_4557_ = lean_ctor_get(v_snd_4553_, 1);
lean_inc(v_snd_4557_);
lean_dec(v_snd_4553_);
v___x_4558_ = lean_box(0);
v_sz_4559_ = lean_array_size(v_fst_4556_);
v___x_4560_ = ((size_t)0ULL);
v___x_4561_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_fst_4556_, v_sz_4559_, v___x_4560_, v___x_4558_, v_a_4228_, v_snd_4554_);
if (lean_obj_tag(v___x_4561_) == 0)
{
lean_object* v_a_4562_; lean_object* v_snd_4563_; lean_object* v___x_4564_; 
v_a_4562_ = lean_ctor_get(v___x_4561_, 0);
lean_inc(v_a_4562_);
lean_dec_ref_known(v___x_4561_, 1);
v_snd_4563_ = lean_ctor_get(v_a_4562_, 1);
lean_inc(v_snd_4563_);
lean_dec(v_a_4562_);
v___x_4564_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19(v___x_4305_, v___x_4548_, v_snd_4557_, v_a_4228_, v_snd_4563_);
if (lean_obj_tag(v___x_4564_) == 0)
{
lean_object* v_a_4565_; lean_object* v_fst_4566_; lean_object* v_snd_4567_; lean_object* v_a_4568_; 
v_a_4565_ = lean_ctor_get(v___x_4564_, 0);
lean_inc(v_a_4565_);
lean_dec_ref_known(v___x_4564_, 1);
v_fst_4566_ = lean_ctor_get(v_a_4565_, 0);
lean_inc(v_fst_4566_);
v_snd_4567_ = lean_ctor_get(v_a_4565_, 1);
lean_inc(v_snd_4567_);
lean_dec(v_a_4565_);
v_a_4568_ = lean_ctor_get(v_fst_4566_, 0);
lean_inc(v_a_4568_);
lean_dec(v_fst_4566_);
v___y_4236_ = v___x_4558_;
v___y_4237_ = v_fst_4556_;
v___y_4238_ = v_fst_4555_;
v_fst_4239_ = v_a_4568_;
v_snd_4240_ = v_snd_4567_;
goto v___jp_4235_;
}
else
{
lean_object* v_a_4569_; lean_object* v___x_4571_; uint8_t v_isShared_4572_; uint8_t v_isSharedCheck_4576_; 
lean_dec(v_fst_4556_);
lean_dec(v_fst_4555_);
v_a_4569_ = lean_ctor_get(v___x_4564_, 0);
v_isSharedCheck_4576_ = !lean_is_exclusive(v___x_4564_);
if (v_isSharedCheck_4576_ == 0)
{
v___x_4571_ = v___x_4564_;
v_isShared_4572_ = v_isSharedCheck_4576_;
goto v_resetjp_4570_;
}
else
{
lean_inc(v_a_4569_);
lean_dec(v___x_4564_);
v___x_4571_ = lean_box(0);
v_isShared_4572_ = v_isSharedCheck_4576_;
goto v_resetjp_4570_;
}
v_resetjp_4570_:
{
lean_object* v___x_4574_; 
if (v_isShared_4572_ == 0)
{
v___x_4574_ = v___x_4571_;
goto v_reusejp_4573_;
}
else
{
lean_object* v_reuseFailAlloc_4575_; 
v_reuseFailAlloc_4575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4575_, 0, v_a_4569_);
v___x_4574_ = v_reuseFailAlloc_4575_;
goto v_reusejp_4573_;
}
v_reusejp_4573_:
{
return v___x_4574_;
}
}
}
}
else
{
lean_dec(v_snd_4557_);
lean_dec(v_fst_4556_);
lean_dec(v_fst_4555_);
return v___x_4561_;
}
}
else
{
lean_object* v_a_4577_; lean_object* v___x_4579_; uint8_t v_isShared_4580_; uint8_t v_isSharedCheck_4584_; 
v_a_4577_ = lean_ctor_get(v___x_4550_, 0);
v_isSharedCheck_4584_ = !lean_is_exclusive(v___x_4550_);
if (v_isSharedCheck_4584_ == 0)
{
v___x_4579_ = v___x_4550_;
v_isShared_4580_ = v_isSharedCheck_4584_;
goto v_resetjp_4578_;
}
else
{
lean_inc(v_a_4577_);
lean_dec(v___x_4550_);
v___x_4579_ = lean_box(0);
v_isShared_4580_ = v_isSharedCheck_4584_;
goto v_resetjp_4578_;
}
v_resetjp_4578_:
{
lean_object* v___x_4582_; 
if (v_isShared_4580_ == 0)
{
v___x_4582_ = v___x_4579_;
goto v_reusejp_4581_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v_a_4577_);
v___x_4582_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4581_;
}
v_reusejp_4581_:
{
return v___x_4582_;
}
}
}
}
case 6:
{
lean_object* v_val_4585_; lean_object* v_induct_4586_; 
v_val_4585_ = lean_ctor_get(v_val_4294_, 0);
lean_inc_ref(v_val_4585_);
lean_dec_ref_known(v_val_4294_, 1);
v_induct_4586_ = lean_ctor_get(v_val_4585_, 1);
lean_inc(v_induct_4586_);
lean_dec_ref(v_val_4585_);
v_c_4227_ = v_induct_4586_;
v_a_4229_ = v___x_4311_;
goto _start;
}
default: 
{
lean_object* v_val_4588_; lean_object* v_all_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; 
v_val_4588_ = lean_ctor_get(v_val_4294_, 0);
lean_inc_ref(v_val_4588_);
lean_dec_ref_known(v_val_4294_, 1);
v_all_4589_ = lean_ctor_get(v_val_4588_, 1);
lean_inc(v_all_4589_);
lean_dec_ref(v_val_4588_);
v___x_4590_ = lean_box(0);
v___x_4591_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_all_4589_, v___x_4590_, v_a_4228_, v___x_4311_);
lean_dec(v_all_4589_);
if (lean_obj_tag(v___x_4591_) == 0)
{
lean_object* v_a_4592_; lean_object* v___x_4594_; uint8_t v_isShared_4595_; uint8_t v_isSharedCheck_4608_; 
v_a_4592_ = lean_ctor_get(v___x_4591_, 0);
v_isSharedCheck_4608_ = !lean_is_exclusive(v___x_4591_);
if (v_isSharedCheck_4608_ == 0)
{
v___x_4594_ = v___x_4591_;
v_isShared_4595_ = v_isSharedCheck_4608_;
goto v_resetjp_4593_;
}
else
{
lean_inc(v_a_4592_);
lean_dec(v___x_4591_);
v___x_4594_ = lean_box(0);
v_isShared_4595_ = v_isSharedCheck_4608_;
goto v_resetjp_4593_;
}
v_resetjp_4593_:
{
lean_object* v_snd_4596_; lean_object* v___x_4598_; uint8_t v_isShared_4599_; uint8_t v_isSharedCheck_4606_; 
v_snd_4596_ = lean_ctor_get(v_a_4592_, 1);
v_isSharedCheck_4606_ = !lean_is_exclusive(v_a_4592_);
if (v_isSharedCheck_4606_ == 0)
{
lean_object* v_unused_4607_; 
v_unused_4607_ = lean_ctor_get(v_a_4592_, 0);
lean_dec(v_unused_4607_);
v___x_4598_ = v_a_4592_;
v_isShared_4599_ = v_isSharedCheck_4606_;
goto v_resetjp_4597_;
}
else
{
lean_inc(v_snd_4596_);
lean_dec(v_a_4592_);
v___x_4598_ = lean_box(0);
v_isShared_4599_ = v_isSharedCheck_4606_;
goto v_resetjp_4597_;
}
v_resetjp_4597_:
{
lean_object* v___x_4601_; 
if (v_isShared_4599_ == 0)
{
lean_ctor_set(v___x_4598_, 0, v___x_4590_);
v___x_4601_ = v___x_4598_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4605_; 
v_reuseFailAlloc_4605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4605_, 0, v___x_4590_);
lean_ctor_set(v_reuseFailAlloc_4605_, 1, v_snd_4596_);
v___x_4601_ = v_reuseFailAlloc_4605_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
lean_object* v___x_4603_; 
if (v_isShared_4595_ == 0)
{
lean_ctor_set(v___x_4594_, 0, v___x_4601_);
v___x_4603_ = v___x_4594_;
goto v_reusejp_4602_;
}
else
{
lean_object* v_reuseFailAlloc_4604_; 
v_reuseFailAlloc_4604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4604_, 0, v___x_4601_);
v___x_4603_ = v_reuseFailAlloc_4604_;
goto v_reusejp_4602_;
}
v_reusejp_4602_:
{
return v___x_4603_;
}
}
}
}
}
else
{
return v___x_4591_;
}
}
}
}
}
}
else
{
lean_dec(v_val_4294_);
lean_dec(v_c_4227_);
goto v___jp_4231_;
}
}
v___jp_4617_:
{
uint8_t v_exportUnsafe_4618_; 
v_exportUnsafe_4618_ = lean_ctor_get_uint8(v_a_4229_, sizeof(void*)*6 + 1);
if (v_exportUnsafe_4618_ == 0)
{
lean_dec(v_val_4294_);
lean_dec(v_c_4227_);
goto v___jp_4231_;
}
else
{
goto v___jp_4295_;
}
}
}
else
{
uint8_t v_ignoreMissing_4621_; 
lean_dec(v___x_4293_);
v_ignoreMissing_4621_ = lean_ctor_get_uint8(v_a_4229_, sizeof(void*)*6 + 2);
if (v_ignoreMissing_4621_ == 0)
{
lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; uint8_t v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; 
v___x_4622_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_4623_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00LeanExport_dumpConstant_spec__19___closed__0));
v___x_4624_ = lean_unsigned_to_nat(257u);
v___x_4625_ = lean_unsigned_to_nat(48u);
v___x_4626_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__1));
v___x_4627_ = 1;
v___x_4628_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_4227_, v___x_4627_);
v___x_4629_ = lean_string_append(v___x_4626_, v___x_4628_);
lean_dec_ref(v___x_4628_);
v___x_4630_ = ((lean_object*)(l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___closed__2));
v___x_4631_ = lean_string_append(v___x_4629_, v___x_4630_);
v___x_4632_ = l_mkPanicMessageWithDecl(v___x_4622_, v___x_4623_, v___x_4624_, v___x_4625_, v___x_4631_);
lean_dec_ref(v___x_4631_);
v___x_4633_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_4632_, v_a_4228_, v_a_4229_);
return v___x_4633_;
}
else
{
lean_object* v___x_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; 
lean_dec(v_c_4227_);
v___x_4634_ = lean_box(0);
v___x_4635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4635_, 0, v___x_4634_);
lean_ctor_set(v___x_4635_, 1, v_a_4229_);
v___x_4636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4636_, 0, v___x_4635_);
return v___x_4636_;
}
}
v___jp_4231_:
{
lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; 
v___x_4232_ = lean_box(0);
v___x_4233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4233_, 0, v___x_4232_);
lean_ctor_set(v___x_4233_, 1, v_a_4229_);
v___x_4234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4234_, 0, v___x_4233_);
return v___x_4234_;
}
v___jp_4235_:
{
size_t v_sz_4241_; size_t v___x_4242_; lean_object* v___x_4243_; 
v_sz_4241_ = lean_array_size(v_fst_4239_);
v___x_4242_ = ((size_t)0ULL);
v___x_4243_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_fst_4239_, v_sz_4241_, v___x_4242_, v___y_4236_, v_a_4228_, v_snd_4240_);
if (lean_obj_tag(v___x_4243_) == 0)
{
lean_object* v_a_4244_; lean_object* v_snd_4245_; lean_object* v___x_4246_; 
v_a_4244_ = lean_ctor_get(v___x_4243_, 0);
lean_inc(v_a_4244_);
lean_dec_ref_known(v___x_4243_, 1);
v_snd_4245_ = lean_ctor_get(v_a_4244_, 1);
lean_inc(v_snd_4245_);
lean_dec(v_a_4244_);
v___x_4246_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_fst_4239_, v_sz_4241_, v___x_4242_, v___y_4236_, v_a_4228_, v_snd_4245_);
if (lean_obj_tag(v___x_4246_) == 0)
{
lean_object* v_a_4247_; lean_object* v_snd_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; 
v_a_4247_ = lean_ctor_get(v___x_4246_, 0);
lean_inc(v_a_4247_);
lean_dec_ref_known(v___x_4246_, 1);
v_snd_4248_ = lean_ctor_get(v_a_4247_, 1);
lean_inc(v_snd_4248_);
lean_dec(v_a_4247_);
v___x_4249_ = lean_array_to_list(v___y_4238_);
v___x_4250_ = lean_box(0);
v___x_4251_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v___x_4249_, v___x_4250_, v_a_4228_, v_snd_4248_);
if (lean_obj_tag(v___x_4251_) == 0)
{
lean_object* v_a_4252_; lean_object* v_fst_4253_; lean_object* v_snd_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; 
v_a_4252_ = lean_ctor_get(v___x_4251_, 0);
lean_inc(v_a_4252_);
lean_dec_ref_known(v___x_4251_, 1);
v_fst_4253_ = lean_ctor_get(v_a_4252_, 0);
lean_inc(v_fst_4253_);
v_snd_4254_ = lean_ctor_get(v_a_4252_, 1);
lean_inc(v_snd_4254_);
lean_dec(v_a_4252_);
v___x_4255_ = lean_array_to_list(v___y_4237_);
v___x_4256_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v___x_4255_, v___x_4250_, v_a_4228_, v_snd_4254_);
if (lean_obj_tag(v___x_4256_) == 0)
{
lean_object* v_a_4257_; lean_object* v_fst_4258_; lean_object* v_snd_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; 
v_a_4257_ = lean_ctor_get(v___x_4256_, 0);
lean_inc(v_a_4257_);
lean_dec_ref_known(v___x_4256_, 1);
v_fst_4258_ = lean_ctor_get(v_a_4257_, 0);
lean_inc(v_fst_4258_);
v_snd_4259_ = lean_ctor_get(v_a_4257_, 1);
lean_inc(v_snd_4259_);
lean_dec(v_a_4257_);
v___x_4260_ = lean_array_to_list(v_fst_4239_);
v___x_4261_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v___x_4260_, v___x_4250_, v_a_4228_, v_snd_4259_);
if (lean_obj_tag(v___x_4261_) == 0)
{
lean_object* v_a_4262_; lean_object* v_fst_4263_; lean_object* v_snd_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; 
v_a_4262_ = lean_ctor_get(v___x_4261_, 0);
lean_inc(v_a_4262_);
lean_dec_ref_known(v___x_4261_, 1);
v_fst_4263_ = lean_ctor_get(v_a_4262_, 0);
lean_inc(v_fst_4263_);
v_snd_4264_ = lean_ctor_get(v_a_4262_, 1);
lean_inc(v_snd_4264_);
lean_dec(v_a_4262_);
v___x_4265_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_4265_, 0, v_fst_4253_);
lean_ctor_set(v___x_4265_, 1, v_fst_4258_);
lean_ctor_set(v___x_4265_, 2, v_fst_4263_);
v___x_4266_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpObj(v___x_4265_, v_a_4228_, v_snd_4264_);
return v___x_4266_;
}
else
{
lean_object* v_a_4267_; lean_object* v___x_4269_; uint8_t v_isShared_4270_; uint8_t v_isSharedCheck_4274_; 
lean_dec(v_fst_4258_);
lean_dec(v_fst_4253_);
v_a_4267_ = lean_ctor_get(v___x_4261_, 0);
v_isSharedCheck_4274_ = !lean_is_exclusive(v___x_4261_);
if (v_isSharedCheck_4274_ == 0)
{
v___x_4269_ = v___x_4261_;
v_isShared_4270_ = v_isSharedCheck_4274_;
goto v_resetjp_4268_;
}
else
{
lean_inc(v_a_4267_);
lean_dec(v___x_4261_);
v___x_4269_ = lean_box(0);
v_isShared_4270_ = v_isSharedCheck_4274_;
goto v_resetjp_4268_;
}
v_resetjp_4268_:
{
lean_object* v___x_4272_; 
if (v_isShared_4270_ == 0)
{
v___x_4272_ = v___x_4269_;
goto v_reusejp_4271_;
}
else
{
lean_object* v_reuseFailAlloc_4273_; 
v_reuseFailAlloc_4273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4273_, 0, v_a_4267_);
v___x_4272_ = v_reuseFailAlloc_4273_;
goto v_reusejp_4271_;
}
v_reusejp_4271_:
{
return v___x_4272_;
}
}
}
}
else
{
lean_object* v_a_4275_; lean_object* v___x_4277_; uint8_t v_isShared_4278_; uint8_t v_isSharedCheck_4282_; 
lean_dec(v_fst_4253_);
lean_dec_ref(v_fst_4239_);
v_a_4275_ = lean_ctor_get(v___x_4256_, 0);
v_isSharedCheck_4282_ = !lean_is_exclusive(v___x_4256_);
if (v_isSharedCheck_4282_ == 0)
{
v___x_4277_ = v___x_4256_;
v_isShared_4278_ = v_isSharedCheck_4282_;
goto v_resetjp_4276_;
}
else
{
lean_inc(v_a_4275_);
lean_dec(v___x_4256_);
v___x_4277_ = lean_box(0);
v_isShared_4278_ = v_isSharedCheck_4282_;
goto v_resetjp_4276_;
}
v_resetjp_4276_:
{
lean_object* v___x_4280_; 
if (v_isShared_4278_ == 0)
{
v___x_4280_ = v___x_4277_;
goto v_reusejp_4279_;
}
else
{
lean_object* v_reuseFailAlloc_4281_; 
v_reuseFailAlloc_4281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4281_, 0, v_a_4275_);
v___x_4280_ = v_reuseFailAlloc_4281_;
goto v_reusejp_4279_;
}
v_reusejp_4279_:
{
return v___x_4280_;
}
}
}
}
else
{
lean_object* v_a_4283_; lean_object* v___x_4285_; uint8_t v_isShared_4286_; uint8_t v_isSharedCheck_4290_; 
lean_dec_ref(v_fst_4239_);
lean_dec(v___y_4237_);
v_a_4283_ = lean_ctor_get(v___x_4251_, 0);
v_isSharedCheck_4290_ = !lean_is_exclusive(v___x_4251_);
if (v_isSharedCheck_4290_ == 0)
{
v___x_4285_ = v___x_4251_;
v_isShared_4286_ = v_isSharedCheck_4290_;
goto v_resetjp_4284_;
}
else
{
lean_inc(v_a_4283_);
lean_dec(v___x_4251_);
v___x_4285_ = lean_box(0);
v_isShared_4286_ = v_isSharedCheck_4290_;
goto v_resetjp_4284_;
}
v_resetjp_4284_:
{
lean_object* v___x_4288_; 
if (v_isShared_4286_ == 0)
{
v___x_4288_ = v___x_4285_;
goto v_reusejp_4287_;
}
else
{
lean_object* v_reuseFailAlloc_4289_; 
v_reuseFailAlloc_4289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4289_, 0, v_a_4283_);
v___x_4288_ = v_reuseFailAlloc_4289_;
goto v_reusejp_4287_;
}
v_reusejp_4287_:
{
return v___x_4288_;
}
}
}
}
else
{
lean_dec_ref(v_fst_4239_);
lean_dec(v___y_4238_);
lean_dec(v___y_4237_);
return v___x_4246_;
}
}
else
{
lean_dec_ref(v_fst_4239_);
lean_dec(v___y_4238_);
lean_dec(v___y_4237_);
return v___x_4243_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(lean_object* v_as_x27_4637_, lean_object* v_b_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_){
_start:
{
if (lean_obj_tag(v_as_x27_4637_) == 0)
{
lean_object* v___x_4642_; lean_object* v___x_4643_; 
v___x_4642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4642_, 0, v_b_4638_);
lean_ctor_set(v___x_4642_, 1, v___y_4640_);
v___x_4643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4643_, 0, v___x_4642_);
return v___x_4643_;
}
else
{
lean_object* v_head_4644_; lean_object* v_tail_4645_; lean_object* v_visitedConstants_4646_; lean_object* v___x_4647_; uint8_t v___x_4648_; 
v_head_4644_ = lean_ctor_get(v_as_x27_4637_, 0);
v_tail_4645_ = lean_ctor_get(v_as_x27_4637_, 1);
v_visitedConstants_4646_ = lean_ctor_get(v___y_4640_, 3);
v___x_4647_ = lean_box(0);
v___x_4648_ = l_Lean_NameHashSet_contains(v_visitedConstants_4646_, v_head_4644_);
if (v___x_4648_ == 0)
{
lean_object* v_env_4649_; lean_object* v___x_4650_; 
v_env_4649_ = lean_ctor_get(v___y_4639_, 0);
lean_inc(v_head_4644_);
lean_inc_ref(v_env_4649_);
v___x_4650_ = l_Lean_Environment_find_x3f(v_env_4649_, v_head_4644_, v___x_4648_);
if (lean_obj_tag(v___x_4650_) == 0)
{
v_as_x27_4637_ = v_tail_4645_;
v_b_4638_ = v___x_4647_;
goto _start;
}
else
{
lean_object* v___x_4652_; 
lean_dec_ref_known(v___x_4650_, 1);
lean_inc(v_head_4644_);
v___x_4652_ = l_LeanExport_dumpConstant(v_head_4644_, v___y_4639_, v___y_4640_);
if (lean_obj_tag(v___x_4652_) == 0)
{
lean_object* v_a_4653_; lean_object* v_snd_4654_; 
v_a_4653_ = lean_ctor_get(v___x_4652_, 0);
lean_inc(v_a_4653_);
lean_dec_ref_known(v___x_4652_, 1);
v_snd_4654_ = lean_ctor_get(v_a_4653_, 1);
lean_inc(v_snd_4654_);
lean_dec(v_a_4653_);
v_as_x27_4637_ = v_tail_4645_;
v_b_4638_ = v___x_4647_;
v___y_4640_ = v_snd_4654_;
goto _start;
}
else
{
return v___x_4652_;
}
}
}
else
{
v_as_x27_4637_ = v_tail_4645_;
v_b_4638_ = v___x_4647_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(lean_object* v_names_4657_, lean_object* v_a_4658_, lean_object* v_a_4659_){
_start:
{
lean_object* v___x_4661_; lean_object* v___x_4662_; 
v___x_4661_ = lean_box(0);
v___x_4662_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_names_4657_, v___x_4661_, v_a_4658_, v_a_4659_);
if (lean_obj_tag(v___x_4662_) == 0)
{
lean_object* v_a_4663_; lean_object* v___x_4665_; uint8_t v_isShared_4666_; uint8_t v_isSharedCheck_4679_; 
v_a_4663_ = lean_ctor_get(v___x_4662_, 0);
v_isSharedCheck_4679_ = !lean_is_exclusive(v___x_4662_);
if (v_isSharedCheck_4679_ == 0)
{
v___x_4665_ = v___x_4662_;
v_isShared_4666_ = v_isSharedCheck_4679_;
goto v_resetjp_4664_;
}
else
{
lean_inc(v_a_4663_);
lean_dec(v___x_4662_);
v___x_4665_ = lean_box(0);
v_isShared_4666_ = v_isSharedCheck_4679_;
goto v_resetjp_4664_;
}
v_resetjp_4664_:
{
lean_object* v_snd_4667_; lean_object* v___x_4669_; uint8_t v_isShared_4670_; uint8_t v_isSharedCheck_4677_; 
v_snd_4667_ = lean_ctor_get(v_a_4663_, 1);
v_isSharedCheck_4677_ = !lean_is_exclusive(v_a_4663_);
if (v_isSharedCheck_4677_ == 0)
{
lean_object* v_unused_4678_; 
v_unused_4678_ = lean_ctor_get(v_a_4663_, 0);
lean_dec(v_unused_4678_);
v___x_4669_ = v_a_4663_;
v_isShared_4670_ = v_isSharedCheck_4677_;
goto v_resetjp_4668_;
}
else
{
lean_inc(v_snd_4667_);
lean_dec(v_a_4663_);
v___x_4669_ = lean_box(0);
v_isShared_4670_ = v_isSharedCheck_4677_;
goto v_resetjp_4668_;
}
v_resetjp_4668_:
{
lean_object* v___x_4672_; 
if (v_isShared_4670_ == 0)
{
lean_ctor_set(v___x_4669_, 0, v___x_4661_);
v___x_4672_ = v___x_4669_;
goto v_reusejp_4671_;
}
else
{
lean_object* v_reuseFailAlloc_4676_; 
v_reuseFailAlloc_4676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4676_, 0, v___x_4661_);
lean_ctor_set(v_reuseFailAlloc_4676_, 1, v_snd_4667_);
v___x_4672_ = v_reuseFailAlloc_4676_;
goto v_reusejp_4671_;
}
v_reusejp_4671_:
{
lean_object* v___x_4674_; 
if (v_isShared_4666_ == 0)
{
lean_ctor_set(v___x_4665_, 0, v___x_4672_);
v___x_4674_ = v___x_4665_;
goto v_reusejp_4673_;
}
else
{
lean_object* v_reuseFailAlloc_4675_; 
v_reuseFailAlloc_4675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4675_, 0, v___x_4672_);
v___x_4674_ = v_reuseFailAlloc_4675_;
goto v_reusejp_4673_;
}
v_reusejp_4673_:
{
return v___x_4674_;
}
}
}
}
}
else
{
return v___x_4662_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(lean_object* v_a_4680_, lean_object* v_a_4681_){
_start:
{
lean_object* v___x_4683_; lean_object* v___x_4684_; 
v___x_4683_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___closed__6));
v___x_4684_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v___x_4683_, v_a_4680_, v_a_4681_);
return v___x_4684_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps___boxed(lean_object* v_a_4685_, lean_object* v_a_4686_, lean_object* v_a_4687_){
_start:
{
lean_object* v_res_4688_; 
v_res_4688_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpByteArrayDeps(v_a_4685_, v_a_4686_);
lean_dec_ref(v_a_4685_);
return v_res_4688_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps___boxed(lean_object* v_names_4689_, lean_object* v_a_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_){
_start:
{
lean_object* v_res_4693_; 
v_res_4693_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps(v_names_4689_, v_a_4690_, v_a_4691_);
lean_dec_ref(v_a_4690_);
lean_dec(v_names_4689_);
return v_res_4693_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps___boxed(lean_object* v_e_4694_, lean_object* v_a_4695_, lean_object* v_a_4696_, lean_object* v_a_4697_){
_start:
{
lean_object* v_res_4698_; 
v_res_4698_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps(v_e_4694_, v_a_4695_, v_a_4696_);
lean_dec_ref(v_a_4695_);
return v_res_4698_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg___boxed(lean_object* v_as_x27_4699_, lean_object* v_b_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_){
_start:
{
lean_object* v_res_4704_; 
v_res_4704_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4699_, v_b_4700_, v___y_4701_, v___y_4702_);
lean_dec_ref(v___y_4701_);
lean_dec(v_as_x27_4699_);
return v_res_4704_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg___boxed(lean_object* v_as_x27_4705_, lean_object* v_b_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_){
_start:
{
lean_object* v_res_4710_; 
v_res_4710_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4705_, v_b_4706_, v___y_4707_, v___y_4708_);
lean_dec_ref(v___y_4707_);
lean_dec(v_as_x27_4705_);
return v_res_4710_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2___boxed(lean_object* v_x_4711_, lean_object* v_x_4712_, lean_object* v___y_4713_, lean_object* v___y_4714_, lean_object* v___y_4715_){
_start:
{
lean_object* v_res_4716_; 
v_res_4716_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__2(v_x_4711_, v_x_4712_, v___y_4713_, v___y_4714_);
lean_dec_ref(v___y_4713_);
return v_res_4716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0___boxed(lean_object* v_as_4717_, lean_object* v_sz_4718_, lean_object* v_i_4719_, lean_object* v_b_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_, lean_object* v___y_4723_){
_start:
{
size_t v_sz_boxed_4724_; size_t v_i_boxed_4725_; lean_object* v_res_4726_; 
v_sz_boxed_4724_ = lean_unbox_usize(v_sz_4718_);
lean_dec(v_sz_4718_);
v_i_boxed_4725_ = lean_unbox_usize(v_i_4719_);
lean_dec(v_i_4719_);
v_res_4726_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpDeps_spec__0(v_as_4717_, v_sz_boxed_4724_, v_i_boxed_4725_, v_b_4720_, v___y_4721_, v___y_4722_);
lean_dec_ref(v___y_4721_);
lean_dec_ref(v_as_4717_);
return v_res_4726_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps___boxed(lean_object* v_a_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_){
_start:
{
lean_object* v_res_4730_; 
v_res_4730_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpStrDeps(v_a_4727_, v_a_4728_);
lean_dec_ref(v_a_4727_);
return v_res_4730_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14___boxed(lean_object* v_as_4731_, lean_object* v_sz_4732_, lean_object* v_i_4733_, lean_object* v_b_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_){
_start:
{
size_t v_sz_boxed_4738_; size_t v_i_boxed_4739_; lean_object* v_res_4740_; 
v_sz_boxed_4738_ = lean_unbox_usize(v_sz_4732_);
lean_dec(v_sz_4732_);
v_i_boxed_4739_ = lean_unbox_usize(v_i_4733_);
lean_dec(v_i_4733_);
v_res_4740_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__14(v_as_4731_, v_sz_boxed_4738_, v_i_boxed_4739_, v_b_4734_, v___y_4735_, v___y_4736_);
lean_dec_ref(v___y_4735_);
lean_dec_ref(v_as_4731_);
return v_res_4740_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule___boxed(lean_object* v_rule_4741_, lean_object* v_a_4742_, lean_object* v_a_4743_, lean_object* v_a_4744_){
_start:
{
lean_object* v_res_4745_; 
v_res_4745_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpRecRule(v_rule_4741_, v_a_4742_, v_a_4743_);
lean_dec_ref(v_a_4742_);
return v_res_4745_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExpr___boxed(lean_object* v_e_4746_, lean_object* v_a_4747_, lean_object* v_a_4748_, lean_object* v_a_4749_){
_start:
{
lean_object* v_res_4750_; 
v_res_4750_ = l_LeanExport_dumpExpr(v_e_4746_, v_a_4747_, v_a_4748_);
lean_dec_ref(v_a_4747_);
return v_res_4750_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps___boxed(lean_object* v_a_4751_, lean_object* v_a_4752_, lean_object* v_a_4753_){
_start:
{
lean_object* v_res_4754_; 
v_res_4754_ = l___private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpNatDeps(v_a_4751_, v_a_4752_);
lean_dec_ref(v_a_4751_);
return v_res_4754_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16___boxed(lean_object* v_x_4755_, lean_object* v_x_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_){
_start:
{
lean_object* v_res_4760_; 
v_res_4760_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__16(v_x_4755_, v_x_4756_, v___y_4757_, v___y_4758_);
lean_dec_ref(v___y_4757_);
return v_res_4760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13___boxed(lean_object* v_as_4761_, lean_object* v_sz_4762_, lean_object* v_i_4763_, lean_object* v_b_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_){
_start:
{
size_t v_sz_boxed_4768_; size_t v_i_boxed_4769_; lean_object* v_res_4770_; 
v_sz_boxed_4768_ = lean_unbox_usize(v_sz_4762_);
lean_dec(v_sz_4762_);
v_i_boxed_4769_ = lean_unbox_usize(v_i_4763_);
lean_dec(v_i_4763_);
v_res_4770_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__13(v_as_4761_, v_sz_boxed_4768_, v_i_boxed_4769_, v_b_4764_, v___y_4765_, v___y_4766_);
lean_dec_ref(v___y_4765_);
lean_dec_ref(v_as_4761_);
return v_res_4770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18___boxed(lean_object* v_as_4771_, lean_object* v_sz_4772_, lean_object* v_i_4773_, lean_object* v_b_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_){
_start:
{
size_t v_sz_boxed_4778_; size_t v_i_boxed_4779_; lean_object* v_res_4780_; 
v_sz_boxed_4778_ = lean_unbox_usize(v_sz_4772_);
lean_dec(v_sz_4772_);
v_i_boxed_4779_ = lean_unbox_usize(v_i_4773_);
lean_dec(v_i_4773_);
v_res_4780_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00LeanExport_dumpConstant_spec__18(v_as_4771_, v_sz_boxed_4778_, v_i_boxed_4779_, v_b_4774_, v___y_4775_, v___y_4776_);
lean_dec_ref(v___y_4775_);
lean_dec_ref(v_as_4771_);
return v_res_4780_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV___boxed(lean_object* v_cv_4781_, lean_object* v_a_4782_, lean_object* v_a_4783_, lean_object* v_a_4784_){
_start:
{
lean_object* v_res_4785_; 
v_res_4785_ = l___private_LeanExport_Basic_0__LeanExport_dumpConstant_dumpCV(v_cv_4781_, v_a_4782_, v_a_4783_);
lean_dec_ref(v_a_4782_);
return v_res_4785_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg___boxed(lean_object* v_as_x27_4786_, lean_object* v_b_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_){
_start:
{
lean_object* v_res_4791_; 
v_res_4791_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4786_, v_b_4787_, v___y_4788_, v___y_4789_);
lean_dec_ref(v___y_4788_);
lean_dec(v_as_x27_4786_);
return v_res_4791_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15___boxed(lean_object* v_x_4792_, lean_object* v_x_4793_, lean_object* v___y_4794_, lean_object* v___y_4795_, lean_object* v___y_4796_){
_start:
{
lean_object* v_res_4797_; 
v_res_4797_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__15(v_x_4792_, v_x_4793_, v___y_4794_, v___y_4795_);
lean_dec_ref(v___y_4794_);
return v_res_4797_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17___boxed(lean_object* v_x_4798_, lean_object* v_x_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_){
_start:
{
lean_object* v_res_4803_; 
v_res_4803_ = l_List_mapM_loop___at___00LeanExport_dumpConstant_spec__17(v_x_4798_, v_x_4799_, v___y_4800_, v___y_4801_);
lean_dec_ref(v___y_4800_);
return v_res_4803_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg___boxed(lean_object* v___x_4804_, lean_object* v_as_x27_4805_, lean_object* v_b_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_){
_start:
{
uint8_t v___x_119536__boxed_4810_; lean_object* v_res_4811_; 
v___x_119536__boxed_4810_ = lean_unbox(v___x_4804_);
v_res_4811_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_119536__boxed_4810_, v_as_x27_4805_, v_b_4806_, v___y_4807_, v___y_4808_);
lean_dec_ref(v___y_4807_);
lean_dec(v_as_x27_4805_);
return v_res_4811_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg___boxed(lean_object* v___x_4812_, lean_object* v_val_4813_, lean_object* v_as_x27_4814_, lean_object* v_b_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v___y_4818_){
_start:
{
uint8_t v___x_119604__boxed_4819_; lean_object* v_res_4820_; 
v___x_119604__boxed_4819_ = lean_unbox(v___x_4812_);
v_res_4820_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_119604__boxed_4819_, v_val_4813_, v_as_x27_4814_, v_b_4815_, v___y_4816_, v___y_4817_);
lean_dec_ref(v___y_4816_);
lean_dec(v_as_x27_4814_);
lean_dec_ref(v_val_4813_);
return v_res_4820_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpExprAux___boxed(lean_object* v_e_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_){
_start:
{
lean_object* v_res_4825_; 
v_res_4825_ = l_LeanExport_dumpExprAux(v_e_4821_, v_a_4822_, v_a_4823_);
lean_dec_ref(v_a_4822_);
return v_res_4825_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpConstant___boxed(lean_object* v_c_4826_, lean_object* v_a_4827_, lean_object* v_a_4828_, lean_object* v_a_4829_){
_start:
{
lean_object* v_res_4830_; 
v_res_4830_ = l_LeanExport_dumpConstant(v_c_4826_, v_a_4827_, v_a_4828_);
lean_dec_ref(v_a_4827_);
return v_res_4830_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(uint8_t v___x_4831_, lean_object* v_as_4832_, lean_object* v_as_x27_4833_, lean_object* v_b_4834_, lean_object* v_a_4835_, lean_object* v___y_4836_, lean_object* v___y_4837_){
_start:
{
lean_object* v___x_4839_; 
v___x_4839_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___redArg(v___x_4831_, v_as_x27_4833_, v_b_4834_, v___y_4836_, v___y_4837_);
return v___x_4839_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6___boxed(lean_object* v___x_4840_, lean_object* v_as_4841_, lean_object* v_as_x27_4842_, lean_object* v_b_4843_, lean_object* v_a_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_, lean_object* v___y_4847_){
_start:
{
uint8_t v___x_122293__boxed_4848_; lean_object* v_res_4849_; 
v___x_122293__boxed_4848_ = lean_unbox(v___x_4840_);
v_res_4849_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__6(v___x_122293__boxed_4848_, v_as_4841_, v_as_x27_4842_, v_b_4843_, v_a_4844_, v___y_4845_, v___y_4846_);
lean_dec_ref(v___y_4845_);
lean_dec(v_as_x27_4842_);
lean_dec(v_as_4841_);
return v_res_4849_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(uint8_t v___y_4850_, uint8_t v___x_4851_, lean_object* v_as_4852_, lean_object* v_as_x27_4853_, lean_object* v_b_4854_, lean_object* v_a_4855_, lean_object* v___y_4856_, lean_object* v___y_4857_){
_start:
{
lean_object* v___x_4859_; 
v___x_4859_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___redArg(v___y_4850_, v___x_4851_, v_as_x27_4853_, v_b_4854_, v___y_4856_, v___y_4857_);
return v___x_4859_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8___boxed(lean_object* v___y_4860_, lean_object* v___x_4861_, lean_object* v_as_4862_, lean_object* v_as_x27_4863_, lean_object* v_b_4864_, lean_object* v_a_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_){
_start:
{
uint8_t v___y_122310__boxed_4869_; uint8_t v___x_122311__boxed_4870_; lean_object* v_res_4871_; 
v___y_122310__boxed_4869_ = lean_unbox(v___y_4860_);
v___x_122311__boxed_4870_ = lean_unbox(v___x_4861_);
v_res_4871_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__8(v___y_122310__boxed_4869_, v___x_122311__boxed_4870_, v_as_4862_, v_as_x27_4863_, v_b_4864_, v_a_4865_, v___y_4866_, v___y_4867_);
lean_dec_ref(v___y_4866_);
lean_dec(v_as_x27_4863_);
lean_dec(v_as_4862_);
return v_res_4871_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(lean_object* v_00_u03b4_4872_, lean_object* v_t_4873_, lean_object* v_k_4874_){
_start:
{
lean_object* v___x_4875_; 
v___x_4875_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___redArg(v_t_4873_, v_k_4874_);
return v___x_4875_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9___boxed(lean_object* v_00_u03b4_4876_, lean_object* v_t_4877_, lean_object* v_k_4878_){
_start:
{
lean_object* v_res_4879_; 
v_res_4879_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00LeanExport_dumpConstant_spec__9(v_00_u03b4_4876_, v_t_4877_, v_k_4878_);
lean_dec(v_k_4878_);
lean_dec(v_t_4877_);
return v_res_4879_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(uint8_t v___x_4880_, lean_object* v_val_4881_, lean_object* v_as_4882_, lean_object* v_as_x27_4883_, lean_object* v_b_4884_, lean_object* v_a_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_){
_start:
{
lean_object* v___x_4889_; 
v___x_4889_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___redArg(v___x_4880_, v_val_4881_, v_as_x27_4883_, v_b_4884_, v___y_4886_, v___y_4887_);
return v___x_4889_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11___boxed(lean_object* v___x_4890_, lean_object* v_val_4891_, lean_object* v_as_4892_, lean_object* v_as_x27_4893_, lean_object* v_b_4894_, lean_object* v_a_4895_, lean_object* v___y_4896_, lean_object* v___y_4897_, lean_object* v___y_4898_){
_start:
{
uint8_t v___x_122332__boxed_4899_; lean_object* v_res_4900_; 
v___x_122332__boxed_4899_ = lean_unbox(v___x_4890_);
v_res_4900_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__11(v___x_122332__boxed_4899_, v_val_4891_, v_as_4892_, v_as_x27_4893_, v_b_4894_, v_a_4895_, v___y_4896_, v___y_4897_);
lean_dec_ref(v___y_4896_);
lean_dec(v_as_x27_4893_);
lean_dec(v_as_4892_);
lean_dec_ref(v_val_4891_);
return v_res_4900_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(lean_object* v_as_4901_, lean_object* v_as_x27_4902_, lean_object* v_b_4903_, lean_object* v_a_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_){
_start:
{
lean_object* v___x_4908_; 
v___x_4908_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___redArg(v_as_x27_4902_, v_b_4903_, v___y_4905_, v___y_4906_);
return v___x_4908_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12___boxed(lean_object* v_as_4909_, lean_object* v_as_x27_4910_, lean_object* v_b_4911_, lean_object* v_a_4912_, lean_object* v___y_4913_, lean_object* v___y_4914_, lean_object* v___y_4915_){
_start:
{
lean_object* v_res_4916_; 
v_res_4916_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__12(v_as_4909_, v_as_x27_4910_, v_b_4911_, v_a_4912_, v___y_4913_, v___y_4914_);
lean_dec_ref(v___y_4913_);
lean_dec(v_as_x27_4910_);
lean_dec(v_as_4909_);
return v_res_4916_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(lean_object* v_as_4917_, lean_object* v_as_x27_4918_, lean_object* v_b_4919_, lean_object* v_a_4920_, lean_object* v___y_4921_, lean_object* v___y_4922_){
_start:
{
lean_object* v___x_4924_; 
v___x_4924_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___redArg(v_as_x27_4918_, v_b_4919_, v___y_4921_, v___y_4922_);
return v___x_4924_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20___boxed(lean_object* v_as_4925_, lean_object* v_as_x27_4926_, lean_object* v_b_4927_, lean_object* v_a_4928_, lean_object* v___y_4929_, lean_object* v___y_4930_, lean_object* v___y_4931_){
_start:
{
lean_object* v_res_4932_; 
v_res_4932_ = l_List_forIn_x27_loop___at___00LeanExport_dumpConstant_spec__20(v_as_4925_, v_as_x27_4926_, v_b_4927_, v_a_4928_, v___y_4929_, v___y_4930_);
lean_dec_ref(v___y_4929_);
lean_dec(v_as_x27_4926_);
lean_dec(v_as_4925_);
return v_res_4932_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(lean_object* v_as_4933_, lean_object* v_as_x27_4934_, lean_object* v_b_4935_, lean_object* v_a_4936_, lean_object* v___y_4937_, lean_object* v___y_4938_){
_start:
{
lean_object* v___x_4940_; 
v___x_4940_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___redArg(v_as_x27_4934_, v_b_4935_, v___y_4937_, v___y_4938_);
return v___x_4940_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27___boxed(lean_object* v_as_4941_, lean_object* v_as_x27_4942_, lean_object* v_b_4943_, lean_object* v_a_4944_, lean_object* v___y_4945_, lean_object* v___y_4946_, lean_object* v___y_4947_){
_start:
{
lean_object* v_res_4948_; 
v_res_4948_ = l_List_forIn_x27_loop___at___00__private_LeanExport_Basic_0__LeanExport_dumpExprAux_dumpDeps_spec__27(v_as_4941_, v_as_x27_4942_, v_b_4943_, v_a_4944_, v___y_4945_, v___y_4946_);
lean_dec_ref(v___y_4945_);
lean_dec(v_as_x27_4942_);
lean_dec(v_as_4941_);
return v_res_4948_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1(void){
_start:
{
lean_object* v___x_4950_; lean_object* v___x_4951_; 
v___x_4950_ = l_Lean_versionString;
v___x_4951_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4951_, 0, v___x_4950_);
return v___x_4951_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2(void){
_start:
{
lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; 
v___x_4952_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__1);
v___x_4953_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__0));
v___x_4954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4954_, 0, v___x_4953_);
lean_ctor_set(v___x_4954_, 1, v___x_4952_);
return v___x_4954_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4(void){
_start:
{
lean_object* v___x_4956_; lean_object* v___x_4957_; 
v___x_4956_ = l_Lean_githash;
v___x_4957_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4957_, 0, v___x_4956_);
return v___x_4957_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5(void){
_start:
{
lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4960_; 
v___x_4958_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__4);
v___x_4959_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__3));
v___x_4960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4960_, 0, v___x_4959_);
lean_ctor_set(v___x_4960_, 1, v___x_4958_);
return v___x_4960_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6(void){
_start:
{
lean_object* v___x_4961_; lean_object* v___x_4962_; lean_object* v___x_4963_; 
v___x_4961_ = lean_box(0);
v___x_4962_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__5);
v___x_4963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4963_, 0, v___x_4962_);
lean_ctor_set(v___x_4963_, 1, v___x_4961_);
return v___x_4963_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7(void){
_start:
{
lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; 
v___x_4964_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__6);
v___x_4965_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__2);
v___x_4966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4966_, 0, v___x_4965_);
lean_ctor_set(v___x_4966_, 1, v___x_4964_);
return v___x_4966_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8(void){
_start:
{
lean_object* v___x_4967_; lean_object* v_leanMeta_4968_; 
v___x_4967_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__7);
v_leanMeta_4968_ = l_Lean_Json_mkObj(v___x_4967_);
return v_leanMeta_4968_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18(void){
_start:
{
lean_object* v___x_4988_; lean_object* v_exporterMeta_4989_; 
v___x_4988_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__17));
v_exporterMeta_4989_ = l_Lean_Json_mkObj(v___x_4988_);
return v_exporterMeta_4989_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19(void){
_start:
{
lean_object* v___x_4990_; lean_object* v_formatMeta_4991_; 
v___x_4990_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__16));
v_formatMeta_4991_ = l_Lean_Json_mkObj(v___x_4990_);
return v_formatMeta_4991_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22(void){
_start:
{
lean_object* v_exporterMeta_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; 
v_exporterMeta_4994_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__18);
v___x_4995_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__21));
v___x_4996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4996_, 0, v___x_4995_);
lean_ctor_set(v___x_4996_, 1, v_exporterMeta_4994_);
return v___x_4996_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24(void){
_start:
{
lean_object* v_leanMeta_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; 
v_leanMeta_4998_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__8);
v___x_4999_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__23));
v___x_5000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5000_, 0, v___x_4999_);
lean_ctor_set(v___x_5000_, 1, v_leanMeta_4998_);
return v___x_5000_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26(void){
_start:
{
lean_object* v_formatMeta_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; 
v_formatMeta_5002_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__19);
v___x_5003_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__25));
v___x_5004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5004_, 0, v___x_5003_);
lean_ctor_set(v___x_5004_, 1, v_formatMeta_5002_);
return v___x_5004_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27(void){
_start:
{
lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; 
v___x_5005_ = lean_box(0);
v___x_5006_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__26);
v___x_5007_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5007_, 0, v___x_5006_);
lean_ctor_set(v___x_5007_, 1, v___x_5005_);
return v___x_5007_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28(void){
_start:
{
lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; 
v___x_5008_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__27);
v___x_5009_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__24);
v___x_5010_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5010_, 0, v___x_5009_);
lean_ctor_set(v___x_5010_, 1, v___x_5008_);
return v___x_5010_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29(void){
_start:
{
lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; 
v___x_5011_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__28);
v___x_5012_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__22);
v___x_5013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5013_, 0, v___x_5012_);
lean_ctor_set(v___x_5013_, 1, v___x_5011_);
return v___x_5013_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30(void){
_start:
{
lean_object* v___x_5014_; lean_object* v___x_5015_; 
v___x_5014_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__29);
v___x_5015_ = l_Lean_Json_mkObj(v___x_5014_);
return v___x_5015_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31(void){
_start:
{
lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; 
v___x_5016_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__30);
v___x_5017_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_5018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5018_, 0, v___x_5017_);
lean_ctor_set(v___x_5018_, 1, v___x_5016_);
return v___x_5018_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32(void){
_start:
{
lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; 
v___x_5019_ = lean_box(0);
v___x_5020_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__31);
v___x_5021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5021_, 0, v___x_5020_);
lean_ctor_set(v___x_5021_, 1, v___x_5019_);
return v___x_5021_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33(void){
_start:
{
lean_object* v___x_5022_; lean_object* v___x_5023_; 
v___x_5022_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__32);
v___x_5023_ = l_Lean_Json_mkObj(v___x_5022_);
return v___x_5023_;
}
}
static lean_object* _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata(void){
_start:
{
lean_object* v___x_5024_; 
v___x_5024_ = lean_obj_once(&l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33, &l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33_once, _init_l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__33);
return v___x_5024_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__0(void){
_start:
{
lean_object* v___x_5025_; lean_object* v___x_5026_; lean_object* v___x_5027_; 
v___x_5025_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_exportMetadata___closed__20));
v___x_5026_ = l___private_LeanExport_Basic_0__LeanExport_exportMetadata;
v___x_5027_ = l_Lean_Json_getObjVal_x3f(v___x_5026_, v___x_5025_);
return v___x_5027_;
}
}
static lean_object* _init_l_LeanExport_dumpMetadata___closed__2(void){
_start:
{
lean_object* v___x_5029_; lean_object* v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; 
v___x_5029_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__2));
v___x_5030_ = lean_unsigned_to_nat(63u);
v___x_5031_ = lean_unsigned_to_nat(421u);
v___x_5032_ = ((lean_object*)(l_LeanExport_dumpMetadata___closed__1));
v___x_5033_ = ((lean_object*)(l___private_LeanExport_Basic_0__LeanExport_dumpName___closed__0));
v___x_5034_ = l_mkPanicMessageWithDecl(v___x_5033_, v___x_5032_, v___x_5031_, v___x_5030_, v___x_5029_);
return v___x_5034_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata(lean_object* v_a_5035_, lean_object* v_a_5036_){
_start:
{
lean_object* v___x_5038_; 
v___x_5038_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__0, &l_LeanExport_dumpMetadata___closed__0_once, _init_l_LeanExport_dumpMetadata___closed__0);
if (lean_obj_tag(v___x_5038_) == 0)
{
lean_object* v___x_5039_; lean_object* v___x_5040_; 
v___x_5039_ = lean_obj_once(&l_LeanExport_dumpMetadata___closed__2, &l_LeanExport_dumpMetadata___closed__2_once, _init_l_LeanExport_dumpMetadata___closed__2);
v___x_5040_ = l_panic___at___00LeanExport_dumpConstant_spec__4(v___x_5039_, v_a_5035_, v_a_5036_);
return v___x_5040_;
}
else
{
lean_object* v_a_5041_; lean_object* v_out_5042_; lean_object* v___x_5043_; lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; uint8_t v___x_5050_; 
v_a_5041_ = lean_ctor_get(v___x_5038_, 0);
v_out_5042_ = lean_ctor_get(v_a_5035_, 1);
lean_inc(v_a_5041_);
v___x_5043_ = l_Lean_Json_compress(v_a_5041_);
v___x_5044_ = lean_st_ref_take(v_out_5042_);
v___x_5045_ = l_LeanExport_Scan_writeHeaderLine(v___x_5043_, v___x_5044_);
lean_dec_ref(v___x_5043_);
v___x_5046_ = lean_st_ref_put(v_out_5042_, v___x_5045_);
v___x_5047_ = lean_st_ref_get(v_out_5042_);
v___x_5048_ = lean_unsigned_to_nat(1048576u);
v___x_5049_ = lean_byte_array_size(v___x_5047_);
lean_dec(v___x_5047_);
v___x_5050_ = lean_nat_dec_le(v___x_5048_, v___x_5049_);
if (v___x_5050_ == 0)
{
lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v___x_5053_; 
v___x_5051_ = lean_box(0);
v___x_5052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5052_, 0, v___x_5051_);
lean_ctor_set(v___x_5052_, 1, v_a_5036_);
v___x_5053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5053_, 0, v___x_5052_);
return v___x_5053_;
}
else
{
lean_object* v___x_5054_; 
v___x_5054_ = l___private_LeanExport_Basic_0__LeanExport_flushOut(v_out_5042_);
if (lean_obj_tag(v___x_5054_) == 0)
{
lean_object* v_a_5055_; lean_object* v___x_5057_; uint8_t v_isShared_5058_; uint8_t v_isSharedCheck_5063_; 
v_a_5055_ = lean_ctor_get(v___x_5054_, 0);
v_isSharedCheck_5063_ = !lean_is_exclusive(v___x_5054_);
if (v_isSharedCheck_5063_ == 0)
{
v___x_5057_ = v___x_5054_;
v_isShared_5058_ = v_isSharedCheck_5063_;
goto v_resetjp_5056_;
}
else
{
lean_inc(v_a_5055_);
lean_dec(v___x_5054_);
v___x_5057_ = lean_box(0);
v_isShared_5058_ = v_isSharedCheck_5063_;
goto v_resetjp_5056_;
}
v_resetjp_5056_:
{
lean_object* v___x_5059_; lean_object* v___x_5061_; 
v___x_5059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5059_, 0, v_a_5055_);
lean_ctor_set(v___x_5059_, 1, v_a_5036_);
if (v_isShared_5058_ == 0)
{
lean_ctor_set(v___x_5057_, 0, v___x_5059_);
v___x_5061_ = v___x_5057_;
goto v_reusejp_5060_;
}
else
{
lean_object* v_reuseFailAlloc_5062_; 
v_reuseFailAlloc_5062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5062_, 0, v___x_5059_);
v___x_5061_ = v_reuseFailAlloc_5062_;
goto v_reusejp_5060_;
}
v_reusejp_5060_:
{
return v___x_5061_;
}
}
}
else
{
lean_object* v_a_5064_; lean_object* v___x_5066_; uint8_t v_isShared_5067_; uint8_t v_isSharedCheck_5071_; 
lean_dec_ref(v_a_5036_);
v_a_5064_ = lean_ctor_get(v___x_5054_, 0);
v_isSharedCheck_5071_ = !lean_is_exclusive(v___x_5054_);
if (v_isSharedCheck_5071_ == 0)
{
v___x_5066_ = v___x_5054_;
v_isShared_5067_ = v_isSharedCheck_5071_;
goto v_resetjp_5065_;
}
else
{
lean_inc(v_a_5064_);
lean_dec(v___x_5054_);
v___x_5066_ = lean_box(0);
v_isShared_5067_ = v_isSharedCheck_5071_;
goto v_resetjp_5065_;
}
v_resetjp_5065_:
{
lean_object* v___x_5069_; 
if (v_isShared_5067_ == 0)
{
v___x_5069_ = v___x_5066_;
goto v_reusejp_5068_;
}
else
{
lean_object* v_reuseFailAlloc_5070_; 
v_reuseFailAlloc_5070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5070_, 0, v_a_5064_);
v___x_5069_ = v_reuseFailAlloc_5070_;
goto v_reusejp_5068_;
}
v_reusejp_5068_:
{
return v___x_5069_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpMetadata___boxed(lean_object* v_a_5072_, lean_object* v_a_5073_, lean_object* v_a_5074_){
_start:
{
lean_object* v_res_5075_; 
v_res_5075_ = l_LeanExport_dumpMetadata(v_a_5072_, v_a_5073_);
lean_dec_ref(v_a_5072_);
return v_res_5075_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(lean_object* v_as_x27_5076_, lean_object* v_b_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_){
_start:
{
if (lean_obj_tag(v_as_x27_5076_) == 0)
{
lean_object* v___x_5081_; lean_object* v___x_5082_; 
v___x_5081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5081_, 0, v_b_5077_);
lean_ctor_set(v___x_5081_, 1, v___y_5079_);
v___x_5082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5082_, 0, v___x_5081_);
return v___x_5082_;
}
else
{
lean_object* v_head_5083_; lean_object* v_tail_5084_; lean_object* v_visitedNames_5085_; lean_object* v_visitedLevels_5086_; lean_object* v_visitedExprs_5087_; lean_object* v_visitedConstants_5088_; uint8_t v_exportMData_5089_; uint8_t v_exportUnsafe_5090_; uint8_t v_ignoreMissing_5091_; lean_object* v_recursorMap_5092_; lean_object* v___x_5094_; uint8_t v_isShared_5095_; uint8_t v_isSharedCheck_5105_; 
v_head_5083_ = lean_ctor_get(v_as_x27_5076_, 0);
v_tail_5084_ = lean_ctor_get(v_as_x27_5076_, 1);
v_visitedNames_5085_ = lean_ctor_get(v___y_5079_, 0);
v_visitedLevels_5086_ = lean_ctor_get(v___y_5079_, 1);
v_visitedExprs_5087_ = lean_ctor_get(v___y_5079_, 2);
v_visitedConstants_5088_ = lean_ctor_get(v___y_5079_, 3);
v_exportMData_5089_ = lean_ctor_get_uint8(v___y_5079_, sizeof(void*)*6);
v_exportUnsafe_5090_ = lean_ctor_get_uint8(v___y_5079_, sizeof(void*)*6 + 1);
v_ignoreMissing_5091_ = lean_ctor_get_uint8(v___y_5079_, sizeof(void*)*6 + 2);
v_recursorMap_5092_ = lean_ctor_get(v___y_5079_, 5);
v_isSharedCheck_5105_ = !lean_is_exclusive(v___y_5079_);
if (v_isSharedCheck_5105_ == 0)
{
lean_object* v_unused_5106_; 
v_unused_5106_ = lean_ctor_get(v___y_5079_, 4);
lean_dec(v_unused_5106_);
v___x_5094_ = v___y_5079_;
v_isShared_5095_ = v_isSharedCheck_5105_;
goto v_resetjp_5093_;
}
else
{
lean_inc(v_recursorMap_5092_);
lean_inc(v_visitedConstants_5088_);
lean_inc(v_visitedExprs_5087_);
lean_inc(v_visitedLevels_5086_);
lean_inc(v_visitedNames_5085_);
lean_dec(v___y_5079_);
v___x_5094_ = lean_box(0);
v_isShared_5095_ = v_isSharedCheck_5105_;
goto v_resetjp_5093_;
}
v_resetjp_5093_:
{
lean_object* v___x_5096_; lean_object* v___x_5097_; lean_object* v___x_5099_; 
v___x_5096_ = lean_box(0);
v___x_5097_ = lean_obj_once(&l_LeanExport_dumpExpr___closed__1, &l_LeanExport_dumpExpr___closed__1_once, _init_l_LeanExport_dumpExpr___closed__1);
if (v_isShared_5095_ == 0)
{
lean_ctor_set(v___x_5094_, 4, v___x_5097_);
v___x_5099_ = v___x_5094_;
goto v_reusejp_5098_;
}
else
{
lean_object* v_reuseFailAlloc_5104_; 
v_reuseFailAlloc_5104_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_5104_, 0, v_visitedNames_5085_);
lean_ctor_set(v_reuseFailAlloc_5104_, 1, v_visitedLevels_5086_);
lean_ctor_set(v_reuseFailAlloc_5104_, 2, v_visitedExprs_5087_);
lean_ctor_set(v_reuseFailAlloc_5104_, 3, v_visitedConstants_5088_);
lean_ctor_set(v_reuseFailAlloc_5104_, 4, v___x_5097_);
lean_ctor_set(v_reuseFailAlloc_5104_, 5, v_recursorMap_5092_);
lean_ctor_set_uint8(v_reuseFailAlloc_5104_, sizeof(void*)*6, v_exportMData_5089_);
lean_ctor_set_uint8(v_reuseFailAlloc_5104_, sizeof(void*)*6 + 1, v_exportUnsafe_5090_);
lean_ctor_set_uint8(v_reuseFailAlloc_5104_, sizeof(void*)*6 + 2, v_ignoreMissing_5091_);
v___x_5099_ = v_reuseFailAlloc_5104_;
goto v_reusejp_5098_;
}
v_reusejp_5098_:
{
lean_object* v___x_5100_; 
lean_inc(v_head_5083_);
v___x_5100_ = l_LeanExport_dumpConstant(v_head_5083_, v___y_5078_, v___x_5099_);
if (lean_obj_tag(v___x_5100_) == 0)
{
lean_object* v_a_5101_; lean_object* v_snd_5102_; 
v_a_5101_ = lean_ctor_get(v___x_5100_, 0);
lean_inc(v_a_5101_);
lean_dec_ref_known(v___x_5100_, 1);
v_snd_5102_ = lean_ctor_get(v_a_5101_, 1);
lean_inc(v_snd_5102_);
lean_dec(v_a_5101_);
v_as_x27_5076_ = v_tail_5084_;
v_b_5077_ = v___x_5096_;
v___y_5079_ = v_snd_5102_;
goto _start;
}
else
{
return v___x_5100_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg___boxed(lean_object* v_as_x27_5107_, lean_object* v_b_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_, lean_object* v___y_5111_){
_start:
{
lean_object* v_res_5112_; 
v_res_5112_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_5107_, v_b_5108_, v___y_5109_, v___y_5110_);
lean_dec_ref(v___y_5109_);
lean_dec(v_as_x27_5107_);
return v_res_5112_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0(lean_object* v_env_5113_, lean_object* v_cliOptions_5114_, lean_object* v___y_5115_, lean_object* v___y_5116_, lean_object* v___y_5117_){
_start:
{
lean_object* v___x_5119_; 
v___x_5119_ = l_LeanExport_initState(v_env_5113_, v_cliOptions_5114_, v___y_5116_, v___y_5117_);
if (lean_obj_tag(v___x_5119_) == 0)
{
lean_object* v_a_5120_; lean_object* v_snd_5121_; lean_object* v___x_5122_; 
v_a_5120_ = lean_ctor_get(v___x_5119_, 0);
lean_inc(v_a_5120_);
lean_dec_ref_known(v___x_5119_, 1);
v_snd_5121_ = lean_ctor_get(v_a_5120_, 1);
lean_inc(v_snd_5121_);
lean_dec(v_a_5120_);
v___x_5122_ = l_LeanExport_dumpMetadata(v___y_5116_, v_snd_5121_);
if (lean_obj_tag(v___x_5122_) == 0)
{
lean_object* v_a_5123_; lean_object* v_snd_5124_; lean_object* v___x_5125_; lean_object* v___x_5126_; 
v_a_5123_ = lean_ctor_get(v___x_5122_, 0);
lean_inc(v_a_5123_);
lean_dec_ref_known(v___x_5122_, 1);
v_snd_5124_ = lean_ctor_get(v_a_5123_, 1);
lean_inc(v_snd_5124_);
lean_dec(v_a_5123_);
v___x_5125_ = lean_box(0);
v___x_5126_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v___y_5115_, v___x_5125_, v___y_5116_, v_snd_5124_);
if (lean_obj_tag(v___x_5126_) == 0)
{
lean_object* v_a_5127_; lean_object* v___x_5129_; uint8_t v_isShared_5130_; uint8_t v_isSharedCheck_5143_; 
v_a_5127_ = lean_ctor_get(v___x_5126_, 0);
v_isSharedCheck_5143_ = !lean_is_exclusive(v___x_5126_);
if (v_isSharedCheck_5143_ == 0)
{
v___x_5129_ = v___x_5126_;
v_isShared_5130_ = v_isSharedCheck_5143_;
goto v_resetjp_5128_;
}
else
{
lean_inc(v_a_5127_);
lean_dec(v___x_5126_);
v___x_5129_ = lean_box(0);
v_isShared_5130_ = v_isSharedCheck_5143_;
goto v_resetjp_5128_;
}
v_resetjp_5128_:
{
lean_object* v_snd_5131_; lean_object* v___x_5133_; uint8_t v_isShared_5134_; uint8_t v_isSharedCheck_5141_; 
v_snd_5131_ = lean_ctor_get(v_a_5127_, 1);
v_isSharedCheck_5141_ = !lean_is_exclusive(v_a_5127_);
if (v_isSharedCheck_5141_ == 0)
{
lean_object* v_unused_5142_; 
v_unused_5142_ = lean_ctor_get(v_a_5127_, 0);
lean_dec(v_unused_5142_);
v___x_5133_ = v_a_5127_;
v_isShared_5134_ = v_isSharedCheck_5141_;
goto v_resetjp_5132_;
}
else
{
lean_inc(v_snd_5131_);
lean_dec(v_a_5127_);
v___x_5133_ = lean_box(0);
v_isShared_5134_ = v_isSharedCheck_5141_;
goto v_resetjp_5132_;
}
v_resetjp_5132_:
{
lean_object* v___x_5136_; 
if (v_isShared_5134_ == 0)
{
lean_ctor_set(v___x_5133_, 0, v___x_5125_);
v___x_5136_ = v___x_5133_;
goto v_reusejp_5135_;
}
else
{
lean_object* v_reuseFailAlloc_5140_; 
v_reuseFailAlloc_5140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5140_, 0, v___x_5125_);
lean_ctor_set(v_reuseFailAlloc_5140_, 1, v_snd_5131_);
v___x_5136_ = v_reuseFailAlloc_5140_;
goto v_reusejp_5135_;
}
v_reusejp_5135_:
{
lean_object* v___x_5138_; 
if (v_isShared_5130_ == 0)
{
lean_ctor_set(v___x_5129_, 0, v___x_5136_);
v___x_5138_ = v___x_5129_;
goto v_reusejp_5137_;
}
else
{
lean_object* v_reuseFailAlloc_5139_; 
v_reuseFailAlloc_5139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5139_, 0, v___x_5136_);
v___x_5138_ = v_reuseFailAlloc_5139_;
goto v_reusejp_5137_;
}
v_reusejp_5137_:
{
return v___x_5138_;
}
}
}
}
}
else
{
return v___x_5126_;
}
}
else
{
return v___x_5122_;
}
}
else
{
return v___x_5119_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___lam__0___boxed(lean_object* v_env_5144_, lean_object* v_cliOptions_5145_, lean_object* v___y_5146_, lean_object* v___y_5147_, lean_object* v___y_5148_, lean_object* v___y_5149_){
_start:
{
lean_object* v_res_5150_; 
v_res_5150_ = l_LeanExport_dumpEnv___lam__0(v_env_5144_, v_cliOptions_5145_, v___y_5146_, v___y_5147_, v___y_5148_);
lean_dec_ref(v___y_5147_);
lean_dec(v___y_5146_);
lean_dec(v_cliOptions_5145_);
lean_dec_ref(v_env_5144_);
return v_res_5150_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(lean_object* v_a_5151_, lean_object* v_a_5152_){
_start:
{
if (lean_obj_tag(v_a_5151_) == 0)
{
lean_object* v___x_5153_; 
v___x_5153_ = l_List_reverse___redArg(v_a_5152_);
return v___x_5153_;
}
else
{
lean_object* v_head_5154_; lean_object* v_tail_5155_; lean_object* v___x_5157_; uint8_t v_isShared_5158_; uint8_t v_isSharedCheck_5164_; 
v_head_5154_ = lean_ctor_get(v_a_5151_, 0);
v_tail_5155_ = lean_ctor_get(v_a_5151_, 1);
v_isSharedCheck_5164_ = !lean_is_exclusive(v_a_5151_);
if (v_isSharedCheck_5164_ == 0)
{
v___x_5157_ = v_a_5151_;
v_isShared_5158_ = v_isSharedCheck_5164_;
goto v_resetjp_5156_;
}
else
{
lean_inc(v_tail_5155_);
lean_inc(v_head_5154_);
lean_dec(v_a_5151_);
v___x_5157_ = lean_box(0);
v_isShared_5158_ = v_isSharedCheck_5164_;
goto v_resetjp_5156_;
}
v_resetjp_5156_:
{
lean_object* v_fst_5159_; lean_object* v___x_5161_; 
v_fst_5159_ = lean_ctor_get(v_head_5154_, 0);
lean_inc(v_fst_5159_);
lean_dec(v_head_5154_);
if (v_isShared_5158_ == 0)
{
lean_ctor_set(v___x_5157_, 1, v_a_5152_);
lean_ctor_set(v___x_5157_, 0, v_fst_5159_);
v___x_5161_ = v___x_5157_;
goto v_reusejp_5160_;
}
else
{
lean_object* v_reuseFailAlloc_5163_; 
v_reuseFailAlloc_5163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5163_, 0, v_fst_5159_);
lean_ctor_set(v_reuseFailAlloc_5163_, 1, v_a_5152_);
v___x_5161_ = v_reuseFailAlloc_5163_;
goto v_reusejp_5160_;
}
v_reusejp_5160_:
{
v_a_5151_ = v_tail_5155_;
v_a_5152_ = v___x_5161_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv(lean_object* v_env_5165_, lean_object* v_constants_x3f_5166_, lean_object* v_cliOptions_5167_){
_start:
{
lean_object* v___y_5170_; 
if (lean_obj_tag(v_constants_x3f_5166_) == 0)
{
lean_object* v___x_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; 
v___x_5173_ = l_Lean_Environment_constants(v_env_5165_);
v___x_5174_ = l_Lean_ConstMap_toList(v___x_5173_);
v___x_5175_ = lean_box(0);
v___x_5176_ = l_List_mapTR_loop___at___00LeanExport_dumpEnv_spec__1(v___x_5174_, v___x_5175_);
v___y_5170_ = v___x_5176_;
goto v___jp_5169_;
}
else
{
lean_object* v_val_5177_; 
v_val_5177_ = lean_ctor_get(v_constants_x3f_5166_, 0);
lean_inc(v_val_5177_);
lean_dec_ref_known(v_constants_x3f_5166_, 1);
v___y_5170_ = v_val_5177_;
goto v___jp_5169_;
}
v___jp_5169_:
{
lean_object* v___f_5171_; lean_object* v___x_5172_; 
lean_inc_ref(v_env_5165_);
v___f_5171_ = lean_alloc_closure((void*)(l_LeanExport_dumpEnv___lam__0___boxed), 6, 3);
lean_closure_set(v___f_5171_, 0, v_env_5165_);
lean_closure_set(v___f_5171_, 1, v_cliOptions_5167_);
lean_closure_set(v___f_5171_, 2, v___y_5170_);
v___x_5172_ = l_LeanExport_M_run___redArg(v_env_5165_, v___f_5171_);
return v___x_5172_;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_dumpEnv___boxed(lean_object* v_env_5178_, lean_object* v_constants_x3f_5179_, lean_object* v_cliOptions_5180_, lean_object* v_a_5181_){
_start:
{
lean_object* v_res_5182_; 
v_res_5182_ = l_LeanExport_dumpEnv(v_env_5178_, v_constants_x3f_5179_, v_cliOptions_5180_);
return v_res_5182_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(lean_object* v_as_5183_, lean_object* v_as_x27_5184_, lean_object* v_b_5185_, lean_object* v_a_5186_, lean_object* v___y_5187_, lean_object* v___y_5188_){
_start:
{
lean_object* v___x_5190_; 
v___x_5190_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___redArg(v_as_x27_5184_, v_b_5185_, v___y_5187_, v___y_5188_);
return v___x_5190_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0___boxed(lean_object* v_as_5191_, lean_object* v_as_x27_5192_, lean_object* v_b_5193_, lean_object* v_a_5194_, lean_object* v___y_5195_, lean_object* v___y_5196_, lean_object* v___y_5197_){
_start:
{
lean_object* v_res_5198_; 
v_res_5198_ = l_List_forIn_x27_loop___at___00LeanExport_dumpEnv_spec__0(v_as_5191_, v_as_x27_5192_, v_b_5193_, v_a_5194_, v___y_5195_, v___y_5196_);
lean_dec_ref(v___y_5195_);
lean_dec(v_as_x27_5192_);
lean_dec(v_as_5191_);
return v_res_5198_;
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
