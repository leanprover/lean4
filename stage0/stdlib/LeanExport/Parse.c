// Lean compiler output
// Module: LeanExport.Parse
// Imports: public import Std.Data.HashMap public import Lean.Declaration import LeanExport.Scan.Scanner import Init.System.IO import Init.Data.ToString.Macro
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
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_LeanExport_Scan_ScanErr_render(lean_object*);
lean_object* l_Lean_Level_imax___override(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Level_max___override(lean_object*, lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_ByteArray_empty;
size_t lean_sarray_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_LeanExport_Scan_scanLineFwd(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lit___override(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
uint8_t l_LeanExport_Scan_newlineFrom(lean_object*, size_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
uint8_t l_ByteArray_isEmpty(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_LeanExport_instInhabitedExportedEnv_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_instInhabitedExportedEnv_default___closed__0;
static lean_once_cell_t l_LeanExport_instInhabitedExportedEnv_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_instInhabitedExportedEnv_default___closed__1;
static const lean_array_object l_LeanExport_instInhabitedExportedEnv_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_LeanExport_instInhabitedExportedEnv_default___closed__2 = (const lean_object*)&l_LeanExport_instInhabitedExportedEnv_default___closed__2_value;
static lean_once_cell_t l_LeanExport_instInhabitedExportedEnv_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_instInhabitedExportedEnv_default___closed__3;
LEAN_EXPORT lean_object* l_LeanExport_instInhabitedExportedEnv_default;
LEAN_EXPORT lean_object* l_LeanExport_instInhabitedExportedEnv;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "line "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__1_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_fail(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Name not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Name index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = " out of order, expected "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Level not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Level index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Expr not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Expr index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0_value;
static const lean_closure_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Duplicate declaration: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNames___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(uint8_t);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unsafe"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "safe"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "partial"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Unknown safety parameter: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__4_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ctor"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__5 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__5_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__6 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__6_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ind"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__7 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__7_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unknown quot kind: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__8 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "the `meta` header may only be the first line"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "the first line must be the `meta` header"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_feed(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(1048576ULL)}};
LEAN_EXPORT const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_LeanExport_parseStream___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_LeanExport_parseStream___closed__0 = (const lean_object*)&l_LeanExport_parseStream___closed__0_value;
static const lean_array_object l_LeanExport_parseStream___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_LeanExport_parseStream___closed__1 = (const lean_object*)&l_LeanExport_parseStream___closed__1_value;
static const lean_array_object l_LeanExport_parseStream___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_LeanExport_parseStream___closed__2 = (const lean_object*)&l_LeanExport_parseStream___closed__2_value;
static lean_once_cell_t l_LeanExport_parseStream___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_parseStream___closed__3;
LEAN_EXPORT struct lean_results_1 l_LeanExport_parseStream(lean_object*);
LEAN_EXPORT lean_object* l_LeanExport_parseStream___boxed(lean_object*, lean_object*);
static lean_object* _init_l_LeanExport_instInhabitedExportedEnv_default___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_LeanExport_instInhabitedExportedEnv_default___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_LeanExport_instInhabitedExportedEnv_default___closed__0, &l_LeanExport_instInhabitedExportedEnv_default___closed__0_once, _init_l_LeanExport_instInhabitedExportedEnv_default___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_LeanExport_instInhabitedExportedEnv_default___closed__3(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = ((lean_object*)(l_LeanExport_instInhabitedExportedEnv_default___closed__2));
v___x_10_ = lean_obj_once(&l_LeanExport_instInhabitedExportedEnv_default___closed__1, &l_LeanExport_instInhabitedExportedEnv_default___closed__1_once, _init_l_LeanExport_instInhabitedExportedEnv_default___closed__1);
v___x_11_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
lean_ctor_set(v___x_11_, 1, v___x_9_);
return v___x_11_;
}
}
static lean_object* _init_l_LeanExport_instInhabitedExportedEnv_default(void){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = lean_obj_once(&l_LeanExport_instInhabitedExportedEnv_default___closed__3, &l_LeanExport_instInhabitedExportedEnv_default___closed__3_once, _init_l_LeanExport_instInhabitedExportedEnv_default___closed__3);
return v___x_12_;
}
}
static lean_object* _init_l_LeanExport_instInhabitedExportedEnv(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = l_LeanExport_instInhabitedExportedEnv_default;
return v___x_13_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(lean_object* v_msg_16_, lean_object* v_a_17_){
_start:
{
lean_object* v_lineNo_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; uint8_t v_tag_27_; 
v_lineNo_19_ = lean_ctor_get(v_a_17_, 5);
v___x_20_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__0));
v___x_21_ = l_Nat_reprFast(v_lineNo_19_);
v___x_22_ = lean_string_append(v___x_20_, v___x_21_);
lean_dec_ref(v___x_21_);
v___x_23_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___closed__1));
v___x_24_ = lean_string_append(v___x_22_, v___x_23_);
v___x_25_ = lean_string_append(v___x_24_, v_msg_16_);
v___x_26_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
v_tag_27_ = 1;
struct lean_results_1 _res = {v___x_26_, v_tag_27_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___boxed(lean_object* v_msg_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v_msg_28_, v_a_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
lean_dec_ref(v_a_29_);
lean_dec_ref(v_msg_28_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_fail(lean_object* v_00_u03b1_32_, lean_object* v_msg_33_, lean_object* v_a_34_){
_start:
{
return l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v_msg_33_, v_a_34_);
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___boxed(lean_object* v_00_u03b1_38_, lean_object* v_msg_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail(v_00_u03b1_38_, v_msg_39_, v_a_40_);
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
lean_dec_ref(v_a_40_);
lean_dec_ref(v_msg_39_);
return v_res_42_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getName(lean_object* v_nidx_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_names_47_; lean_object* v___x_48_; uint8_t v___x_49_; 
v_names_47_ = lean_ctor_get(v_a_45_, 0);
v___x_48_ = lean_array_get_size(v_names_47_);
v___x_49_ = lean_nat_dec_lt(v_nidx_44_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___y_53_; uint8_t v___y_54_; 
v___x_50_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_51_ = l_Nat_reprFast(v_nidx_44_);
v___x_52_ = lean_string_append(v___x_50_, v___x_51_);
lean_dec_ref(v___x_51_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_52_, v_a_45_);
v___y_53_ = _res.v0;
v___y_54_ = _res.v1;
}
lean_dec_ref(v_a_45_);
lean_dec_ref(v___x_52_);
struct lean_results_1 _res = {v___y_53_, v___y_54_};
return _res;
}
else
{
lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v_tag_57_; 
v___x_55_ = lean_array_fget(v_names_47_, v_nidx_44_);
v___x_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v_a_45_);
v_tag_57_ = 0;
struct lean_results_1 _res = {v___x_56_, v_tag_57_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___boxed(lean_object* v_nidx_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getName(v_nidx_58_, v_a_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v_nidx_58_);
return v_res_61_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addName(lean_object* v_nidx_64_, lean_object* v_n_65_, lean_object* v_a_66_){
_start:
{
lean_object* v_names_69_; lean_object* v_levels_70_; lean_object* v_exprs_71_; lean_object* v_constMap_72_; lean_object* v_constOrder_73_; lean_object* v_lineNo_74_; lean_object* v_names_80_; lean_object* v_levels_81_; lean_object* v_exprs_82_; lean_object* v_constMap_83_; lean_object* v_constOrder_84_; lean_object* v_lineNo_85_; lean_object* v___x_86_; uint8_t v___x_87_; 
v_names_80_ = lean_ctor_get(v_a_66_, 0);
v_levels_81_ = lean_ctor_get(v_a_66_, 1);
v_exprs_82_ = lean_ctor_get(v_a_66_, 2);
v_constMap_83_ = lean_ctor_get(v_a_66_, 3);
v_constOrder_84_ = lean_ctor_get(v_a_66_, 4);
v_lineNo_85_ = lean_ctor_get(v_a_66_, 5);
v___x_86_ = lean_array_get_size(v_names_80_);
v___x_87_ = lean_nat_dec_eq(v_nidx_64_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___y_95_; uint8_t v___y_96_; 
lean_dec(v_n_65_);
v___x_88_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_89_ = l_Nat_reprFast(v_nidx_64_);
v___x_90_ = lean_string_append(v___x_88_, v___x_89_);
lean_dec_ref(v___x_89_);
v___x_91_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_92_ = lean_string_append(v___x_90_, v___x_91_);
v___x_93_ = l_Nat_reprFast(v___x_86_);
v___x_94_ = lean_string_append(v___x_92_, v___x_93_);
lean_dec_ref(v___x_93_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_94_, v_a_66_);
v___y_95_ = _res.v0;
v___y_96_ = _res.v1;
}
lean_dec_ref(v_a_66_);
lean_dec_ref(v___x_94_);
struct lean_results_1 _res = {v___y_95_, v___y_96_};
return _res;
}
else
{
lean_inc(v_lineNo_85_);
lean_inc_ref(v_constOrder_84_);
lean_inc_ref(v_constMap_83_);
lean_inc_ref(v_exprs_82_);
lean_inc_ref(v_levels_81_);
lean_inc_ref(v_names_80_);
lean_dec_ref(v_a_66_);
v_names_69_ = v_names_80_;
v_levels_70_ = v_levels_81_;
v_exprs_71_ = v_exprs_82_;
v_constMap_72_ = v_constMap_83_;
v_constOrder_73_ = v_constOrder_84_;
v_lineNo_74_ = v_lineNo_85_;
goto v___jp_68_;
}
v___jp_68_:
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
v___x_75_ = lean_box(0);
v___x_76_ = lean_array_push(v_names_69_, v_n_65_);
v___x_77_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v_levels_70_);
lean_ctor_set(v___x_77_, 2, v_exprs_71_);
lean_ctor_set(v___x_77_, 3, v_constMap_72_);
lean_ctor_set(v___x_77_, 4, v_constOrder_73_);
lean_ctor_set(v___x_77_, 5, v_lineNo_74_);
v___x_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_75_);
lean_ctor_set(v___x_78_, 1, v___x_77_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___boxed(lean_object* v_nidx_97_, lean_object* v_n_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addName(v_nidx_97_, v_n_98_, v_a_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v_nidx_97_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(lean_object* v_uidx_103_, lean_object* v_a_104_){
_start:
{
lean_object* v_levels_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
v_levels_106_ = lean_ctor_get(v_a_104_, 1);
v___x_107_ = lean_array_get_size(v_levels_106_);
v___x_108_ = lean_nat_dec_lt(v_uidx_103_, v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
v___x_109_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_110_ = l_Nat_reprFast(v_uidx_103_);
v___x_111_ = lean_string_append(v___x_109_, v___x_110_);
lean_dec_ref(v___x_110_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_111_, v_a_104_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
lean_dec_ref(v_a_104_);
lean_dec_ref(v___x_111_);
struct lean_results_1 _res = {v___y_112_, v___y_113_};
return _res;
}
else
{
lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v_tag_116_; 
v___x_114_ = lean_array_fget(v_levels_106_, v_uidx_103_);
v___x_115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v_a_104_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___x_115_, v_tag_116_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___boxed(lean_object* v_uidx_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(v_uidx_117_, v_a_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v_uidx_117_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(lean_object* v_uidx_122_, lean_object* v_l_123_, lean_object* v_a_124_){
_start:
{
lean_object* v_names_127_; lean_object* v_levels_128_; lean_object* v_exprs_129_; lean_object* v_constMap_130_; lean_object* v_constOrder_131_; lean_object* v_lineNo_132_; lean_object* v_names_138_; lean_object* v_levels_139_; lean_object* v_exprs_140_; lean_object* v_constMap_141_; lean_object* v_constOrder_142_; lean_object* v_lineNo_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v_names_138_ = lean_ctor_get(v_a_124_, 0);
v_levels_139_ = lean_ctor_get(v_a_124_, 1);
v_exprs_140_ = lean_ctor_get(v_a_124_, 2);
v_constMap_141_ = lean_ctor_get(v_a_124_, 3);
v_constOrder_142_ = lean_ctor_get(v_a_124_, 4);
v_lineNo_143_ = lean_ctor_get(v_a_124_, 5);
v___x_144_ = lean_array_get_size(v_levels_139_);
v___x_145_ = lean_nat_dec_eq(v_uidx_122_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___y_153_; uint8_t v___y_154_; 
lean_dec(v_l_123_);
v___x_146_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_147_ = l_Nat_reprFast(v_uidx_122_);
v___x_148_ = lean_string_append(v___x_146_, v___x_147_);
lean_dec_ref(v___x_147_);
v___x_149_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_150_ = lean_string_append(v___x_148_, v___x_149_);
v___x_151_ = l_Nat_reprFast(v___x_144_);
v___x_152_ = lean_string_append(v___x_150_, v___x_151_);
lean_dec_ref(v___x_151_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_152_, v_a_124_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
lean_dec_ref(v_a_124_);
lean_dec_ref(v___x_152_);
struct lean_results_1 _res = {v___y_153_, v___y_154_};
return _res;
}
else
{
lean_inc(v_lineNo_143_);
lean_inc_ref(v_constOrder_142_);
lean_inc_ref(v_constMap_141_);
lean_inc_ref(v_exprs_140_);
lean_inc_ref(v_levels_139_);
lean_inc_ref(v_names_138_);
lean_dec_ref(v_a_124_);
v_names_127_ = v_names_138_;
v_levels_128_ = v_levels_139_;
v_exprs_129_ = v_exprs_140_;
v_constMap_130_ = v_constMap_141_;
v_constOrder_131_ = v_constOrder_142_;
v_lineNo_132_ = v_lineNo_143_;
goto v___jp_126_;
}
v___jp_126_:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v_tag_137_; 
v___x_133_ = lean_box(0);
v___x_134_ = lean_array_push(v_levels_128_, v_l_123_);
v___x_135_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_135_, 0, v_names_127_);
lean_ctor_set(v___x_135_, 1, v___x_134_);
lean_ctor_set(v___x_135_, 2, v_exprs_129_);
lean_ctor_set(v___x_135_, 3, v_constMap_130_);
lean_ctor_set(v___x_135_, 4, v_constOrder_131_);
lean_ctor_set(v___x_135_, 5, v_lineNo_132_);
v___x_136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_133_);
lean_ctor_set(v___x_136_, 1, v___x_135_);
v_tag_137_ = 0;
struct lean_results_1 _res = {v___x_136_, v_tag_137_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___boxed(lean_object* v_uidx_155_, lean_object* v_l_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(v_uidx_155_, v_l_156_, v_a_157_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v_uidx_155_);
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(lean_object* v_eidx_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_exprs_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v_exprs_164_ = lean_ctor_get(v_a_162_, 2);
v___x_165_ = lean_array_get_size(v_exprs_164_);
v___x_166_ = lean_nat_dec_lt(v_eidx_161_, v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___y_170_; uint8_t v___y_171_; 
v___x_167_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_168_ = l_Nat_reprFast(v_eidx_161_);
v___x_169_ = lean_string_append(v___x_167_, v___x_168_);
lean_dec_ref(v___x_168_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_169_, v_a_162_);
v___y_170_ = _res.v0;
v___y_171_ = _res.v1;
}
lean_dec_ref(v_a_162_);
lean_dec_ref(v___x_169_);
struct lean_results_1 _res = {v___y_170_, v___y_171_};
return _res;
}
else
{
lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v_tag_174_; 
v___x_172_ = lean_array_fget(v_exprs_164_, v_eidx_161_);
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v_a_162_);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___boxed(lean_object* v_eidx_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(v_eidx_175_, v_a_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v_eidx_175_);
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(lean_object* v_eidx_180_, lean_object* v_e_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_names_185_; lean_object* v_levels_186_; lean_object* v_exprs_187_; lean_object* v_constMap_188_; lean_object* v_constOrder_189_; lean_object* v_lineNo_190_; lean_object* v_names_196_; lean_object* v_levels_197_; lean_object* v_exprs_198_; lean_object* v_constMap_199_; lean_object* v_constOrder_200_; lean_object* v_lineNo_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
v_names_196_ = lean_ctor_get(v_a_182_, 0);
v_levels_197_ = lean_ctor_get(v_a_182_, 1);
v_exprs_198_ = lean_ctor_get(v_a_182_, 2);
v_constMap_199_ = lean_ctor_get(v_a_182_, 3);
v_constOrder_200_ = lean_ctor_get(v_a_182_, 4);
v_lineNo_201_ = lean_ctor_get(v_a_182_, 5);
v___x_202_ = lean_array_get_size(v_exprs_198_);
v___x_203_ = lean_nat_dec_eq(v_eidx_180_, v___x_202_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___y_211_; uint8_t v___y_212_; 
lean_dec_ref(v_e_181_);
v___x_204_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_205_ = l_Nat_reprFast(v_eidx_180_);
v___x_206_ = lean_string_append(v___x_204_, v___x_205_);
lean_dec_ref(v___x_205_);
v___x_207_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_208_ = lean_string_append(v___x_206_, v___x_207_);
v___x_209_ = l_Nat_reprFast(v___x_202_);
v___x_210_ = lean_string_append(v___x_208_, v___x_209_);
lean_dec_ref(v___x_209_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_210_, v_a_182_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
lean_dec_ref(v_a_182_);
lean_dec_ref(v___x_210_);
struct lean_results_1 _res = {v___y_211_, v___y_212_};
return _res;
}
else
{
lean_inc(v_lineNo_201_);
lean_inc_ref(v_constOrder_200_);
lean_inc_ref(v_constMap_199_);
lean_inc_ref(v_exprs_198_);
lean_inc_ref(v_levels_197_);
lean_inc_ref(v_names_196_);
lean_dec_ref(v_a_182_);
v_names_185_ = v_names_196_;
v_levels_186_ = v_levels_197_;
v_exprs_187_ = v_exprs_198_;
v_constMap_188_ = v_constMap_199_;
v_constOrder_189_ = v_constOrder_200_;
v_lineNo_190_ = v_lineNo_201_;
goto v___jp_184_;
}
v___jp_184_:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; uint8_t v_tag_195_; 
v___x_191_ = lean_box(0);
v___x_192_ = lean_array_push(v_exprs_187_, v_e_181_);
v___x_193_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_193_, 0, v_names_185_);
lean_ctor_set(v___x_193_, 1, v_levels_186_);
lean_ctor_set(v___x_193_, 2, v___x_192_);
lean_ctor_set(v___x_193_, 3, v_constMap_188_);
lean_ctor_set(v___x_193_, 4, v_constOrder_189_);
lean_ctor_set(v___x_193_, 5, v_lineNo_190_);
v___x_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_191_);
lean_ctor_set(v___x_194_, 1, v___x_193_);
v_tag_195_ = 0;
struct lean_results_1 _res = {v___x_194_, v_tag_195_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___boxed(lean_object* v_eidx_213_, lean_object* v_e_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_res_217_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(v_eidx_213_, v_e_214_, v_a_215_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
lean_dec(v_eidx_213_);
return v_res_217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(lean_object* v_name_221_, lean_object* v_d_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_names_225_; lean_object* v_levels_226_; lean_object* v_exprs_227_; lean_object* v_constMap_228_; lean_object* v_constOrder_229_; lean_object* v_lineNo_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v_names_234_; lean_object* v_levels_235_; lean_object* v_exprs_236_; lean_object* v_constMap_237_; lean_object* v_constOrder_238_; lean_object* v_lineNo_239_; uint8_t v___x_246_; 
v_names_225_ = lean_ctor_get(v_a_223_, 0);
v_levels_226_ = lean_ctor_get(v_a_223_, 1);
v_exprs_227_ = lean_ctor_get(v_a_223_, 2);
v_constMap_228_ = lean_ctor_get(v_a_223_, 3);
v_constOrder_229_ = lean_ctor_get(v_a_223_, 4);
v_lineNo_230_ = lean_ctor_get(v_a_223_, 5);
v___x_231_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0));
v___x_232_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1));
lean_inc(v_name_221_);
v___x_246_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_231_, v___x_232_, v_constMap_228_, v_name_221_);
if (v___x_246_ == 0)
{
lean_inc(v_lineNo_230_);
lean_inc_ref(v_constOrder_229_);
lean_inc_ref(v_constMap_228_);
lean_inc_ref(v_exprs_227_);
lean_inc_ref(v_levels_226_);
lean_inc_ref(v_names_225_);
lean_dec_ref(v_a_223_);
v_names_234_ = v_names_225_;
v_levels_235_ = v_levels_226_;
v_exprs_236_ = v_exprs_227_;
v_constMap_237_ = v_constMap_228_;
v_constOrder_238_ = v_constOrder_229_;
v_lineNo_239_ = v_lineNo_230_;
goto v___jp_233_;
}
else
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___y_250_; uint8_t v___y_251_; 
lean_dec_ref(v_d_222_);
v___x_247_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_248_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_221_, v___x_246_);
v___x_249_ = lean_string_append(v___x_247_, v___x_248_);
lean_dec_ref(v___x_248_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_249_, v_a_223_);
v___y_250_ = _res.v0;
v___y_251_ = _res.v1;
}
lean_dec_ref(v_a_223_);
lean_dec_ref(v___x_249_);
struct lean_results_1 _res = {v___y_250_, v___y_251_};
return _res;
}
v___jp_233_:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v_tag_245_; 
v___x_240_ = lean_box(0);
lean_inc(v_name_221_);
v___x_241_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_231_, v___x_232_, v_constMap_237_, v_name_221_, v_d_222_);
v___x_242_ = lean_array_push(v_constOrder_238_, v_name_221_);
v___x_243_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_243_, 0, v_names_234_);
lean_ctor_set(v___x_243_, 1, v_levels_235_);
lean_ctor_set(v___x_243_, 2, v_exprs_236_);
lean_ctor_set(v___x_243_, 3, v___x_241_);
lean_ctor_set(v___x_243_, 4, v___x_242_);
lean_ctor_set(v___x_243_, 5, v_lineNo_239_);
v___x_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_244_, 0, v___x_240_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
v_tag_245_ = 0;
struct lean_results_1 _res = {v___x_244_, v_tag_245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___boxed(lean_object* v_name_252_, lean_object* v_d_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(v_name_252_, v_d_253_, v_a_254_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
return v_res_256_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(lean_object* v_x_257_, lean_object* v_x_258_, lean_object* v___y_259_){
_start:
{
if (!lean_is_scalar(v_x_257_))
{
lean_object* v_head_264_; lean_object* v_tail_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_287_; 
v_head_264_ = lean_ctor_get(v_x_257_, 0);
v_tail_265_ = lean_ctor_get(v_x_257_, 1);
v_isSharedCheck_287_ = !lean_is_exclusive(v_x_257_);
if (v_isSharedCheck_287_ == 0)
{
v___x_267_ = v_x_257_;
v_isShared_268_ = v_isSharedCheck_287_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_tail_265_);
lean_inc(v_head_264_);
lean_dec(v_x_257_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_287_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v_fst_270_; lean_object* v_snd_271_; lean_object* v_names_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v_names_277_ = lean_ctor_get(v___y_259_, 0);
v___x_278_ = lean_array_get_size(v_names_277_);
v___x_279_ = lean_nat_dec_lt(v_head_264_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___y_283_; uint8_t v___y_284_; uint8_t v_tag_285_; 
lean_del_object(v___x_267_);
lean_dec(v_tail_265_);
lean_dec(v_x_258_);
v___x_280_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_281_ = l_Nat_reprFast(v_head_264_);
lean_dec(v_head_264_);
v___x_282_ = lean_string_append(v___x_280_, v___x_281_);
lean_dec_ref(v___x_281_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_282_, v___y_259_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
lean_dec_ref(v___y_259_);
lean_dec_ref(v___x_282_);
v_tag_285_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_285_};
return _res;
}
else
{
lean_object* v___x_286_; 
v___x_286_ = lean_array_fget(v_names_277_, v_head_264_);
lean_dec(v_head_264_);
v_fst_270_ = v___x_286_;
v_snd_271_ = v___y_259_;
goto v___jp_269_;
}
v___jp_269_:
{
lean_object* v___x_273_; 
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 1, v_x_258_);
lean_ctor_set(v___x_267_, 0, v_fst_270_);
v___x_273_ = v___x_267_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_fst_270_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_x_258_);
v___x_273_ = v_reuseFailAlloc_276_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
v_x_257_ = v_tail_265_;
v_x_258_ = v___x_273_;
v___y_259_ = v_snd_271_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v_tag_263_; 
v___x_261_ = l_List_reverse___redArg(v_x_258_);
v___x_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
lean_ctor_set(v___x_262_, 1, v___y_259_);
v_tag_263_ = 0;
struct lean_results_1 _res = {v___x_262_, v_tag_263_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0___boxed(lean_object* v_x_288_, lean_object* v_x_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(v_x_288_, v_x_289_, v___y_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(lean_object* v_idxs_293_, lean_object* v_a_294_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = lean_box(0);
return l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(v_idxs_293_, v___x_296_, v_a_294_);
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNames___boxed(lean_object* v_idxs_299_, lean_object* v_a_300_, lean_object* v_a_301_){
_start:
{
lean_object* v_res_302_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_idxs_299_, v_a_300_);
v_res_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_302_, 0, _res.v0);
}
return v_res_302_;
}
}
LEAN_EXPORT uint8_t l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(uint8_t v_x_303_){
_start:
{
switch(v_x_303_)
{
case 0:
{
uint8_t v___x_304_; 
v___x_304_ = 0;
return v___x_304_;
}
case 1:
{
uint8_t v___x_305_; 
v___x_305_ = 1;
return v___x_305_;
}
case 2:
{
uint8_t v___x_306_; 
v___x_306_ = 2;
return v___x_306_;
}
case 3:
{
uint8_t v___x_307_; 
v___x_307_ = 3;
return v___x_307_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo___boxed(lean_object* v_x_308_){
_start:
{
uint8_t v_x_32__boxed_309_; uint8_t v_res_310_; lean_object* v_r_311_; 
v_x_32__boxed_309_ = lean_unbox(v_x_308_);
v_res_310_ = l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(v_x_32__boxed_309_);
v_r_311_ = lean_box(v_res_310_);
return v_r_311_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(lean_object* v_x_312_, lean_object* v_a_313_){
_start:
{
if (lean_ptr_tag(v_x_312_) == 0)
{
lean_object* v_pre_315_; lean_object* v_s_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_337_; 
v_pre_315_ = lean_ctor_get(v_x_312_, 0);
v_s_316_ = lean_ctor_get(v_x_312_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v_x_312_);
if (v_isSharedCheck_337_ == 0)
{
v___x_318_ = v_x_312_;
v_isShared_319_ = v_isSharedCheck_337_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_s_316_);
lean_inc(v_pre_315_);
lean_dec(v_x_312_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_337_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v_fst_321_; lean_object* v_snd_322_; lean_object* v_names_328_; lean_object* v___x_329_; uint8_t v___x_330_; 
v_names_328_ = lean_ctor_get(v_a_313_, 0);
v___x_329_ = lean_array_get_size(v_names_328_);
v___x_330_ = lean_nat_dec_lt(v_pre_315_, v___x_329_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___y_334_; uint8_t v___y_335_; 
lean_del_object(v___x_318_);
lean_dec_ref(v_s_316_);
v___x_331_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_332_ = l_Nat_reprFast(v_pre_315_);
lean_dec(v_pre_315_);
v___x_333_ = lean_string_append(v___x_331_, v___x_332_);
lean_dec_ref(v___x_332_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_333_, v_a_313_);
v___y_334_ = _res.v0;
v___y_335_ = _res.v1;
}
lean_dec_ref(v_a_313_);
lean_dec_ref(v___x_333_);
struct lean_results_1 _res = {v___y_334_, v___y_335_};
return _res;
}
else
{
lean_object* v___x_336_; 
v___x_336_ = lean_array_fget(v_names_328_, v_pre_315_);
lean_dec(v_pre_315_);
v_fst_321_ = v___x_336_;
v_snd_322_ = v_a_313_;
goto v___jp_320_;
}
v___jp_320_:
{
lean_object* v___x_323_; lean_object* v___x_325_; 
v___x_323_ = l_Lean_Name_str___override(v_fst_321_, v_s_316_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_snd_322_);
lean_ctor_set(v___x_318_, 0, v___x_323_);
v___x_325_ = v___x_318_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_323_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_snd_322_);
v___x_325_ = v_reuseFailAlloc_327_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
uint8_t v_tag_326_; 
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
}
}
}
else
{
lean_object* v_pre_338_; lean_object* v_n_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_360_; 
v_pre_338_ = lean_ctor_get(v_x_312_, 0);
v_n_339_ = lean_ctor_get(v_x_312_, 1);
v_isSharedCheck_360_ = !lean_is_exclusive(v_x_312_);
if (v_isSharedCheck_360_ == 0)
{
v___x_341_ = v_x_312_;
v_isShared_342_ = v_isSharedCheck_360_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_n_339_);
lean_inc(v_pre_338_);
lean_dec(v_x_312_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_360_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v_fst_344_; lean_object* v_snd_345_; lean_object* v_names_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v_names_351_ = lean_ctor_get(v_a_313_, 0);
v___x_352_ = lean_array_get_size(v_names_351_);
v___x_353_ = lean_nat_dec_lt(v_pre_338_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___y_357_; uint8_t v___y_358_; 
lean_del_object(v___x_341_);
lean_dec(v_n_339_);
v___x_354_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_355_ = l_Nat_reprFast(v_pre_338_);
lean_dec(v_pre_338_);
v___x_356_ = lean_string_append(v___x_354_, v___x_355_);
lean_dec_ref(v___x_355_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_356_, v_a_313_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
lean_dec_ref(v_a_313_);
lean_dec_ref(v___x_356_);
struct lean_results_1 _res = {v___y_357_, v___y_358_};
return _res;
}
else
{
lean_object* v___x_359_; 
v___x_359_ = lean_array_fget(v_names_351_, v_pre_338_);
lean_dec(v_pre_338_);
v_fst_344_ = v___x_359_;
v_snd_345_ = v_a_313_;
goto v___jp_343_;
}
v___jp_343_:
{
lean_object* v___x_346_; lean_object* v___x_348_; 
v___x_346_ = l_Lean_Name_num___override(v_fst_344_, v_n_339_);
if (v_isShared_342_ == 0)
{
lean_ctor_set_tag(v___x_341_, 0);
lean_ctor_set(v___x_341_, 1, v_snd_345_);
lean_ctor_set(v___x_341_, 0, v___x_346_);
v___x_348_ = v___x_341_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_346_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_snd_345_);
v___x_348_ = v_reuseFailAlloc_350_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
uint8_t v_tag_349_; 
v_tag_349_ = 0;
struct lean_results_1 _res = {v___x_348_, v_tag_349_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf___boxed(lean_object* v_x_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(v_x_361_, v_a_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(lean_object* v_x_365_, lean_object* v_a_366_){
_start:
{
lean_object* v___y_369_; lean_object* v_fst_370_; lean_object* v_snd_371_; lean_object* v_fst_376_; lean_object* v_snd_377_; lean_object* v___y_382_; lean_object* v_fst_383_; lean_object* v_snd_384_; lean_object* v_fst_389_; lean_object* v_snd_390_; 
switch(lean_ptr_tag(v_x_365_))
{
case 0:
{
lean_object* v_u_394_; lean_object* v_levels_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v_u_394_ = lean_ctor_get(v_x_365_, 0);
v_levels_395_ = lean_ctor_get(v_a_366_, 1);
v___x_396_ = lean_array_get_size(v_levels_395_);
v___x_397_ = lean_nat_dec_lt(v_u_394_, v___x_396_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___y_401_; uint8_t v___y_402_; 
v___x_398_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_399_ = l_Nat_reprFast(v_u_394_);
v___x_400_ = lean_string_append(v___x_398_, v___x_399_);
lean_dec_ref(v___x_399_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_400_, v_a_366_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
lean_dec_ref(v_a_366_);
lean_dec_ref(v___x_400_);
struct lean_results_1 _res = {v___y_401_, v___y_402_};
return _res;
}
else
{
lean_object* v___x_403_; 
v___x_403_ = lean_array_fget(v_levels_395_, v_u_394_);
v_fst_376_ = v___x_403_;
v_snd_377_ = v_a_366_;
goto v___jp_375_;
}
}
case 1:
{
lean_object* v_u_404_; lean_object* v_v_405_; lean_object* v_fst_407_; lean_object* v_snd_408_; lean_object* v_levels_409_; lean_object* v_levels_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
v_u_404_ = lean_ctor_get(v_x_365_, 0);
v_v_405_ = lean_ctor_get(v_x_365_, 1);
v_levels_418_ = lean_ctor_get(v_a_366_, 1);
v___x_419_ = lean_array_get_size(v_levels_418_);
v___x_420_ = lean_nat_dec_lt(v_u_404_, v___x_419_);
if (v___x_420_ == 0)
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___y_424_; uint8_t v___y_425_; 
v___x_421_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_422_ = l_Nat_reprFast(v_u_404_);
v___x_423_ = lean_string_append(v___x_421_, v___x_422_);
lean_dec_ref(v___x_422_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_423_, v_a_366_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
lean_dec_ref(v_a_366_);
lean_dec_ref(v___x_423_);
struct lean_results_1 _res = {v___y_424_, v___y_425_};
return _res;
}
else
{
lean_object* v___x_426_; 
lean_inc_ref(v_levels_418_);
v___x_426_ = lean_array_fget(v_levels_418_, v_u_404_);
v_fst_407_ = v___x_426_;
v_snd_408_ = v_a_366_;
v_levels_409_ = v_levels_418_;
goto v___jp_406_;
}
v___jp_406_:
{
lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_410_ = lean_array_get_size(v_levels_409_);
v___x_411_ = lean_nat_dec_lt(v_v_405_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
lean_dec_ref(v_levels_409_);
lean_dec(v_fst_407_);
v___x_412_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_413_ = l_Nat_reprFast(v_v_405_);
v___x_414_ = lean_string_append(v___x_412_, v___x_413_);
lean_dec_ref(v___x_413_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_414_, v_snd_408_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
lean_dec_ref(v_snd_408_);
lean_dec_ref(v___x_414_);
struct lean_results_1 _res = {v___y_415_, v___y_416_};
return _res;
}
else
{
lean_object* v___x_417_; 
v___x_417_ = lean_array_fget(v_levels_409_, v_v_405_);
lean_dec_ref(v_levels_409_);
v___y_382_ = v_fst_407_;
v_fst_383_ = v___x_417_;
v_snd_384_ = v_snd_408_;
goto v___jp_381_;
}
}
}
case 2:
{
lean_object* v_u_427_; lean_object* v_v_428_; lean_object* v_fst_430_; lean_object* v_snd_431_; lean_object* v_levels_432_; lean_object* v_levels_441_; lean_object* v___x_442_; uint8_t v___x_443_; 
v_u_427_ = lean_ctor_get(v_x_365_, 0);
v_v_428_ = lean_ctor_get(v_x_365_, 1);
v_levels_441_ = lean_ctor_get(v_a_366_, 1);
v___x_442_ = lean_array_get_size(v_levels_441_);
v___x_443_ = lean_nat_dec_lt(v_u_427_, v___x_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___y_447_; uint8_t v___y_448_; 
v___x_444_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_445_ = l_Nat_reprFast(v_u_427_);
v___x_446_ = lean_string_append(v___x_444_, v___x_445_);
lean_dec_ref(v___x_445_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_446_, v_a_366_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
lean_dec_ref(v_a_366_);
lean_dec_ref(v___x_446_);
struct lean_results_1 _res = {v___y_447_, v___y_448_};
return _res;
}
else
{
lean_object* v___x_449_; 
lean_inc_ref(v_levels_441_);
v___x_449_ = lean_array_fget(v_levels_441_, v_u_427_);
v_fst_430_ = v___x_449_;
v_snd_431_ = v_a_366_;
v_levels_432_ = v_levels_441_;
goto v___jp_429_;
}
v___jp_429_:
{
lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_433_ = lean_array_get_size(v_levels_432_);
v___x_434_ = lean_nat_dec_lt(v_v_428_, v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___y_438_; uint8_t v___y_439_; 
lean_dec_ref(v_levels_432_);
lean_dec(v_fst_430_);
v___x_435_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_436_ = l_Nat_reprFast(v_v_428_);
v___x_437_ = lean_string_append(v___x_435_, v___x_436_);
lean_dec_ref(v___x_436_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_437_, v_snd_431_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
lean_dec_ref(v_snd_431_);
lean_dec_ref(v___x_437_);
struct lean_results_1 _res = {v___y_438_, v___y_439_};
return _res;
}
else
{
lean_object* v___x_440_; 
v___x_440_ = lean_array_fget(v_levels_432_, v_v_428_);
lean_dec_ref(v_levels_432_);
v___y_369_ = v_fst_430_;
v_fst_370_ = v___x_440_;
v_snd_371_ = v_snd_431_;
goto v___jp_368_;
}
}
}
case 3:
{
lean_object* v_n_450_; lean_object* v_names_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v_n_450_ = lean_ctor_get(v_x_365_, 0);
v_names_451_ = lean_ctor_get(v_a_366_, 0);
v___x_452_ = lean_array_get_size(v_names_451_);
v___x_453_ = lean_nat_dec_lt(v_n_450_, v___x_452_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___y_457_; uint8_t v___y_458_; uint8_t v_tag_459_; 
v___x_454_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_455_ = l_Nat_reprFast(v_n_450_);
v___x_456_ = lean_string_append(v___x_454_, v___x_455_);
lean_dec_ref(v___x_455_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_456_, v_a_366_);
v___y_457_ = _res.v0;
v___y_458_ = _res.v1;
}
lean_dec_ref(v_a_366_);
lean_dec_ref(v___x_456_);
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_457_, v_tag_459_};
return _res;
}
else
{
lean_object* v___x_460_; 
v___x_460_ = lean_array_fget(v_names_451_, v_n_450_);
v_fst_389_ = v___x_460_;
v_snd_390_ = v_a_366_;
goto v___jp_388_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_368_:
{
lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v_tag_374_; 
v___x_372_ = l_Lean_Level_imax___override(v___y_369_, v_fst_370_);
v___x_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
lean_ctor_set(v___x_373_, 1, v_snd_371_);
v_tag_374_ = 0;
struct lean_results_1 _res = {v___x_373_, v_tag_374_};
return _res;
}
v___jp_375_:
{
lean_object* v___x_378_; lean_object* v___x_379_; uint8_t v_tag_380_; 
v___x_378_ = l_Lean_Level_succ___override(v_fst_376_);
v___x_379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
lean_ctor_set(v___x_379_, 1, v_snd_377_);
v_tag_380_ = 0;
struct lean_results_1 _res = {v___x_379_, v_tag_380_};
return _res;
}
v___jp_381_:
{
lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v_tag_387_; 
v___x_385_ = l_Lean_Level_max___override(v___y_382_, v_fst_383_);
v___x_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
lean_ctor_set(v___x_386_, 1, v_snd_384_);
v_tag_387_ = 0;
struct lean_results_1 _res = {v___x_386_, v_tag_387_};
return _res;
}
v___jp_388_:
{
lean_object* v___x_391_; lean_object* v___x_392_; uint8_t v_tag_393_; 
v___x_391_ = l_Lean_Level_param___override(v_fst_389_);
v___x_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
lean_ctor_set(v___x_392_, 1, v_snd_390_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf___boxed(lean_object* v_x_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(v_x_461_, v_a_462_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec_ref(v_x_461_);
return v_res_464_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(lean_object* v_x_465_, lean_object* v_x_466_, lean_object* v___y_467_){
_start:
{
if (!lean_is_scalar(v_x_465_))
{
lean_object* v_head_472_; lean_object* v_tail_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_495_; 
v_head_472_ = lean_ctor_get(v_x_465_, 0);
v_tail_473_ = lean_ctor_get(v_x_465_, 1);
v_isSharedCheck_495_ = !lean_is_exclusive(v_x_465_);
if (v_isSharedCheck_495_ == 0)
{
v___x_475_ = v_x_465_;
v_isShared_476_ = v_isSharedCheck_495_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_tail_473_);
lean_inc(v_head_472_);
lean_dec(v_x_465_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_495_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v_fst_478_; lean_object* v_snd_479_; lean_object* v_levels_485_; lean_object* v___x_486_; uint8_t v___x_487_; 
v_levels_485_ = lean_ctor_get(v___y_467_, 1);
v___x_486_ = lean_array_get_size(v_levels_485_);
v___x_487_ = lean_nat_dec_lt(v_head_472_, v___x_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___y_491_; uint8_t v___y_492_; uint8_t v_tag_493_; 
lean_del_object(v___x_475_);
lean_dec(v_tail_473_);
lean_dec(v_x_466_);
v___x_488_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_489_ = l_Nat_reprFast(v_head_472_);
lean_dec(v_head_472_);
v___x_490_ = lean_string_append(v___x_488_, v___x_489_);
lean_dec_ref(v___x_489_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_490_, v___y_467_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
lean_dec_ref(v___y_467_);
lean_dec_ref(v___x_490_);
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_493_};
return _res;
}
else
{
lean_object* v___x_494_; 
v___x_494_ = lean_array_fget(v_levels_485_, v_head_472_);
lean_dec(v_head_472_);
v_fst_478_ = v___x_494_;
v_snd_479_ = v___y_467_;
goto v___jp_477_;
}
v___jp_477_:
{
lean_object* v___x_481_; 
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v_x_466_);
lean_ctor_set(v___x_475_, 0, v_fst_478_);
v___x_481_ = v___x_475_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_fst_478_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v_x_466_);
v___x_481_ = v_reuseFailAlloc_484_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
v_x_465_ = v_tail_473_;
v_x_466_ = v___x_481_;
v___y_467_ = v_snd_479_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v_tag_471_; 
v___x_469_ = l_List_reverse___redArg(v_x_466_);
v___x_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
lean_ctor_set(v___x_470_, 1, v___y_467_);
v_tag_471_ = 0;
struct lean_results_1 _res = {v___x_470_, v_tag_471_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0___boxed(lean_object* v_x_496_, lean_object* v_x_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
lean_object* v_res_500_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(v_x_496_, v_x_497_, v___y_498_);
v_res_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_500_, 0, _res.v0);
}
return v_res_500_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(lean_object* v_x_501_, lean_object* v_a_502_){
_start:
{
lean_object* v___y_505_; lean_object* v_fst_506_; lean_object* v_snd_507_; lean_object* v_fst_512_; lean_object* v_snd_513_; lean_object* v_fst_518_; lean_object* v_snd_519_; 
switch(lean_ptr_tag(v_x_501_))
{
case 0:
{
lean_object* v_k_524_; lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v_tag_527_; 
v_k_524_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_k_524_);
lean_dec_ref_known(v_x_501_, 1);
v___x_525_ = l_Lean_Expr_bvar___override(v_k_524_);
v___x_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_526_, 0, v___x_525_);
lean_ctor_set(v___x_526_, 1, v_a_502_);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
case 1:
{
lean_object* v_u_528_; lean_object* v_levels_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v_u_528_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_u_528_);
lean_dec_ref_known(v_x_501_, 1);
v_levels_529_ = lean_ctor_get(v_a_502_, 1);
v___x_530_ = lean_array_get_size(v_levels_529_);
v___x_531_ = lean_nat_dec_lt(v_u_528_, v___x_530_);
if (v___x_531_ == 0)
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___y_535_; uint8_t v___y_536_; uint8_t v_tag_537_; 
v___x_532_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_533_ = l_Nat_reprFast(v_u_528_);
lean_dec(v_u_528_);
v___x_534_ = lean_string_append(v___x_532_, v___x_533_);
lean_dec_ref(v___x_533_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_534_, v_a_502_);
v___y_535_ = _res.v0;
v___y_536_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_534_);
v_tag_537_ = 1;
struct lean_results_1 _res = {v___y_535_, v_tag_537_};
return _res;
}
else
{
lean_object* v___x_538_; 
v___x_538_ = lean_array_fget(v_levels_529_, v_u_528_);
lean_dec(v_u_528_);
v_fst_512_ = v___x_538_;
v_snd_513_ = v_a_502_;
goto v___jp_511_;
}
}
case 2:
{
lean_object* v_name_539_; lean_object* v_us_540_; lean_object* v_fst_542_; lean_object* v_snd_543_; lean_object* v_names_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v_name_539_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_539_);
v_us_540_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_us_540_);
lean_dec_ref_known(v_x_501_, 2);
v_names_559_ = lean_ctor_get(v_a_502_, 0);
v___x_560_ = lean_array_get_size(v_names_559_);
v___x_561_ = lean_nat_dec_lt(v_name_539_, v___x_560_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___y_565_; uint8_t v___y_566_; uint8_t v_tag_567_; 
lean_dec(v_us_540_);
v___x_562_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_563_ = l_Nat_reprFast(v_name_539_);
lean_dec(v_name_539_);
v___x_564_ = lean_string_append(v___x_562_, v___x_563_);
lean_dec_ref(v___x_563_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_564_, v_a_502_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_564_);
v_tag_567_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_567_};
return _res;
}
else
{
lean_object* v___x_568_; 
v___x_568_ = lean_array_fget(v_names_559_, v_name_539_);
lean_dec(v_name_539_);
v_fst_542_ = v___x_568_;
v_snd_543_ = v_a_502_;
goto v___jp_541_;
}
v___jp_541_:
{
lean_object* v___x_544_; lean_object* v___y_545_; uint8_t v___y_546_; 
v___x_544_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(v_us_540_, v___x_544_, v_snd_543_);
v___y_545_ = _res.v0;
v___y_546_ = _res.v1;
}
if (v___y_546_ == 0)
{
lean_object* v_fst_547_; lean_object* v_snd_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_557_; 
v_fst_547_ = lean_ctor_get(v___y_545_, 0);
v_snd_548_ = lean_ctor_get(v___y_545_, 1);
v_isSharedCheck_557_ = !lean_is_exclusive(v___y_545_);
if (v_isSharedCheck_557_ == 0)
{
v___x_550_ = v___y_545_;
v_isShared_551_ = v_isSharedCheck_557_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_snd_548_);
lean_inc(v_fst_547_);
lean_dec(v___y_545_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_557_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
lean_object* v___x_552_; lean_object* v___x_554_; 
v___x_552_ = l_Lean_Expr_const___override(v_fst_542_, v_fst_547_);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 0, v___x_552_);
v___x_554_ = v___x_550_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_552_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v_snd_548_);
v___x_554_ = v_reuseFailAlloc_556_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
uint8_t v_tag_555_; 
v_tag_555_ = 0;
struct lean_results_1 _res = {v___x_554_, v_tag_555_};
return _res;
}
}
}
else
{
uint8_t v_tag_558_; 
lean_dec(v_fst_542_);
v_tag_558_ = 1;
struct lean_results_1 _res = {v___y_545_, v_tag_558_};
return _res;
}
}
}
case 3:
{
lean_object* v_fn_569_; lean_object* v_arg_570_; lean_object* v_fst_572_; lean_object* v_snd_573_; lean_object* v_exprs_574_; lean_object* v_exprs_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v_fn_569_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_fn_569_);
v_arg_570_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_arg_570_);
lean_dec_ref_known(v_x_501_, 2);
v_exprs_583_ = lean_ctor_get(v_a_502_, 2);
v___x_584_ = lean_array_get_size(v_exprs_583_);
v___x_585_ = lean_nat_dec_lt(v_fn_569_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___y_589_; uint8_t v___y_590_; 
lean_dec(v_arg_570_);
v___x_586_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_587_ = l_Nat_reprFast(v_fn_569_);
lean_dec(v_fn_569_);
v___x_588_ = lean_string_append(v___x_586_, v___x_587_);
lean_dec_ref(v___x_587_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_588_, v_a_502_);
v___y_589_ = _res.v0;
v___y_590_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_588_);
struct lean_results_1 _res = {v___y_589_, v___y_590_};
return _res;
}
else
{
lean_object* v___x_591_; 
lean_inc_ref(v_exprs_583_);
v___x_591_ = lean_array_fget(v_exprs_583_, v_fn_569_);
lean_dec(v_fn_569_);
v_fst_572_ = v___x_591_;
v_snd_573_ = v_a_502_;
v_exprs_574_ = v_exprs_583_;
goto v___jp_571_;
}
v___jp_571_:
{
lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_575_ = lean_array_get_size(v_exprs_574_);
v___x_576_ = lean_nat_dec_lt(v_arg_570_, v___x_575_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___y_580_; uint8_t v___y_581_; 
lean_dec_ref(v_exprs_574_);
lean_dec_ref(v_fst_572_);
v___x_577_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_578_ = l_Nat_reprFast(v_arg_570_);
lean_dec(v_arg_570_);
v___x_579_ = lean_string_append(v___x_577_, v___x_578_);
lean_dec_ref(v___x_578_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_579_, v_snd_573_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
lean_dec_ref(v_snd_573_);
lean_dec_ref(v___x_579_);
struct lean_results_1 _res = {v___y_580_, v___y_581_};
return _res;
}
else
{
lean_object* v___x_582_; 
v___x_582_ = lean_array_fget(v_exprs_574_, v_arg_570_);
lean_dec(v_arg_570_);
lean_dec_ref(v_exprs_574_);
v___y_505_ = v_fst_572_;
v_fst_506_ = v___x_582_;
v_snd_507_ = v_snd_573_;
goto v___jp_504_;
}
}
}
case 4:
{
lean_object* v_name_592_; uint8_t v_binderInfo_593_; lean_object* v_type_594_; lean_object* v_body_595_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v_fst_599_; lean_object* v_snd_600_; lean_object* v___y_606_; lean_object* v_fst_607_; lean_object* v_snd_608_; lean_object* v_exprs_609_; lean_object* v_fst_619_; lean_object* v_snd_620_; lean_object* v_exprs_621_; lean_object* v_names_630_; lean_object* v_exprs_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v_name_592_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_592_);
v_binderInfo_593_ = lean_ctor_get_uint8(v_x_501_, sizeof(void*)*3);
v_type_594_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_type_594_);
v_body_595_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_body_595_);
lean_dec_ref_known(v_x_501_, 3);
v_names_630_ = lean_ctor_get(v_a_502_, 0);
v_exprs_631_ = lean_ctor_get(v_a_502_, 2);
v___x_632_ = lean_array_get_size(v_names_630_);
v___x_633_ = lean_nat_dec_lt(v_name_592_, v___x_632_);
if (v___x_633_ == 0)
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___y_637_; uint8_t v___y_638_; uint8_t v_tag_639_; 
lean_dec(v_body_595_);
lean_dec(v_type_594_);
v___x_634_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_635_ = l_Nat_reprFast(v_name_592_);
lean_dec(v_name_592_);
v___x_636_ = lean_string_append(v___x_634_, v___x_635_);
lean_dec_ref(v___x_635_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_636_, v_a_502_);
v___y_637_ = _res.v0;
v___y_638_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_636_);
v_tag_639_ = 1;
struct lean_results_1 _res = {v___y_637_, v_tag_639_};
return _res;
}
else
{
lean_object* v___x_640_; 
lean_inc_ref(v_exprs_631_);
v___x_640_ = lean_array_fget(v_names_630_, v_name_592_);
lean_dec(v_name_592_);
v_fst_619_ = v___x_640_;
v_snd_620_ = v_a_502_;
v_exprs_621_ = v_exprs_631_;
goto v___jp_618_;
}
v___jp_596_:
{
uint8_t v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v_tag_604_; 
v___x_601_ = l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(v_binderInfo_593_);
v___x_602_ = l_Lean_Expr_lam___override(v___y_597_, v___y_598_, v_fst_599_, v___x_601_);
v___x_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
lean_ctor_set(v___x_603_, 1, v_snd_600_);
v_tag_604_ = 0;
struct lean_results_1 _res = {v___x_603_, v_tag_604_};
return _res;
}
v___jp_605_:
{
lean_object* v___x_610_; uint8_t v___x_611_; 
v___x_610_ = lean_array_get_size(v_exprs_609_);
v___x_611_ = lean_nat_dec_lt(v_body_595_, v___x_610_);
if (v___x_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___y_615_; uint8_t v___y_616_; 
lean_dec_ref(v_exprs_609_);
lean_dec_ref(v_fst_607_);
lean_dec(v___y_606_);
v___x_612_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_613_ = l_Nat_reprFast(v_body_595_);
lean_dec(v_body_595_);
v___x_614_ = lean_string_append(v___x_612_, v___x_613_);
lean_dec_ref(v___x_613_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_614_, v_snd_608_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
lean_dec_ref(v_snd_608_);
lean_dec_ref(v___x_614_);
struct lean_results_1 _res = {v___y_615_, v___y_616_};
return _res;
}
else
{
lean_object* v___x_617_; 
v___x_617_ = lean_array_fget(v_exprs_609_, v_body_595_);
lean_dec(v_body_595_);
lean_dec_ref(v_exprs_609_);
v___y_597_ = v___y_606_;
v___y_598_ = v_fst_607_;
v_fst_599_ = v___x_617_;
v_snd_600_ = v_snd_608_;
goto v___jp_596_;
}
}
v___jp_618_:
{
lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_622_ = lean_array_get_size(v_exprs_621_);
v___x_623_ = lean_nat_dec_lt(v_type_594_, v___x_622_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
lean_dec_ref(v_exprs_621_);
lean_dec(v_fst_619_);
lean_dec(v_body_595_);
v___x_624_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_625_ = l_Nat_reprFast(v_type_594_);
lean_dec(v_type_594_);
v___x_626_ = lean_string_append(v___x_624_, v___x_625_);
lean_dec_ref(v___x_625_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_626_, v_snd_620_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
lean_dec_ref(v_snd_620_);
lean_dec_ref(v___x_626_);
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
else
{
lean_object* v___x_629_; 
v___x_629_ = lean_array_fget(v_exprs_621_, v_type_594_);
lean_dec(v_type_594_);
v___y_606_ = v_fst_619_;
v_fst_607_ = v___x_629_;
v_snd_608_ = v_snd_620_;
v_exprs_609_ = v_exprs_621_;
goto v___jp_605_;
}
}
}
case 5:
{
lean_object* v_name_641_; uint8_t v_binderInfo_642_; lean_object* v_type_643_; lean_object* v_body_644_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v_fst_648_; lean_object* v_snd_649_; lean_object* v___y_655_; lean_object* v_fst_656_; lean_object* v_snd_657_; lean_object* v_exprs_658_; lean_object* v_fst_668_; lean_object* v_snd_669_; lean_object* v_exprs_670_; lean_object* v_names_679_; lean_object* v_exprs_680_; lean_object* v___x_681_; uint8_t v___x_682_; 
v_name_641_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_641_);
v_binderInfo_642_ = lean_ctor_get_uint8(v_x_501_, sizeof(void*)*3);
v_type_643_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_type_643_);
v_body_644_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_body_644_);
lean_dec_ref_known(v_x_501_, 3);
v_names_679_ = lean_ctor_get(v_a_502_, 0);
v_exprs_680_ = lean_ctor_get(v_a_502_, 2);
v___x_681_ = lean_array_get_size(v_names_679_);
v___x_682_ = lean_nat_dec_lt(v_name_641_, v___x_681_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___y_686_; uint8_t v___y_687_; uint8_t v_tag_688_; 
lean_dec(v_body_644_);
lean_dec(v_type_643_);
v___x_683_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_684_ = l_Nat_reprFast(v_name_641_);
lean_dec(v_name_641_);
v___x_685_ = lean_string_append(v___x_683_, v___x_684_);
lean_dec_ref(v___x_684_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_685_, v_a_502_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_685_);
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_688_};
return _res;
}
else
{
lean_object* v___x_689_; 
lean_inc_ref(v_exprs_680_);
v___x_689_ = lean_array_fget(v_names_679_, v_name_641_);
lean_dec(v_name_641_);
v_fst_668_ = v___x_689_;
v_snd_669_ = v_a_502_;
v_exprs_670_ = v_exprs_680_;
goto v___jp_667_;
}
v___jp_645_:
{
uint8_t v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; uint8_t v_tag_653_; 
v___x_650_ = l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(v_binderInfo_642_);
v___x_651_ = l_Lean_Expr_forallE___override(v___y_647_, v___y_646_, v_fst_648_, v___x_650_);
v___x_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_651_);
lean_ctor_set(v___x_652_, 1, v_snd_649_);
v_tag_653_ = 0;
struct lean_results_1 _res = {v___x_652_, v_tag_653_};
return _res;
}
v___jp_654_:
{
lean_object* v___x_659_; uint8_t v___x_660_; 
v___x_659_ = lean_array_get_size(v_exprs_658_);
v___x_660_ = lean_nat_dec_lt(v_body_644_, v___x_659_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___y_664_; uint8_t v___y_665_; 
lean_dec_ref(v_exprs_658_);
lean_dec_ref(v_fst_656_);
lean_dec(v___y_655_);
v___x_661_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_662_ = l_Nat_reprFast(v_body_644_);
lean_dec(v_body_644_);
v___x_663_ = lean_string_append(v___x_661_, v___x_662_);
lean_dec_ref(v___x_662_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_663_, v_snd_657_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
lean_dec_ref(v_snd_657_);
lean_dec_ref(v___x_663_);
struct lean_results_1 _res = {v___y_664_, v___y_665_};
return _res;
}
else
{
lean_object* v___x_666_; 
v___x_666_ = lean_array_fget(v_exprs_658_, v_body_644_);
lean_dec(v_body_644_);
lean_dec_ref(v_exprs_658_);
v___y_646_ = v_fst_656_;
v___y_647_ = v___y_655_;
v_fst_648_ = v___x_666_;
v_snd_649_ = v_snd_657_;
goto v___jp_645_;
}
}
v___jp_667_:
{
lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_671_ = lean_array_get_size(v_exprs_670_);
v___x_672_ = lean_nat_dec_lt(v_type_643_, v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___y_676_; uint8_t v___y_677_; 
lean_dec_ref(v_exprs_670_);
lean_dec(v_fst_668_);
lean_dec(v_body_644_);
v___x_673_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_674_ = l_Nat_reprFast(v_type_643_);
lean_dec(v_type_643_);
v___x_675_ = lean_string_append(v___x_673_, v___x_674_);
lean_dec_ref(v___x_674_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_675_, v_snd_669_);
v___y_676_ = _res.v0;
v___y_677_ = _res.v1;
}
lean_dec_ref(v_snd_669_);
lean_dec_ref(v___x_675_);
struct lean_results_1 _res = {v___y_676_, v___y_677_};
return _res;
}
else
{
lean_object* v___x_678_; 
v___x_678_ = lean_array_fget(v_exprs_670_, v_type_643_);
lean_dec(v_type_643_);
v___y_655_ = v_fst_668_;
v_fst_656_ = v___x_678_;
v_snd_657_ = v_snd_669_;
v_exprs_658_ = v_exprs_670_;
goto v___jp_654_;
}
}
}
case 6:
{
lean_object* v_name_690_; lean_object* v_type_691_; lean_object* v_value_692_; lean_object* v_body_693_; uint8_t v_nondep_694_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___y_698_; lean_object* v_fst_699_; lean_object* v_snd_700_; lean_object* v___y_705_; lean_object* v___y_706_; lean_object* v_fst_707_; lean_object* v_snd_708_; lean_object* v_exprs_709_; lean_object* v___y_719_; lean_object* v_fst_720_; lean_object* v_snd_721_; lean_object* v_exprs_722_; lean_object* v_fst_732_; lean_object* v_snd_733_; lean_object* v_exprs_734_; lean_object* v_names_743_; lean_object* v_exprs_744_; lean_object* v___x_745_; uint8_t v___x_746_; 
v_name_690_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_690_);
v_type_691_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_type_691_);
v_value_692_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_value_692_);
v_body_693_ = lean_ctor_get(v_x_501_, 3);
lean_inc(v_body_693_);
v_nondep_694_ = lean_ctor_get_uint8(v_x_501_, sizeof(void*)*4);
lean_dec_ref_known(v_x_501_, 4);
v_names_743_ = lean_ctor_get(v_a_502_, 0);
v_exprs_744_ = lean_ctor_get(v_a_502_, 2);
v___x_745_ = lean_array_get_size(v_names_743_);
v___x_746_ = lean_nat_dec_lt(v_name_690_, v___x_745_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___y_750_; uint8_t v___y_751_; uint8_t v_tag_752_; 
lean_dec(v_body_693_);
lean_dec(v_value_692_);
lean_dec(v_type_691_);
v___x_747_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_748_ = l_Nat_reprFast(v_name_690_);
lean_dec(v_name_690_);
v___x_749_ = lean_string_append(v___x_747_, v___x_748_);
lean_dec_ref(v___x_748_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_749_, v_a_502_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_749_);
v_tag_752_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_752_};
return _res;
}
else
{
lean_object* v___x_753_; 
lean_inc_ref(v_exprs_744_);
v___x_753_ = lean_array_fget(v_names_743_, v_name_690_);
lean_dec(v_name_690_);
v_fst_732_ = v___x_753_;
v_snd_733_ = v_a_502_;
v_exprs_734_ = v_exprs_744_;
goto v___jp_731_;
}
v___jp_695_:
{
lean_object* v___x_701_; lean_object* v___x_702_; uint8_t v_tag_703_; 
v___x_701_ = l_Lean_Expr_letE___override(v___y_697_, v___y_696_, v___y_698_, v_fst_699_, v_nondep_694_);
v___x_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_702_, 0, v___x_701_);
lean_ctor_set(v___x_702_, 1, v_snd_700_);
v_tag_703_ = 0;
struct lean_results_1 _res = {v___x_702_, v_tag_703_};
return _res;
}
v___jp_704_:
{
lean_object* v___x_710_; uint8_t v___x_711_; 
v___x_710_ = lean_array_get_size(v_exprs_709_);
v___x_711_ = lean_nat_dec_lt(v_body_693_, v___x_710_);
if (v___x_711_ == 0)
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___y_715_; uint8_t v___y_716_; 
lean_dec_ref(v_exprs_709_);
lean_dec_ref(v_fst_707_);
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
v___x_712_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_713_ = l_Nat_reprFast(v_body_693_);
lean_dec(v_body_693_);
v___x_714_ = lean_string_append(v___x_712_, v___x_713_);
lean_dec_ref(v___x_713_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_714_, v_snd_708_);
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
lean_dec_ref(v_snd_708_);
lean_dec_ref(v___x_714_);
struct lean_results_1 _res = {v___y_715_, v___y_716_};
return _res;
}
else
{
lean_object* v___x_717_; 
v___x_717_ = lean_array_fget(v_exprs_709_, v_body_693_);
lean_dec(v_body_693_);
lean_dec_ref(v_exprs_709_);
v___y_696_ = v___y_705_;
v___y_697_ = v___y_706_;
v___y_698_ = v_fst_707_;
v_fst_699_ = v___x_717_;
v_snd_700_ = v_snd_708_;
goto v___jp_695_;
}
}
v___jp_718_:
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = lean_array_get_size(v_exprs_722_);
v___x_724_ = lean_nat_dec_lt(v_value_692_, v___x_723_);
if (v___x_724_ == 0)
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___y_728_; uint8_t v___y_729_; 
lean_dec_ref(v_exprs_722_);
lean_dec_ref(v_fst_720_);
lean_dec(v___y_719_);
lean_dec(v_body_693_);
v___x_725_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_726_ = l_Nat_reprFast(v_value_692_);
lean_dec(v_value_692_);
v___x_727_ = lean_string_append(v___x_725_, v___x_726_);
lean_dec_ref(v___x_726_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_727_, v_snd_721_);
v___y_728_ = _res.v0;
v___y_729_ = _res.v1;
}
lean_dec_ref(v_snd_721_);
lean_dec_ref(v___x_727_);
struct lean_results_1 _res = {v___y_728_, v___y_729_};
return _res;
}
else
{
lean_object* v___x_730_; 
v___x_730_ = lean_array_fget(v_exprs_722_, v_value_692_);
lean_dec(v_value_692_);
v___y_705_ = v_fst_720_;
v___y_706_ = v___y_719_;
v_fst_707_ = v___x_730_;
v_snd_708_ = v_snd_721_;
v_exprs_709_ = v_exprs_722_;
goto v___jp_704_;
}
}
v___jp_731_:
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_array_get_size(v_exprs_734_);
v___x_736_ = lean_nat_dec_lt(v_type_691_, v___x_735_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
lean_dec_ref(v_exprs_734_);
lean_dec(v_fst_732_);
lean_dec(v_body_693_);
lean_dec(v_value_692_);
v___x_737_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_738_ = l_Nat_reprFast(v_type_691_);
lean_dec(v_type_691_);
v___x_739_ = lean_string_append(v___x_737_, v___x_738_);
lean_dec_ref(v___x_738_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_739_, v_snd_733_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
lean_dec_ref(v_snd_733_);
lean_dec_ref(v___x_739_);
struct lean_results_1 _res = {v___y_740_, v___y_741_};
return _res;
}
else
{
lean_object* v___x_742_; 
v___x_742_ = lean_array_fget(v_exprs_734_, v_type_691_);
lean_dec(v_type_691_);
v___y_719_ = v_fst_732_;
v_fst_720_ = v___x_742_;
v_snd_721_ = v_snd_733_;
v_exprs_722_ = v_exprs_734_;
goto v___jp_718_;
}
}
}
case 7:
{
lean_object* v_typeName_754_; lean_object* v_idx_755_; lean_object* v_struct_756_; lean_object* v___y_758_; lean_object* v_fst_759_; lean_object* v_snd_760_; lean_object* v_fst_765_; lean_object* v_snd_766_; lean_object* v_exprs_767_; lean_object* v_names_776_; lean_object* v_exprs_777_; lean_object* v___x_778_; uint8_t v___x_779_; 
v_typeName_754_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_typeName_754_);
v_idx_755_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_idx_755_);
v_struct_756_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_struct_756_);
lean_dec_ref_known(v_x_501_, 3);
v_names_776_ = lean_ctor_get(v_a_502_, 0);
v_exprs_777_ = lean_ctor_get(v_a_502_, 2);
v___x_778_ = lean_array_get_size(v_names_776_);
v___x_779_ = lean_nat_dec_lt(v_typeName_754_, v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___y_783_; uint8_t v___y_784_; uint8_t v_tag_785_; 
lean_dec(v_struct_756_);
lean_dec(v_idx_755_);
v___x_780_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_781_ = l_Nat_reprFast(v_typeName_754_);
lean_dec(v_typeName_754_);
v___x_782_ = lean_string_append(v___x_780_, v___x_781_);
lean_dec_ref(v___x_781_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_782_, v_a_502_);
v___y_783_ = _res.v0;
v___y_784_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_782_);
v_tag_785_ = 1;
struct lean_results_1 _res = {v___y_783_, v_tag_785_};
return _res;
}
else
{
lean_object* v___x_786_; 
lean_inc_ref(v_exprs_777_);
v___x_786_ = lean_array_fget(v_names_776_, v_typeName_754_);
lean_dec(v_typeName_754_);
v_fst_765_ = v___x_786_;
v_snd_766_ = v_a_502_;
v_exprs_767_ = v_exprs_777_;
goto v___jp_764_;
}
v___jp_757_:
{
lean_object* v___x_761_; lean_object* v___x_762_; uint8_t v_tag_763_; 
v___x_761_ = l_Lean_Expr_proj___override(v___y_758_, v_idx_755_, v_fst_759_);
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_761_);
lean_ctor_set(v___x_762_, 1, v_snd_760_);
v_tag_763_ = 0;
struct lean_results_1 _res = {v___x_762_, v_tag_763_};
return _res;
}
v___jp_764_:
{
lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_768_ = lean_array_get_size(v_exprs_767_);
v___x_769_ = lean_nat_dec_lt(v_struct_756_, v___x_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___y_773_; uint8_t v___y_774_; 
lean_dec_ref(v_exprs_767_);
lean_dec(v_fst_765_);
lean_dec(v_idx_755_);
v___x_770_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_771_ = l_Nat_reprFast(v_struct_756_);
lean_dec(v_struct_756_);
v___x_772_ = lean_string_append(v___x_770_, v___x_771_);
lean_dec_ref(v___x_771_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_772_, v_snd_766_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
lean_dec_ref(v_snd_766_);
lean_dec_ref(v___x_772_);
struct lean_results_1 _res = {v___y_773_, v___y_774_};
return _res;
}
else
{
lean_object* v___x_775_; 
v___x_775_ = lean_array_fget(v_exprs_767_, v_struct_756_);
lean_dec(v_struct_756_);
lean_dec_ref(v_exprs_767_);
v___y_758_ = v_fst_765_;
v_fst_759_ = v___x_775_;
v_snd_760_ = v_snd_766_;
goto v___jp_757_;
}
}
}
case 8:
{
lean_object* v_n_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_797_; 
v_n_787_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_797_ == 0)
{
v___x_789_ = v_x_501_;
v_isShared_790_ = v_isSharedCheck_797_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_n_787_);
lean_dec(v_x_501_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_797_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
lean_ctor_set_tag(v___x_789_, 0);
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_n_787_);
v___x_792_ = v_reuseFailAlloc_796_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
lean_object* v___x_793_; lean_object* v___x_794_; uint8_t v_tag_795_; 
v___x_793_ = l_Lean_Expr_lit___override(v___x_792_);
v___x_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_794_, 0, v___x_793_);
lean_ctor_set(v___x_794_, 1, v_a_502_);
v_tag_795_ = 0;
struct lean_results_1 _res = {v___x_794_, v_tag_795_};
return _res;
}
}
}
case 9:
{
lean_object* v_s_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_808_; 
v_s_798_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_808_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_808_ == 0)
{
v___x_800_ = v_x_501_;
v_isShared_801_ = v_isSharedCheck_808_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_s_798_);
lean_dec(v_x_501_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_808_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
lean_object* v___x_803_; 
if (v_isShared_801_ == 0)
{
lean_ctor_set_tag(v___x_800_, 1);
v___x_803_ = v___x_800_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v_s_798_);
v___x_803_ = v_reuseFailAlloc_807_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
lean_object* v___x_804_; lean_object* v___x_805_; uint8_t v_tag_806_; 
v___x_804_ = l_Lean_Expr_lit___override(v___x_803_);
v___x_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_805_, 0, v___x_804_);
lean_ctor_set(v___x_805_, 1, v_a_502_);
v_tag_806_ = 0;
struct lean_results_1 _res = {v___x_805_, v_tag_806_};
return _res;
}
}
}
case 10:
{
lean_object* v_b_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_819_; 
v_b_809_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_819_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_819_ == 0)
{
v___x_811_ = v_x_501_;
v_isShared_812_ = v_isSharedCheck_819_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_b_809_);
lean_dec(v_x_501_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_819_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_814_; 
if (v_isShared_812_ == 0)
{
lean_ctor_set_tag(v___x_811_, 2);
v___x_814_ = v___x_811_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v_b_809_);
v___x_814_ = v_reuseFailAlloc_818_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
lean_object* v___x_815_; lean_object* v___x_816_; uint8_t v_tag_817_; 
v___x_815_ = l_Lean_Expr_lit___override(v___x_814_);
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
lean_ctor_set(v___x_816_, 1, v_a_502_);
v_tag_817_ = 0;
struct lean_results_1 _res = {v___x_816_, v_tag_817_};
return _res;
}
}
}
case 11:
{
lean_object* v_expr_820_; lean_object* v_exprs_821_; lean_object* v___x_822_; uint8_t v___x_823_; 
v_expr_820_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_expr_820_);
lean_dec_ref_known(v_x_501_, 1);
v_exprs_821_ = lean_ctor_get(v_a_502_, 2);
v___x_822_ = lean_array_get_size(v_exprs_821_);
v___x_823_ = lean_nat_dec_lt(v_expr_820_, v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___y_827_; uint8_t v___y_828_; 
v___x_824_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_825_ = l_Nat_reprFast(v_expr_820_);
lean_dec(v_expr_820_);
v___x_826_ = lean_string_append(v___x_824_, v___x_825_);
lean_dec_ref(v___x_825_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_826_, v_a_502_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_826_);
struct lean_results_1 _res = {v___y_827_, v___y_828_};
return _res;
}
else
{
lean_object* v___x_829_; 
v___x_829_ = lean_array_fget(v_exprs_821_, v_expr_820_);
lean_dec(v_expr_820_);
v_fst_518_ = v___x_829_;
v_snd_519_ = v_a_502_;
goto v___jp_517_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_504_:
{
lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v_tag_510_; 
v___x_508_ = l_Lean_Expr_app___override(v___y_505_, v_fst_506_);
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v_snd_507_);
v_tag_510_ = 0;
struct lean_results_1 _res = {v___x_509_, v_tag_510_};
return _res;
}
v___jp_511_:
{
lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v_tag_516_; 
v___x_514_ = l_Lean_Expr_sort___override(v_fst_512_);
v___x_515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
lean_ctor_set(v___x_515_, 1, v_snd_513_);
v_tag_516_ = 0;
struct lean_results_1 _res = {v___x_515_, v_tag_516_};
return _res;
}
v___jp_517_:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v_tag_523_; 
v___x_520_ = lean_box(0);
v___x_521_ = l_Lean_Expr_mdata___override(v___x_520_, v_fst_518_);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
lean_ctor_set(v___x_522_, 1, v_snd_519_);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf___boxed(lean_object* v_x_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
lean_object* v_res_833_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(v_x_830_, v_a_831_);
v_res_833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_833_, 0, _res.v0);
}
return v_res_833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(lean_object* v_cv_834_, lean_object* v_a_835_){
_start:
{
lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v_fst_840_; lean_object* v_snd_841_; lean_object* v_name_845_; lean_object* v_levelParams_846_; lean_object* v_type_847_; lean_object* v_fst_849_; lean_object* v_snd_850_; lean_object* v_names_866_; lean_object* v___x_867_; uint8_t v___x_868_; 
v_name_845_ = lean_ctor_get(v_cv_834_, 0);
lean_inc(v_name_845_);
v_levelParams_846_ = lean_ctor_get(v_cv_834_, 1);
lean_inc(v_levelParams_846_);
v_type_847_ = lean_ctor_get(v_cv_834_, 2);
lean_inc(v_type_847_);
lean_dec_ref(v_cv_834_);
v_names_866_ = lean_ctor_get(v_a_835_, 0);
v___x_867_ = lean_array_get_size(v_names_866_);
v___x_868_ = lean_nat_dec_lt(v_name_845_, v___x_867_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___y_872_; uint8_t v___y_873_; uint8_t v_tag_874_; 
lean_dec(v_type_847_);
lean_dec(v_levelParams_846_);
v___x_869_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_870_ = l_Nat_reprFast(v_name_845_);
lean_dec(v_name_845_);
v___x_871_ = lean_string_append(v___x_869_, v___x_870_);
lean_dec_ref(v___x_870_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_871_, v_a_835_);
v___y_872_ = _res.v0;
v___y_873_ = _res.v1;
}
lean_dec_ref(v_a_835_);
lean_dec_ref(v___x_871_);
v_tag_874_ = 1;
struct lean_results_1 _res = {v___y_872_, v_tag_874_};
return _res;
}
else
{
lean_object* v___x_875_; 
v___x_875_ = lean_array_fget(v_names_866_, v_name_845_);
lean_dec(v_name_845_);
v_fst_849_ = v___x_875_;
v_snd_850_ = v_a_835_;
goto v___jp_848_;
}
v___jp_837_:
{
lean_object* v___x_842_; lean_object* v___x_843_; uint8_t v_tag_844_; 
v___x_842_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_842_, 0, v___y_838_);
lean_ctor_set(v___x_842_, 1, v___y_839_);
lean_ctor_set(v___x_842_, 2, v_fst_840_);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
lean_ctor_set(v___x_843_, 1, v_snd_841_);
v_tag_844_ = 0;
struct lean_results_1 _res = {v___x_843_, v_tag_844_};
return _res;
}
v___jp_848_:
{
lean_object* v___y_851_; uint8_t v___y_852_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_levelParams_846_, v_snd_850_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
if (v___y_852_ == 0)
{
lean_object* v_snd_853_; lean_object* v_fst_854_; lean_object* v_exprs_855_; lean_object* v___x_856_; uint8_t v___x_857_; 
v_snd_853_ = lean_ctor_get(v___y_851_, 1);
lean_inc(v_snd_853_);
v_fst_854_ = lean_ctor_get(v___y_851_, 0);
lean_inc(v_fst_854_);
lean_dec(v___y_851_);
v_exprs_855_ = lean_ctor_get(v_snd_853_, 2);
v___x_856_ = lean_array_get_size(v_exprs_855_);
v___x_857_ = lean_nat_dec_lt(v_type_847_, v___x_856_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___y_861_; uint8_t v___y_862_; uint8_t v_tag_863_; 
lean_dec(v_fst_854_);
lean_dec(v_fst_849_);
v___x_858_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_859_ = l_Nat_reprFast(v_type_847_);
lean_dec(v_type_847_);
v___x_860_ = lean_string_append(v___x_858_, v___x_859_);
lean_dec_ref(v___x_859_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_860_, v_snd_853_);
v___y_861_ = _res.v0;
v___y_862_ = _res.v1;
}
lean_dec(v_snd_853_);
lean_dec_ref(v___x_860_);
v_tag_863_ = 1;
struct lean_results_1 _res = {v___y_861_, v_tag_863_};
return _res;
}
else
{
lean_object* v___x_864_; 
v___x_864_ = lean_array_fget(v_exprs_855_, v_type_847_);
lean_dec(v_type_847_);
v___y_838_ = v_fst_849_;
v___y_839_ = v_fst_854_;
v_fst_840_ = v___x_864_;
v_snd_841_ = v_snd_853_;
goto v___jp_837_;
}
}
else
{
uint8_t v_tag_865_; 
lean_dec(v_fst_849_);
lean_dec(v_type_847_);
v_tag_865_ = 1;
struct lean_results_1 _res = {v___y_851_, v_tag_865_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal___boxed(lean_object* v_cv_876_, lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_876_, v_a_877_);
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
return v_res_879_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(lean_object* v_a_880_, lean_object* v_x_881_){
_start:
{
if (!lean_is_scalar(v_x_881_))
{
lean_object* v_key_883_; lean_object* v_tail_884_; uint8_t v___x_885_; 
v_key_883_ = lean_ctor_get(v_x_881_, 0);
v_tail_884_ = lean_ctor_get(v_x_881_, 2);
v___x_885_ = lean_name_eq(v_key_883_, v_a_880_);
if (v___x_885_ == 0)
{
v_x_881_ = v_tail_884_;
goto _start;
}
else
{
return v___x_885_;
}
}
else
{
uint8_t v___x_882_; 
v___x_882_ = 0;
return v___x_882_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg___boxed(lean_object* v_a_887_, lean_object* v_x_888_){
_start:
{
uint8_t v_res_889_; lean_object* v_r_890_; 
v_res_889_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_887_, v_x_888_);
lean_dec(v_x_888_);
lean_dec(v_a_887_);
v_r_890_ = lean_box(v_res_889_);
return v_r_890_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(lean_object* v_m_891_, lean_object* v_a_892_){
_start:
{
lean_object* v_buckets_893_; lean_object* v___x_894_; uint64_t v___y_896_; 
v_buckets_893_ = lean_ctor_get(v_m_891_, 1);
v___x_894_ = lean_array_get_size(v_buckets_893_);
if (lean_obj_tag(v_a_892_) == 0)
{
uint64_t v___x_910_; 
v___x_910_ = 1723ULL;
v___y_896_ = v___x_910_;
goto v___jp_895_;
}
else
{
uint64_t v_hash_911_; 
v_hash_911_ = lean_ctor_get_uint64(v_a_892_, sizeof(void*)*2);
v___y_896_ = v_hash_911_;
goto v___jp_895_;
}
v___jp_895_:
{
uint64_t v___x_897_; uint64_t v___x_898_; uint64_t v_fold_899_; uint64_t v___x_900_; uint64_t v___x_901_; uint64_t v___x_902_; size_t v___x_903_; size_t v___x_904_; size_t v___x_905_; size_t v___x_906_; size_t v___x_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v___x_897_ = 32ULL;
v___x_898_ = lean_uint64_shift_right(v___y_896_, v___x_897_);
v_fold_899_ = lean_uint64_xor(v___y_896_, v___x_898_);
v___x_900_ = 16ULL;
v___x_901_ = lean_uint64_shift_right(v_fold_899_, v___x_900_);
v___x_902_ = lean_uint64_xor(v_fold_899_, v___x_901_);
v___x_903_ = lean_uint64_to_usize(v___x_902_);
v___x_904_ = lean_usize_of_nat(v___x_894_);
v___x_905_ = ((size_t)1ULL);
v___x_906_ = lean_usize_sub(v___x_904_, v___x_905_);
v___x_907_ = lean_usize_land(v___x_903_, v___x_906_);
v___x_908_ = lean_array_uget_borrowed(v_buckets_893_, v___x_907_);
v___x_909_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_892_, v___x_908_);
return v___x_909_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg___boxed(lean_object* v_m_912_, lean_object* v_a_913_){
_start:
{
uint8_t v_res_914_; lean_object* v_r_915_; 
v_res_914_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_m_912_, v_a_913_);
lean_dec(v_a_913_);
lean_dec_ref(v_m_912_);
v_r_915_ = lean_box(v_res_914_);
return v_r_915_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(lean_object* v_a_916_, lean_object* v_b_917_, lean_object* v_x_918_){
_start:
{
if (!lean_is_scalar(v_x_918_))
{
lean_object* v_key_919_; lean_object* v_value_920_; lean_object* v_tail_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_933_; 
v_key_919_ = lean_ctor_get(v_x_918_, 0);
v_value_920_ = lean_ctor_get(v_x_918_, 1);
v_tail_921_ = lean_ctor_get(v_x_918_, 2);
v_isSharedCheck_933_ = !lean_is_exclusive(v_x_918_);
if (v_isSharedCheck_933_ == 0)
{
v___x_923_ = v_x_918_;
v_isShared_924_ = v_isSharedCheck_933_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_tail_921_);
lean_inc(v_value_920_);
lean_inc(v_key_919_);
lean_dec(v_x_918_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_933_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
uint8_t v___x_925_; 
v___x_925_ = lean_name_eq(v_key_919_, v_a_916_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_926_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_916_, v_b_917_, v_tail_921_);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 2, v___x_926_);
v___x_928_ = v___x_923_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_key_919_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_value_920_);
lean_ctor_set(v_reuseFailAlloc_929_, 2, v___x_926_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
else
{
lean_object* v___x_931_; 
lean_dec(v_value_920_);
lean_dec(v_key_919_);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v_b_917_);
lean_ctor_set(v___x_923_, 0, v_a_916_);
v___x_931_ = v___x_923_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_a_916_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_b_917_);
lean_ctor_set(v_reuseFailAlloc_932_, 2, v_tail_921_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
}
else
{
lean_dec(v_b_917_);
lean_dec(v_a_916_);
return v_x_918_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_934_, lean_object* v_x_935_){
_start:
{
if (!lean_is_scalar(v_x_935_))
{
lean_object* v_key_936_; lean_object* v_value_937_; lean_object* v_tail_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_964_; 
v_key_936_ = lean_ctor_get(v_x_935_, 0);
v_value_937_ = lean_ctor_get(v_x_935_, 1);
v_tail_938_ = lean_ctor_get(v_x_935_, 2);
v_isSharedCheck_964_ = !lean_is_exclusive(v_x_935_);
if (v_isSharedCheck_964_ == 0)
{
v___x_940_ = v_x_935_;
v_isShared_941_ = v_isSharedCheck_964_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_tail_938_);
lean_inc(v_value_937_);
lean_inc(v_key_936_);
lean_dec(v_x_935_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_964_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v___x_942_; uint64_t v___y_944_; 
v___x_942_ = lean_array_get_size(v_x_934_);
if (lean_obj_tag(v_key_936_) == 0)
{
uint64_t v___x_962_; 
v___x_962_ = 1723ULL;
v___y_944_ = v___x_962_;
goto v___jp_943_;
}
else
{
uint64_t v_hash_963_; 
v_hash_963_ = lean_ctor_get_uint64(v_key_936_, sizeof(void*)*2);
v___y_944_ = v_hash_963_;
goto v___jp_943_;
}
v___jp_943_:
{
uint64_t v___x_945_; uint64_t v___x_946_; uint64_t v_fold_947_; uint64_t v___x_948_; uint64_t v___x_949_; uint64_t v___x_950_; size_t v___x_951_; size_t v___x_952_; size_t v___x_953_; size_t v___x_954_; size_t v___x_955_; lean_object* v___x_956_; lean_object* v___x_958_; 
v___x_945_ = 32ULL;
v___x_946_ = lean_uint64_shift_right(v___y_944_, v___x_945_);
v_fold_947_ = lean_uint64_xor(v___y_944_, v___x_946_);
v___x_948_ = 16ULL;
v___x_949_ = lean_uint64_shift_right(v_fold_947_, v___x_948_);
v___x_950_ = lean_uint64_xor(v_fold_947_, v___x_949_);
v___x_951_ = lean_uint64_to_usize(v___x_950_);
v___x_952_ = lean_usize_of_nat(v___x_942_);
v___x_953_ = ((size_t)1ULL);
v___x_954_ = lean_usize_sub(v___x_952_, v___x_953_);
v___x_955_ = lean_usize_land(v___x_951_, v___x_954_);
v___x_956_ = lean_array_uget_borrowed(v_x_934_, v___x_955_);
lean_inc(v___x_956_);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 2, v___x_956_);
v___x_958_ = v___x_940_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_key_936_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v_value_937_);
lean_ctor_set(v_reuseFailAlloc_961_, 2, v___x_956_);
v___x_958_ = v_reuseFailAlloc_961_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_959_; 
v___x_959_ = lean_array_uset(v_x_934_, v___x_955_, v___x_958_);
v_x_934_ = v___x_959_;
v_x_935_ = v_tail_938_;
goto _start;
}
}
}
}
else
{
return v_x_934_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(lean_object* v_i_965_, lean_object* v_source_966_, lean_object* v_target_967_){
_start:
{
lean_object* v___x_968_; uint8_t v___x_969_; 
v___x_968_ = lean_array_get_size(v_source_966_);
v___x_969_ = lean_nat_dec_lt(v_i_965_, v___x_968_);
if (v___x_969_ == 0)
{
lean_dec_ref(v_source_966_);
lean_dec(v_i_965_);
return v_target_967_;
}
else
{
lean_object* v_xs_970_; lean_object* v_es_971_; lean_object* v___x_972_; lean_object* v_source_973_; lean_object* v_target_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
v_xs_970_ = lean_ensure_exclusive_array(v_source_966_);
v_es_971_ = lean_array_fget_borrowed(v_xs_970_, v_i_965_);
v___x_972_ = lean_box(0);
v_source_973_ = lean_array_fset_exclusive_no_dec(v_xs_970_, v_i_965_, v___x_972_);
v_target_974_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_target_967_, v_es_971_);
v___x_975_ = lean_unsigned_to_nat(1u);
v___x_976_ = lean_nat_add(v_i_965_, v___x_975_);
lean_dec(v_i_965_);
v_i_965_ = v___x_976_;
v_source_966_ = v_source_973_;
v_target_967_ = v_target_974_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(lean_object* v_data_978_){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v_nbuckets_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_979_ = lean_array_get_size(v_data_978_);
v___x_980_ = lean_unsigned_to_nat(2u);
v_nbuckets_981_ = lean_nat_mul(v___x_979_, v___x_980_);
v___x_982_ = lean_unsigned_to_nat(0u);
v___x_983_ = lean_box(0);
v___x_984_ = lean_mk_array(v_nbuckets_981_, v___x_983_);
v___x_985_ = lean_array_propagate_mark(v_data_978_, v___x_984_);
v___x_986_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v___x_982_, v_data_978_, v___x_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(lean_object* v_m_987_, lean_object* v_a_988_, lean_object* v_b_989_){
_start:
{
lean_object* v_size_990_; lean_object* v_buckets_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1037_; 
v_size_990_ = lean_ctor_get(v_m_987_, 0);
v_buckets_991_ = lean_ctor_get(v_m_987_, 1);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_m_987_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_993_ = v_m_987_;
v_isShared_994_ = v_isSharedCheck_1037_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_buckets_991_);
lean_inc(v_size_990_);
lean_dec(v_m_987_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1037_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; uint64_t v___y_997_; 
v___x_995_ = lean_array_get_size(v_buckets_991_);
if (lean_obj_tag(v_a_988_) == 0)
{
uint64_t v___x_1035_; 
v___x_1035_ = 1723ULL;
v___y_997_ = v___x_1035_;
goto v___jp_996_;
}
else
{
uint64_t v_hash_1036_; 
v_hash_1036_ = lean_ctor_get_uint64(v_a_988_, sizeof(void*)*2);
v___y_997_ = v_hash_1036_;
goto v___jp_996_;
}
v___jp_996_:
{
uint64_t v___x_998_; uint64_t v___x_999_; uint64_t v_fold_1000_; uint64_t v___x_1001_; uint64_t v___x_1002_; uint64_t v___x_1003_; size_t v___x_1004_; size_t v___x_1005_; size_t v___x_1006_; size_t v___x_1007_; size_t v___x_1008_; lean_object* v_bkt_1009_; uint8_t v___x_1010_; 
v___x_998_ = 32ULL;
v___x_999_ = lean_uint64_shift_right(v___y_997_, v___x_998_);
v_fold_1000_ = lean_uint64_xor(v___y_997_, v___x_999_);
v___x_1001_ = 16ULL;
v___x_1002_ = lean_uint64_shift_right(v_fold_1000_, v___x_1001_);
v___x_1003_ = lean_uint64_xor(v_fold_1000_, v___x_1002_);
v___x_1004_ = lean_uint64_to_usize(v___x_1003_);
v___x_1005_ = lean_usize_of_nat(v___x_995_);
v___x_1006_ = ((size_t)1ULL);
v___x_1007_ = lean_usize_sub(v___x_1005_, v___x_1006_);
v___x_1008_ = lean_usize_land(v___x_1004_, v___x_1007_);
v_bkt_1009_ = lean_array_uget_borrowed(v_buckets_991_, v___x_1008_);
v___x_1010_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_988_, v_bkt_1009_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v_size_x27_1012_; lean_object* v___x_1013_; lean_object* v_buckets_x27_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1011_ = lean_unsigned_to_nat(1u);
v_size_x27_1012_ = lean_nat_add(v_size_990_, v___x_1011_);
lean_dec(v_size_990_);
lean_inc(v_bkt_1009_);
v___x_1013_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1013_, 0, v_a_988_);
lean_ctor_set(v___x_1013_, 1, v_b_989_);
lean_ctor_set(v___x_1013_, 2, v_bkt_1009_);
v_buckets_x27_1014_ = lean_array_uset(v_buckets_991_, v___x_1008_, v___x_1013_);
v___x_1015_ = lean_unsigned_to_nat(4u);
v___x_1016_ = lean_nat_mul(v_size_x27_1012_, v___x_1015_);
v___x_1017_ = lean_unsigned_to_nat(3u);
v___x_1018_ = lean_nat_div(v___x_1016_, v___x_1017_);
lean_dec(v___x_1016_);
v___x_1019_ = lean_array_get_size(v_buckets_x27_1014_);
v___x_1020_ = lean_nat_dec_le(v___x_1018_, v___x_1019_);
lean_dec(v___x_1018_);
if (v___x_1020_ == 0)
{
lean_object* v_val_1021_; lean_object* v___x_1023_; 
v_val_1021_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_buckets_x27_1014_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v_val_1021_);
lean_ctor_set(v___x_993_, 0, v_size_x27_1012_);
v___x_1023_ = v___x_993_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v_size_x27_1012_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_val_1021_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
else
{
lean_object* v___x_1026_; 
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v_buckets_x27_1014_);
lean_ctor_set(v___x_993_, 0, v_size_x27_1012_);
v___x_1026_ = v___x_993_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_size_x27_1012_);
lean_ctor_set(v_reuseFailAlloc_1027_, 1, v_buckets_x27_1014_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
else
{
lean_object* v___x_1028_; lean_object* v_buckets_x27_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1033_; 
lean_inc(v_bkt_1009_);
v___x_1028_ = lean_box(0);
v_buckets_x27_1029_ = lean_array_uset(v_buckets_991_, v___x_1008_, v___x_1028_);
v___x_1030_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_988_, v_b_989_, v_bkt_1009_);
v___x_1031_ = lean_array_uset(v_buckets_x27_1029_, v___x_1008_, v___x_1030_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v___x_1031_);
v___x_1033_ = v___x_993_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_size_990_);
lean_ctor_set(v_reuseFailAlloc_1034_, 1, v___x_1031_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
return v___x_1033_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(lean_object* v_r_1038_, lean_object* v_a_1039_){
_start:
{
lean_object* v_cv_1041_; lean_object* v_ctors_1042_; uint8_t v_isRec_1043_; uint8_t v_isUnsafe_1044_; lean_object* v_numIndices_1045_; lean_object* v_numNested_1046_; lean_object* v_numParams_1047_; lean_object* v_all_1048_; uint8_t v_isImpredicative_1049_; uint8_t v_isK_1050_; uint8_t v_hasProjections_1051_; uint8_t v_hasEta_1052_; uint8_t v_hasLargeElim_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1108_; 
v_cv_1041_ = lean_ctor_get(v_r_1038_, 0);
v_ctors_1042_ = lean_ctor_get(v_r_1038_, 1);
v_isRec_1043_ = lean_ctor_get_uint8(v_r_1038_, sizeof(void*)*6);
v_isUnsafe_1044_ = lean_ctor_get_uint8(v_r_1038_, sizeof(void*)*6 + 1);
v_numIndices_1045_ = lean_ctor_get(v_r_1038_, 2);
v_numNested_1046_ = lean_ctor_get(v_r_1038_, 3);
v_numParams_1047_ = lean_ctor_get(v_r_1038_, 4);
v_all_1048_ = lean_ctor_get(v_r_1038_, 5);
v_isImpredicative_1049_ = lean_ctor_get_uint8(v_r_1038_, sizeof(void*)*6 + 2);
v_isK_1050_ = lean_ctor_get_uint8(v_r_1038_, sizeof(void*)*6 + 3);
v_hasProjections_1051_ = lean_ctor_get_uint8(v_r_1038_, sizeof(void*)*6 + 4);
v_hasEta_1052_ = lean_ctor_get_uint8(v_r_1038_, sizeof(void*)*6 + 5);
v_hasLargeElim_1053_ = lean_ctor_get_uint8(v_r_1038_, sizeof(void*)*6 + 6);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_r_1038_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1055_ = v_r_1038_;
v_isShared_1056_ = v_isSharedCheck_1108_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_all_1048_);
lean_inc(v_numParams_1047_);
lean_inc(v_numNested_1046_);
lean_inc(v_numIndices_1045_);
lean_inc(v_ctors_1042_);
lean_inc(v_cv_1041_);
lean_dec(v_r_1038_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1108_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v___y_1057_; uint8_t v___y_1058_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1041_, v_a_1039_);
v___y_1057_ = _res.v0;
v___y_1058_ = _res.v1;
}
if (v___y_1058_ == 0)
{
lean_object* v_fst_1059_; lean_object* v_snd_1060_; lean_object* v___y_1061_; uint8_t v___y_1062_; 
v_fst_1059_ = lean_ctor_get(v___y_1057_, 0);
lean_inc(v_fst_1059_);
v_snd_1060_ = lean_ctor_get(v___y_1057_, 1);
lean_inc(v_snd_1060_);
lean_dec(v___y_1057_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1048_, v_snd_1060_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
lean_object* v_fst_1063_; lean_object* v_snd_1064_; lean_object* v___y_1065_; uint8_t v___y_1066_; 
v_fst_1063_ = lean_ctor_get(v___y_1061_, 0);
lean_inc(v_fst_1063_);
v_snd_1064_ = lean_ctor_get(v___y_1061_, 1);
lean_inc(v_snd_1064_);
lean_dec(v___y_1061_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_ctors_1042_, v_snd_1064_);
v___y_1065_ = _res.v0;
v___y_1066_ = _res.v1;
}
if (v___y_1066_ == 0)
{
lean_object* v_snd_1067_; lean_object* v_fst_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1104_; 
v_snd_1067_ = lean_ctor_get(v___y_1065_, 1);
v_fst_1068_ = lean_ctor_get(v___y_1065_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v___y_1065_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1070_ = v___y_1065_;
v_isShared_1071_ = v_isSharedCheck_1104_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_snd_1067_);
lean_inc(v_fst_1068_);
lean_dec(v___y_1065_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1104_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v_name_1072_; lean_object* v_names_1073_; lean_object* v_levels_1074_; lean_object* v_exprs_1075_; lean_object* v_constMap_1076_; lean_object* v_constOrder_1077_; lean_object* v_lineNo_1078_; lean_object* v___x_1080_; 
v_name_1072_ = lean_ctor_get(v_fst_1059_, 0);
lean_inc(v_name_1072_);
v_names_1073_ = lean_ctor_get(v_snd_1067_, 0);
v_levels_1074_ = lean_ctor_get(v_snd_1067_, 1);
v_exprs_1075_ = lean_ctor_get(v_snd_1067_, 2);
v_constMap_1076_ = lean_ctor_get(v_snd_1067_, 3);
v_constOrder_1077_ = lean_ctor_get(v_snd_1067_, 4);
v_lineNo_1078_ = lean_ctor_get(v_snd_1067_, 5);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 5, v_numNested_1046_);
lean_ctor_set(v___x_1055_, 4, v_fst_1068_);
lean_ctor_set(v___x_1055_, 3, v_fst_1063_);
lean_ctor_set(v___x_1055_, 1, v_numParams_1047_);
lean_ctor_set(v___x_1055_, 0, v_fst_1059_);
v___x_1080_ = v___x_1055_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_fst_1059_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v_numParams_1047_);
lean_ctor_set(v_reuseFailAlloc_1103_, 2, v_numIndices_1045_);
lean_ctor_set(v_reuseFailAlloc_1103_, 3, v_fst_1063_);
lean_ctor_set(v_reuseFailAlloc_1103_, 4, v_fst_1068_);
lean_ctor_set(v_reuseFailAlloc_1103_, 5, v_numNested_1046_);
lean_ctor_set_uint8(v_reuseFailAlloc_1103_, sizeof(void*)*6, v_isRec_1043_);
lean_ctor_set_uint8(v_reuseFailAlloc_1103_, sizeof(void*)*6 + 1, v_isUnsafe_1044_);
lean_ctor_set_uint8(v_reuseFailAlloc_1103_, sizeof(void*)*6 + 2, v_isImpredicative_1049_);
lean_ctor_set_uint8(v_reuseFailAlloc_1103_, sizeof(void*)*6 + 3, v_isK_1050_);
lean_ctor_set_uint8(v_reuseFailAlloc_1103_, sizeof(void*)*6 + 4, v_hasProjections_1051_);
lean_ctor_set_uint8(v_reuseFailAlloc_1103_, sizeof(void*)*6 + 5, v_hasEta_1052_);
lean_ctor_set_uint8(v_reuseFailAlloc_1103_, sizeof(void*)*6 + 6, v_hasLargeElim_1053_);
v___x_1080_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1081_; lean_object* v_names_1083_; lean_object* v_levels_1084_; lean_object* v_exprs_1085_; lean_object* v_constMap_1086_; lean_object* v_constOrder_1087_; lean_object* v_lineNo_1088_; uint8_t v___x_1097_; 
v___x_1081_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
v___x_1097_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1076_, v_name_1072_);
if (v___x_1097_ == 0)
{
lean_inc(v_lineNo_1078_);
lean_inc_ref(v_constOrder_1077_);
lean_inc_ref(v_constMap_1076_);
lean_inc_ref(v_exprs_1075_);
lean_inc_ref(v_levels_1074_);
lean_inc_ref(v_names_1073_);
lean_dec(v_snd_1067_);
v_names_1083_ = v_names_1073_;
v_levels_1084_ = v_levels_1074_;
v_exprs_1085_ = v_exprs_1075_;
v_constMap_1086_ = v_constMap_1076_;
v_constOrder_1087_ = v_constOrder_1077_;
v_lineNo_1088_ = v_lineNo_1078_;
goto v___jp_1082_;
}
else
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___y_1101_; uint8_t v___y_1102_; 
lean_dec_ref_known(v___x_1081_, 1);
lean_del_object(v___x_1070_);
v___x_1098_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1099_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1072_, v___x_1097_);
v___x_1100_ = lean_string_append(v___x_1098_, v___x_1099_);
lean_dec_ref(v___x_1099_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1100_, v_snd_1067_);
v___y_1101_ = _res.v0;
v___y_1102_ = _res.v1;
}
lean_dec(v_snd_1067_);
lean_dec_ref(v___x_1100_);
struct lean_results_1 _res = {v___y_1101_, v___y_1102_};
return _res;
}
v___jp_1082_:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1094_; 
v___x_1089_ = lean_box(0);
lean_inc(v_name_1072_);
v___x_1090_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1086_, v_name_1072_, v___x_1081_);
v___x_1091_ = lean_array_push(v_constOrder_1087_, v_name_1072_);
v___x_1092_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1092_, 0, v_names_1083_);
lean_ctor_set(v___x_1092_, 1, v_levels_1084_);
lean_ctor_set(v___x_1092_, 2, v_exprs_1085_);
lean_ctor_set(v___x_1092_, 3, v___x_1090_);
lean_ctor_set(v___x_1092_, 4, v___x_1091_);
lean_ctor_set(v___x_1092_, 5, v_lineNo_1088_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 1, v___x_1092_);
lean_ctor_set(v___x_1070_, 0, v___x_1089_);
v___x_1094_ = v___x_1070_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1089_);
lean_ctor_set(v_reuseFailAlloc_1096_, 1, v___x_1092_);
v___x_1094_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
uint8_t v_tag_1095_; 
v_tag_1095_ = 0;
struct lean_results_1 _res = {v___x_1094_, v_tag_1095_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1105_; 
lean_dec(v_fst_1063_);
lean_dec(v_fst_1059_);
lean_del_object(v___x_1055_);
lean_dec(v_numParams_1047_);
lean_dec(v_numNested_1046_);
lean_dec(v_numIndices_1045_);
v_tag_1105_ = 1;
struct lean_results_1 _res = {v___y_1065_, v_tag_1105_};
return _res;
}
}
else
{
uint8_t v_tag_1106_; 
lean_dec(v_fst_1059_);
lean_del_object(v___x_1055_);
lean_dec(v_numParams_1047_);
lean_dec(v_numNested_1046_);
lean_dec(v_numIndices_1045_);
lean_dec(v_ctors_1042_);
v_tag_1106_ = 1;
struct lean_results_1 _res = {v___y_1061_, v_tag_1106_};
return _res;
}
}
else
{
uint8_t v_tag_1107_; 
lean_del_object(v___x_1055_);
lean_dec(v_all_1048_);
lean_dec(v_numParams_1047_);
lean_dec(v_numNested_1046_);
lean_dec(v_numIndices_1045_);
lean_dec(v_ctors_1042_);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___y_1057_, v_tag_1107_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType___boxed(lean_object* v_r_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_){
_start:
{
lean_object* v_res_1112_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_r_1109_, v_a_1110_);
v_res_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1112_, 0, _res.v0);
}
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0(lean_object* v_00_u03b2_1113_, lean_object* v_m_1114_, lean_object* v_a_1115_, lean_object* v_b_1116_){
_start:
{
lean_object* v___x_1117_; 
v___x_1117_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_m_1114_, v_a_1115_, v_b_1116_);
return v___x_1117_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(lean_object* v_00_u03b2_1118_, lean_object* v_m_1119_, lean_object* v_a_1120_){
_start:
{
uint8_t v___x_1121_; 
v___x_1121_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_m_1119_, v_a_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___boxed(lean_object* v_00_u03b2_1122_, lean_object* v_m_1123_, lean_object* v_a_1124_){
_start:
{
uint8_t v_res_1125_; lean_object* v_r_1126_; 
v_res_1125_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(v_00_u03b2_1122_, v_m_1123_, v_a_1124_);
lean_dec(v_a_1124_);
lean_dec_ref(v_m_1123_);
v_r_1126_ = lean_box(v_res_1125_);
return v_r_1126_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(lean_object* v_00_u03b2_1127_, lean_object* v_a_1128_, lean_object* v_x_1129_){
_start:
{
uint8_t v___x_1130_; 
v___x_1130_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_1128_, v_x_1129_);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1131_, lean_object* v_a_1132_, lean_object* v_x_1133_){
_start:
{
uint8_t v_res_1134_; lean_object* v_r_1135_; 
v_res_1134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(v_00_u03b2_1131_, v_a_1132_, v_x_1133_);
lean_dec(v_x_1133_);
lean_dec(v_a_1132_);
v_r_1135_ = lean_box(v_res_1134_);
return v_r_1135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1(lean_object* v_00_u03b2_1136_, lean_object* v_data_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_data_1137_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2(lean_object* v_00_u03b2_1139_, lean_object* v_a_1140_, lean_object* v_b_1141_, lean_object* v_x_1142_){
_start:
{
lean_object* v___x_1143_; 
v___x_1143_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_1140_, v_b_1141_, v_x_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1144_, lean_object* v_i_1145_, lean_object* v_source_1146_, lean_object* v_target_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v_i_1145_, v_source_1146_, v_target_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1149_, lean_object* v_x_1150_, lean_object* v_x_1151_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1150_, v_x_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(lean_object* v_r_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v___y_1157_; lean_object* v___y_1158_; lean_object* v_names_1159_; lean_object* v_levels_1160_; lean_object* v_exprs_1161_; lean_object* v_constMap_1162_; lean_object* v_constOrder_1163_; lean_object* v_lineNo_1164_; lean_object* v_cv_1171_; uint8_t v_isUnsafe_1172_; lean_object* v_numFields_1173_; lean_object* v_numParams_1174_; lean_object* v_cidx_1175_; lean_object* v_induct_1176_; lean_object* v___x_1178_; uint8_t v_isShared_1179_; uint8_t v_isSharedCheck_1215_; 
v_cv_1171_ = lean_ctor_get(v_r_1153_, 0);
v_isUnsafe_1172_ = lean_ctor_get_uint8(v_r_1153_, sizeof(void*)*5);
v_numFields_1173_ = lean_ctor_get(v_r_1153_, 1);
v_numParams_1174_ = lean_ctor_get(v_r_1153_, 2);
v_cidx_1175_ = lean_ctor_get(v_r_1153_, 3);
v_induct_1176_ = lean_ctor_get(v_r_1153_, 4);
v_isSharedCheck_1215_ = !lean_is_exclusive(v_r_1153_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1178_ = v_r_1153_;
v_isShared_1179_ = v_isSharedCheck_1215_;
goto v_resetjp_1177_;
}
else
{
lean_inc(v_induct_1176_);
lean_inc(v_cidx_1175_);
lean_inc(v_numParams_1174_);
lean_inc(v_numFields_1173_);
lean_inc(v_cv_1171_);
lean_dec(v_r_1153_);
v___x_1178_ = lean_box(0);
v_isShared_1179_ = v_isSharedCheck_1215_;
goto v_resetjp_1177_;
}
v___jp_1156_:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; uint8_t v_tag_1170_; 
v___x_1165_ = lean_box(0);
lean_inc(v___y_1157_);
v___x_1166_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1162_, v___y_1157_, v___y_1158_);
v___x_1167_ = lean_array_push(v_constOrder_1163_, v___y_1157_);
v___x_1168_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1168_, 0, v_names_1159_);
lean_ctor_set(v___x_1168_, 1, v_levels_1160_);
lean_ctor_set(v___x_1168_, 2, v_exprs_1161_);
lean_ctor_set(v___x_1168_, 3, v___x_1166_);
lean_ctor_set(v___x_1168_, 4, v___x_1167_);
lean_ctor_set(v___x_1168_, 5, v_lineNo_1164_);
v___x_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1165_);
lean_ctor_set(v___x_1169_, 1, v___x_1168_);
v_tag_1170_ = 0;
struct lean_results_1 _res = {v___x_1169_, v_tag_1170_};
return _res;
}
v_resetjp_1177_:
{
lean_object* v___y_1180_; uint8_t v___y_1181_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1171_, v_a_1154_);
v___y_1180_ = _res.v0;
v___y_1181_ = _res.v1;
}
if (v___y_1181_ == 0)
{
lean_object* v_fst_1182_; lean_object* v_snd_1183_; lean_object* v_fst_1185_; lean_object* v_snd_1186_; lean_object* v_names_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v_fst_1182_ = lean_ctor_get(v___y_1180_, 0);
lean_inc(v_fst_1182_);
v_snd_1183_ = lean_ctor_get(v___y_1180_, 1);
lean_inc(v_snd_1183_);
lean_dec(v___y_1180_);
v_names_1204_ = lean_ctor_get(v_snd_1183_, 0);
v___x_1205_ = lean_array_get_size(v_names_1204_);
v___x_1206_ = lean_nat_dec_lt(v_induct_1176_, v___x_1205_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___y_1210_; uint8_t v___y_1211_; uint8_t v_tag_1212_; 
lean_dec(v_fst_1182_);
lean_del_object(v___x_1178_);
lean_dec(v_cidx_1175_);
lean_dec(v_numParams_1174_);
lean_dec(v_numFields_1173_);
v___x_1207_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1208_ = l_Nat_reprFast(v_induct_1176_);
lean_dec(v_induct_1176_);
v___x_1209_ = lean_string_append(v___x_1207_, v___x_1208_);
lean_dec_ref(v___x_1208_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1209_, v_snd_1183_);
v___y_1210_ = _res.v0;
v___y_1211_ = _res.v1;
}
lean_dec(v_snd_1183_);
lean_dec_ref(v___x_1209_);
v_tag_1212_ = 1;
struct lean_results_1 _res = {v___y_1210_, v_tag_1212_};
return _res;
}
else
{
lean_object* v___x_1213_; 
v___x_1213_ = lean_array_fget(v_names_1204_, v_induct_1176_);
lean_dec(v_induct_1176_);
v_fst_1185_ = v___x_1213_;
v_snd_1186_ = v_snd_1183_;
goto v___jp_1184_;
}
v___jp_1184_:
{
lean_object* v_name_1187_; lean_object* v_names_1188_; lean_object* v_levels_1189_; lean_object* v_exprs_1190_; lean_object* v_constMap_1191_; lean_object* v_constOrder_1192_; lean_object* v_lineNo_1193_; lean_object* v___x_1195_; 
v_name_1187_ = lean_ctor_get(v_fst_1182_, 0);
lean_inc(v_name_1187_);
v_names_1188_ = lean_ctor_get(v_snd_1186_, 0);
v_levels_1189_ = lean_ctor_get(v_snd_1186_, 1);
v_exprs_1190_ = lean_ctor_get(v_snd_1186_, 2);
v_constMap_1191_ = lean_ctor_get(v_snd_1186_, 3);
v_constOrder_1192_ = lean_ctor_get(v_snd_1186_, 4);
v_lineNo_1193_ = lean_ctor_get(v_snd_1186_, 5);
if (v_isShared_1179_ == 0)
{
lean_ctor_set(v___x_1178_, 4, v_numFields_1173_);
lean_ctor_set(v___x_1178_, 3, v_numParams_1174_);
lean_ctor_set(v___x_1178_, 2, v_cidx_1175_);
lean_ctor_set(v___x_1178_, 1, v_fst_1185_);
lean_ctor_set(v___x_1178_, 0, v_fst_1182_);
v___x_1195_ = v___x_1178_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1203_; 
v_reuseFailAlloc_1203_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1203_, 0, v_fst_1182_);
lean_ctor_set(v_reuseFailAlloc_1203_, 1, v_fst_1185_);
lean_ctor_set(v_reuseFailAlloc_1203_, 2, v_cidx_1175_);
lean_ctor_set(v_reuseFailAlloc_1203_, 3, v_numParams_1174_);
lean_ctor_set(v_reuseFailAlloc_1203_, 4, v_numFields_1173_);
lean_ctor_set_uint8(v_reuseFailAlloc_1203_, sizeof(void*)*5, v_isUnsafe_1172_);
v___x_1195_ = v_reuseFailAlloc_1203_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
lean_object* v___x_1196_; uint8_t v___x_1197_; 
v___x_1196_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
v___x_1197_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1191_, v_name_1187_);
if (v___x_1197_ == 0)
{
lean_inc(v_lineNo_1193_);
lean_inc_ref(v_constOrder_1192_);
lean_inc_ref(v_constMap_1191_);
lean_inc_ref(v_exprs_1190_);
lean_inc_ref(v_levels_1189_);
lean_inc_ref(v_names_1188_);
lean_dec_ref(v_snd_1186_);
v___y_1157_ = v_name_1187_;
v___y_1158_ = v___x_1196_;
v_names_1159_ = v_names_1188_;
v_levels_1160_ = v_levels_1189_;
v_exprs_1161_ = v_exprs_1190_;
v_constMap_1162_ = v_constMap_1191_;
v_constOrder_1163_ = v_constOrder_1192_;
v_lineNo_1164_ = v_lineNo_1193_;
goto v___jp_1156_;
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___y_1201_; uint8_t v___y_1202_; 
lean_dec_ref_known(v___x_1196_, 1);
v___x_1198_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1199_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1187_, v___x_1197_);
v___x_1200_ = lean_string_append(v___x_1198_, v___x_1199_);
lean_dec_ref(v___x_1199_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1200_, v_snd_1186_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
lean_dec_ref(v_snd_1186_);
lean_dec_ref(v___x_1200_);
struct lean_results_1 _res = {v___y_1201_, v___y_1202_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1214_; 
lean_del_object(v___x_1178_);
lean_dec(v_induct_1176_);
lean_dec(v_cidx_1175_);
lean_dec(v_numParams_1174_);
lean_dec(v_numFields_1173_);
v_tag_1214_ = 1;
struct lean_results_1 _res = {v___y_1180_, v_tag_1214_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor___boxed(lean_object* v_r_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
lean_object* v_res_1219_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_r_1216_, v_a_1217_);
v_res_1219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1219_, 0, _res.v0);
}
return v_res_1219_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(lean_object* v_x_1220_, lean_object* v_x_1221_, lean_object* v___y_1222_){
_start:
{
if (!lean_is_scalar(v_x_1220_))
{
lean_object* v_head_1227_; lean_object* v_tail_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1275_; 
v_head_1227_ = lean_ctor_get(v_x_1220_, 0);
v_tail_1228_ = lean_ctor_get(v_x_1220_, 1);
v_isSharedCheck_1275_ = !lean_is_exclusive(v_x_1220_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1230_ = v_x_1220_;
v_isShared_1231_ = v_isSharedCheck_1275_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_tail_1228_);
lean_inc(v_head_1227_);
lean_dec(v_x_1220_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1275_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v_ctor_1232_; lean_object* v_nfields_1233_; lean_object* v_rhs_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1274_; 
v_ctor_1232_ = lean_ctor_get(v_head_1227_, 0);
v_nfields_1233_ = lean_ctor_get(v_head_1227_, 1);
v_rhs_1234_ = lean_ctor_get(v_head_1227_, 2);
v_isSharedCheck_1274_ = !lean_is_exclusive(v_head_1227_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1236_ = v_head_1227_;
v_isShared_1237_ = v_isSharedCheck_1274_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_rhs_1234_);
lean_inc(v_nfields_1233_);
lean_inc(v_ctor_1232_);
lean_dec(v_head_1227_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1274_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___y_1239_; lean_object* v_fst_1240_; lean_object* v_snd_1241_; lean_object* v_fst_1251_; lean_object* v_snd_1252_; lean_object* v_exprs_1253_; lean_object* v_names_1263_; lean_object* v_exprs_1264_; lean_object* v___x_1265_; uint8_t v___x_1266_; 
v_names_1263_ = lean_ctor_get(v___y_1222_, 0);
v_exprs_1264_ = lean_ctor_get(v___y_1222_, 2);
v___x_1265_ = lean_array_get_size(v_names_1263_);
v___x_1266_ = lean_nat_dec_lt(v_ctor_1232_, v___x_1265_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___y_1270_; uint8_t v___y_1271_; uint8_t v_tag_1272_; 
lean_del_object(v___x_1236_);
lean_dec(v_rhs_1234_);
lean_dec(v_nfields_1233_);
lean_del_object(v___x_1230_);
lean_dec(v_tail_1228_);
lean_dec(v_x_1221_);
v___x_1267_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1268_ = l_Nat_reprFast(v_ctor_1232_);
lean_dec(v_ctor_1232_);
v___x_1269_ = lean_string_append(v___x_1267_, v___x_1268_);
lean_dec_ref(v___x_1268_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1269_, v___y_1222_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
lean_dec_ref(v___y_1222_);
lean_dec_ref(v___x_1269_);
v_tag_1272_ = 1;
struct lean_results_1 _res = {v___y_1270_, v_tag_1272_};
return _res;
}
else
{
lean_object* v___x_1273_; 
lean_inc_ref(v_exprs_1264_);
v___x_1273_ = lean_array_fget(v_names_1263_, v_ctor_1232_);
lean_dec(v_ctor_1232_);
v_fst_1251_ = v___x_1273_;
v_snd_1252_ = v___y_1222_;
v_exprs_1253_ = v_exprs_1264_;
goto v___jp_1250_;
}
v___jp_1238_:
{
lean_object* v___x_1243_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 2, v_fst_1240_);
lean_ctor_set(v___x_1236_, 0, v___y_1239_);
v___x_1243_ = v___x_1236_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___y_1239_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_nfields_1233_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_fst_1240_);
v___x_1243_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
lean_object* v___x_1245_; 
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 1, v_x_1221_);
lean_ctor_set(v___x_1230_, 0, v___x_1243_);
v___x_1245_ = v___x_1230_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_x_1221_);
v___x_1245_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
v_x_1220_ = v_tail_1228_;
v_x_1221_ = v___x_1245_;
v___y_1222_ = v_snd_1241_;
goto _start;
}
}
}
v___jp_1250_:
{
lean_object* v___x_1254_; uint8_t v___x_1255_; 
v___x_1254_ = lean_array_get_size(v_exprs_1253_);
v___x_1255_ = lean_nat_dec_lt(v_rhs_1234_, v___x_1254_);
if (v___x_1255_ == 0)
{
lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___y_1259_; uint8_t v___y_1260_; uint8_t v_tag_1261_; 
lean_dec_ref(v_exprs_1253_);
lean_dec(v_fst_1251_);
lean_del_object(v___x_1236_);
lean_dec(v_nfields_1233_);
lean_del_object(v___x_1230_);
lean_dec(v_tail_1228_);
lean_dec(v_x_1221_);
v___x_1256_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1257_ = l_Nat_reprFast(v_rhs_1234_);
lean_dec(v_rhs_1234_);
v___x_1258_ = lean_string_append(v___x_1256_, v___x_1257_);
lean_dec_ref(v___x_1257_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1258_, v_snd_1252_);
v___y_1259_ = _res.v0;
v___y_1260_ = _res.v1;
}
lean_dec_ref(v_snd_1252_);
lean_dec_ref(v___x_1258_);
v_tag_1261_ = 1;
struct lean_results_1 _res = {v___y_1259_, v_tag_1261_};
return _res;
}
else
{
lean_object* v___x_1262_; 
v___x_1262_ = lean_array_fget(v_exprs_1253_, v_rhs_1234_);
lean_dec(v_rhs_1234_);
lean_dec_ref(v_exprs_1253_);
v___y_1239_ = v_fst_1251_;
v_fst_1240_ = v___x_1262_;
v_snd_1241_ = v_snd_1252_;
goto v___jp_1238_;
}
}
}
}
}
else
{
lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v_tag_1226_; 
v___x_1224_ = l_List_reverse___redArg(v_x_1221_);
v___x_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1224_);
lean_ctor_set(v___x_1225_, 1, v___y_1222_);
v_tag_1226_ = 0;
struct lean_results_1 _res = {v___x_1225_, v_tag_1226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0___boxed(lean_object* v_x_1276_, lean_object* v_x_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v_res_1280_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_x_1276_, v_x_1277_, v___y_1278_);
v_res_1280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1280_, 0, _res.v0);
}
return v_res_1280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(lean_object* v_r_1281_, lean_object* v_a_1282_){
_start:
{
lean_object* v_cv_1284_; uint8_t v_isUnsafe_1285_; uint8_t v_k_1286_; lean_object* v_numIndices_1287_; lean_object* v_numMinors_1288_; lean_object* v_numMotives_1289_; lean_object* v_numParams_1290_; lean_object* v_rules_1291_; lean_object* v_all_1292_; lean_object* v___x_1294_; uint8_t v_isShared_1295_; uint8_t v_isSharedCheck_1348_; 
v_cv_1284_ = lean_ctor_get(v_r_1281_, 0);
v_isUnsafe_1285_ = lean_ctor_get_uint8(v_r_1281_, sizeof(void*)*7);
v_k_1286_ = lean_ctor_get_uint8(v_r_1281_, sizeof(void*)*7 + 1);
v_numIndices_1287_ = lean_ctor_get(v_r_1281_, 1);
v_numMinors_1288_ = lean_ctor_get(v_r_1281_, 2);
v_numMotives_1289_ = lean_ctor_get(v_r_1281_, 3);
v_numParams_1290_ = lean_ctor_get(v_r_1281_, 4);
v_rules_1291_ = lean_ctor_get(v_r_1281_, 5);
v_all_1292_ = lean_ctor_get(v_r_1281_, 6);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_r_1281_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1294_ = v_r_1281_;
v_isShared_1295_ = v_isSharedCheck_1348_;
goto v_resetjp_1293_;
}
else
{
lean_inc(v_all_1292_);
lean_inc(v_rules_1291_);
lean_inc(v_numParams_1290_);
lean_inc(v_numMotives_1289_);
lean_inc(v_numMinors_1288_);
lean_inc(v_numIndices_1287_);
lean_inc(v_cv_1284_);
lean_dec(v_r_1281_);
v___x_1294_ = lean_box(0);
v_isShared_1295_ = v_isSharedCheck_1348_;
goto v_resetjp_1293_;
}
v_resetjp_1293_:
{
lean_object* v___y_1296_; uint8_t v___y_1297_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1284_, v_a_1282_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
lean_object* v_fst_1298_; lean_object* v_snd_1299_; lean_object* v___x_1300_; lean_object* v___y_1301_; uint8_t v___y_1302_; 
v_fst_1298_ = lean_ctor_get(v___y_1296_, 0);
lean_inc(v_fst_1298_);
v_snd_1299_ = lean_ctor_get(v___y_1296_, 1);
lean_inc(v_snd_1299_);
lean_dec(v___y_1296_);
v___x_1300_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_rules_1291_, v___x_1300_, v_snd_1299_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
if (v___y_1302_ == 0)
{
lean_object* v_fst_1303_; lean_object* v_snd_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; 
v_fst_1303_ = lean_ctor_get(v___y_1301_, 0);
lean_inc(v_fst_1303_);
v_snd_1304_ = lean_ctor_get(v___y_1301_, 1);
lean_inc(v_snd_1304_);
lean_dec(v___y_1301_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1292_, v_snd_1304_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
if (v___y_1306_ == 0)
{
lean_object* v_snd_1307_; lean_object* v_fst_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1344_; 
v_snd_1307_ = lean_ctor_get(v___y_1305_, 1);
v_fst_1308_ = lean_ctor_get(v___y_1305_, 0);
v_isSharedCheck_1344_ = !lean_is_exclusive(v___y_1305_);
if (v_isSharedCheck_1344_ == 0)
{
v___x_1310_ = v___y_1305_;
v_isShared_1311_ = v_isSharedCheck_1344_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_snd_1307_);
lean_inc(v_fst_1308_);
lean_dec(v___y_1305_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1344_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_name_1312_; lean_object* v_names_1313_; lean_object* v_levels_1314_; lean_object* v_exprs_1315_; lean_object* v_constMap_1316_; lean_object* v_constOrder_1317_; lean_object* v_lineNo_1318_; lean_object* v___x_1320_; 
v_name_1312_ = lean_ctor_get(v_fst_1298_, 0);
lean_inc(v_name_1312_);
v_names_1313_ = lean_ctor_get(v_snd_1307_, 0);
v_levels_1314_ = lean_ctor_get(v_snd_1307_, 1);
v_exprs_1315_ = lean_ctor_get(v_snd_1307_, 2);
v_constMap_1316_ = lean_ctor_get(v_snd_1307_, 3);
v_constOrder_1317_ = lean_ctor_get(v_snd_1307_, 4);
v_lineNo_1318_ = lean_ctor_get(v_snd_1307_, 5);
if (v_isShared_1295_ == 0)
{
lean_ctor_set(v___x_1294_, 6, v_fst_1303_);
lean_ctor_set(v___x_1294_, 5, v_numMinors_1288_);
lean_ctor_set(v___x_1294_, 4, v_numMotives_1289_);
lean_ctor_set(v___x_1294_, 3, v_numIndices_1287_);
lean_ctor_set(v___x_1294_, 2, v_numParams_1290_);
lean_ctor_set(v___x_1294_, 1, v_fst_1308_);
lean_ctor_set(v___x_1294_, 0, v_fst_1298_);
v___x_1320_ = v___x_1294_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_fst_1298_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_fst_1308_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_numParams_1290_);
lean_ctor_set(v_reuseFailAlloc_1343_, 3, v_numIndices_1287_);
lean_ctor_set(v_reuseFailAlloc_1343_, 4, v_numMotives_1289_);
lean_ctor_set(v_reuseFailAlloc_1343_, 5, v_numMinors_1288_);
lean_ctor_set(v_reuseFailAlloc_1343_, 6, v_fst_1303_);
v___x_1320_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
lean_object* v___x_1321_; lean_object* v_names_1323_; lean_object* v_levels_1324_; lean_object* v_exprs_1325_; lean_object* v_constMap_1326_; lean_object* v_constOrder_1327_; lean_object* v_lineNo_1328_; uint8_t v___x_1337_; 
lean_ctor_set_uint8(v___x_1320_, sizeof(void*)*7, v_k_1286_);
lean_ctor_set_uint8(v___x_1320_, sizeof(void*)*7 + 1, v_isUnsafe_1285_);
v___x_1321_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
v___x_1337_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1316_, v_name_1312_);
if (v___x_1337_ == 0)
{
lean_inc(v_lineNo_1318_);
lean_inc_ref(v_constOrder_1317_);
lean_inc_ref(v_constMap_1316_);
lean_inc_ref(v_exprs_1315_);
lean_inc_ref(v_levels_1314_);
lean_inc_ref(v_names_1313_);
lean_dec(v_snd_1307_);
v_names_1323_ = v_names_1313_;
v_levels_1324_ = v_levels_1314_;
v_exprs_1325_ = v_exprs_1315_;
v_constMap_1326_ = v_constMap_1316_;
v_constOrder_1327_ = v_constOrder_1317_;
v_lineNo_1328_ = v_lineNo_1318_;
goto v___jp_1322_;
}
else
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; 
lean_dec_ref_known(v___x_1321_, 1);
lean_del_object(v___x_1310_);
v___x_1338_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1339_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1312_, v___x_1337_);
v___x_1340_ = lean_string_append(v___x_1338_, v___x_1339_);
lean_dec_ref(v___x_1339_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1340_, v_snd_1307_);
v___y_1341_ = _res.v0;
v___y_1342_ = _res.v1;
}
lean_dec(v_snd_1307_);
lean_dec_ref(v___x_1340_);
struct lean_results_1 _res = {v___y_1341_, v___y_1342_};
return _res;
}
v___jp_1322_:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1334_; 
v___x_1329_ = lean_box(0);
lean_inc(v_name_1312_);
v___x_1330_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1326_, v_name_1312_, v___x_1321_);
v___x_1331_ = lean_array_push(v_constOrder_1327_, v_name_1312_);
v___x_1332_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1332_, 0, v_names_1323_);
lean_ctor_set(v___x_1332_, 1, v_levels_1324_);
lean_ctor_set(v___x_1332_, 2, v_exprs_1325_);
lean_ctor_set(v___x_1332_, 3, v___x_1330_);
lean_ctor_set(v___x_1332_, 4, v___x_1331_);
lean_ctor_set(v___x_1332_, 5, v_lineNo_1328_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 1, v___x_1332_);
lean_ctor_set(v___x_1310_, 0, v___x_1329_);
v___x_1334_ = v___x_1310_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1329_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v___x_1332_);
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
}
}
else
{
uint8_t v_tag_1345_; 
lean_dec(v_fst_1303_);
lean_dec(v_fst_1298_);
lean_del_object(v___x_1294_);
lean_dec(v_numParams_1290_);
lean_dec(v_numMotives_1289_);
lean_dec(v_numMinors_1288_);
lean_dec(v_numIndices_1287_);
v_tag_1345_ = 1;
struct lean_results_1 _res = {v___y_1305_, v_tag_1345_};
return _res;
}
}
else
{
uint8_t v_tag_1346_; 
lean_dec(v_fst_1298_);
lean_del_object(v___x_1294_);
lean_dec(v_all_1292_);
lean_dec(v_numParams_1290_);
lean_dec(v_numMotives_1289_);
lean_dec(v_numMinors_1288_);
lean_dec(v_numIndices_1287_);
v_tag_1346_ = 1;
struct lean_results_1 _res = {v___y_1301_, v_tag_1346_};
return _res;
}
}
else
{
uint8_t v_tag_1347_; 
lean_del_object(v___x_1294_);
lean_dec(v_all_1292_);
lean_dec(v_rules_1291_);
lean_dec(v_numParams_1290_);
lean_dec(v_numMotives_1289_);
lean_dec(v_numMinors_1288_);
lean_dec(v_numIndices_1287_);
v_tag_1347_ = 1;
struct lean_results_1 _res = {v___y_1296_, v_tag_1347_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec___boxed(lean_object* v_r_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_){
_start:
{
lean_object* v_res_1352_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_r_1349_, v_a_1350_);
v_res_1352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1352_, 0, _res.v0);
}
return v_res_1352_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(lean_object* v_as_1353_, lean_object* v___y_1354_){
_start:
{
if (!lean_is_scalar(v_as_1353_))
{
lean_object* v_head_1359_; lean_object* v_tail_1360_; lean_object* v___y_1361_; uint8_t v___y_1362_; 
v_head_1359_ = lean_ctor_get(v_as_1353_, 0);
lean_inc(v_head_1359_);
v_tail_1360_ = lean_ctor_get(v_as_1353_, 1);
lean_inc(v_tail_1360_);
lean_dec_ref_known(v_as_1353_, 2);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_head_1359_, v___y_1354_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
lean_object* v_snd_1363_; 
v_snd_1363_ = lean_ctor_get(v___y_1361_, 1);
lean_inc(v_snd_1363_);
lean_dec(v___y_1361_);
v_as_1353_ = v_tail_1360_;
v___y_1354_ = v_snd_1363_;
goto _start;
}
else
{
lean_dec(v_tail_1360_);
struct lean_results_1 _res = {v___y_1361_, v___y_1362_};
return _res;
}
}
else
{
lean_object* v___x_1356_; lean_object* v___x_1357_; uint8_t v_tag_1358_; 
v___x_1356_ = lean_box(0);
v___x_1357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1356_);
lean_ctor_set(v___x_1357_, 1, v___y_1354_);
v_tag_1358_ = 0;
struct lean_results_1 _res = {v___x_1357_, v_tag_1358_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1___boxed(lean_object* v_as_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_res_1369_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_as_1366_, v___y_1367_);
v_res_1369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1369_, 0, _res.v0);
}
return v_res_1369_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(lean_object* v_as_1370_, lean_object* v___y_1371_){
_start:
{
if (!lean_is_scalar(v_as_1370_))
{
lean_object* v_head_1376_; lean_object* v_tail_1377_; lean_object* v___y_1378_; uint8_t v___y_1379_; 
v_head_1376_ = lean_ctor_get(v_as_1370_, 0);
lean_inc(v_head_1376_);
v_tail_1377_ = lean_ctor_get(v_as_1370_, 1);
lean_inc(v_tail_1377_);
lean_dec_ref_known(v_as_1370_, 2);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_head_1376_, v___y_1371_);
v___y_1378_ = _res.v0;
v___y_1379_ = _res.v1;
}
if (v___y_1379_ == 0)
{
lean_object* v_snd_1380_; 
v_snd_1380_ = lean_ctor_get(v___y_1378_, 1);
lean_inc(v_snd_1380_);
lean_dec(v___y_1378_);
v_as_1370_ = v_tail_1377_;
v___y_1371_ = v_snd_1380_;
goto _start;
}
else
{
lean_dec(v_tail_1377_);
struct lean_results_1 _res = {v___y_1378_, v___y_1379_};
return _res;
}
}
else
{
lean_object* v___x_1373_; lean_object* v___x_1374_; uint8_t v_tag_1375_; 
v___x_1373_ = lean_box(0);
v___x_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1374_, 0, v___x_1373_);
lean_ctor_set(v___x_1374_, 1, v___y_1371_);
v_tag_1375_ = 0;
struct lean_results_1 _res = {v___x_1374_, v_tag_1375_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0___boxed(lean_object* v_as_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
lean_object* v_res_1386_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_as_1383_, v___y_1384_);
v_res_1386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1386_, 0, _res.v0);
}
return v_res_1386_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(lean_object* v_as_1387_, lean_object* v___y_1388_){
_start:
{
if (!lean_is_scalar(v_as_1387_))
{
lean_object* v_head_1393_; lean_object* v_tail_1394_; lean_object* v___y_1395_; uint8_t v___y_1396_; 
v_head_1393_ = lean_ctor_get(v_as_1387_, 0);
lean_inc(v_head_1393_);
v_tail_1394_ = lean_ctor_get(v_as_1387_, 1);
lean_inc(v_tail_1394_);
lean_dec_ref_known(v_as_1387_, 2);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_head_1393_, v___y_1388_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
if (v___y_1396_ == 0)
{
lean_object* v_snd_1397_; 
v_snd_1397_ = lean_ctor_get(v___y_1395_, 1);
lean_inc(v_snd_1397_);
lean_dec(v___y_1395_);
v_as_1387_ = v_tail_1394_;
v___y_1388_ = v_snd_1397_;
goto _start;
}
else
{
lean_dec(v_tail_1394_);
struct lean_results_1 _res = {v___y_1395_, v___y_1396_};
return _res;
}
}
else
{
lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v_tag_1392_; 
v___x_1390_ = lean_box(0);
v___x_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1390_);
lean_ctor_set(v___x_1391_, 1, v___y_1388_);
v_tag_1392_ = 0;
struct lean_results_1 _res = {v___x_1391_, v_tag_1392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2___boxed(lean_object* v_as_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_){
_start:
{
lean_object* v_res_1403_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_as_1400_, v___y_1401_);
v_res_1403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1403_, 0, _res.v0);
}
return v_res_1403_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(lean_object* v_x_1413_, lean_object* v_a_1414_){
_start:
{
lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v_names_1419_; lean_object* v_levels_1420_; lean_object* v_exprs_1421_; lean_object* v_constMap_1422_; lean_object* v_constOrder_1423_; lean_object* v_lineNo_1424_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v_names_1434_; lean_object* v_levels_1435_; lean_object* v_exprs_1436_; lean_object* v_constMap_1437_; lean_object* v_constOrder_1438_; lean_object* v_lineNo_1439_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v_names_1449_; lean_object* v_levels_1450_; lean_object* v_exprs_1451_; lean_object* v_constMap_1452_; lean_object* v_constOrder_1453_; lean_object* v_lineNo_1454_; lean_object* v___y_1462_; lean_object* v___y_1463_; lean_object* v_names_1464_; lean_object* v_levels_1465_; lean_object* v_exprs_1466_; lean_object* v_constMap_1467_; lean_object* v_constOrder_1468_; lean_object* v_lineNo_1469_; 
switch(lean_ptr_tag(v_x_1413_))
{
case 0:
{
lean_object* v_cv_1476_; uint8_t v_isUnsafe_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1522_; 
v_cv_1476_ = lean_ctor_get(v_x_1413_, 0);
v_isUnsafe_1477_ = lean_ctor_get_uint8(v_x_1413_, sizeof(void*)*1);
v_isSharedCheck_1522_ = !lean_is_exclusive(v_x_1413_);
if (v_isSharedCheck_1522_ == 0)
{
v___x_1479_ = v_x_1413_;
v_isShared_1480_ = v_isSharedCheck_1522_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_cv_1476_);
lean_dec(v_x_1413_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1522_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v___y_1481_; uint8_t v___y_1482_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1476_, v_a_1414_);
v___y_1481_ = _res.v0;
v___y_1482_ = _res.v1;
}
if (v___y_1482_ == 0)
{
lean_object* v_fst_1483_; lean_object* v_snd_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1520_; 
v_fst_1483_ = lean_ctor_get(v___y_1481_, 0);
v_snd_1484_ = lean_ctor_get(v___y_1481_, 1);
v_isSharedCheck_1520_ = !lean_is_exclusive(v___y_1481_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1486_ = v___y_1481_;
v_isShared_1487_ = v_isSharedCheck_1520_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_snd_1484_);
lean_inc(v_fst_1483_);
lean_dec(v___y_1481_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1520_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v_name_1488_; lean_object* v_names_1489_; lean_object* v_levels_1490_; lean_object* v_exprs_1491_; lean_object* v_constMap_1492_; lean_object* v_constOrder_1493_; lean_object* v_lineNo_1494_; lean_object* v___x_1496_; 
v_name_1488_ = lean_ctor_get(v_fst_1483_, 0);
lean_inc(v_name_1488_);
v_names_1489_ = lean_ctor_get(v_snd_1484_, 0);
v_levels_1490_ = lean_ctor_get(v_snd_1484_, 1);
v_exprs_1491_ = lean_ctor_get(v_snd_1484_, 2);
v_constMap_1492_ = lean_ctor_get(v_snd_1484_, 3);
v_constOrder_1493_ = lean_ctor_get(v_snd_1484_, 4);
v_lineNo_1494_ = lean_ctor_get(v_snd_1484_, 5);
if (v_isShared_1480_ == 0)
{
lean_ctor_set(v___x_1479_, 0, v_fst_1483_);
v___x_1496_ = v___x_1479_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v_fst_1483_);
lean_ctor_set_uint8(v_reuseFailAlloc_1519_, sizeof(void*)*1, v_isUnsafe_1477_);
v___x_1496_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_object* v___x_1497_; lean_object* v_names_1499_; lean_object* v_levels_1500_; lean_object* v_exprs_1501_; lean_object* v_constMap_1502_; lean_object* v_constOrder_1503_; lean_object* v_lineNo_1504_; uint8_t v___x_1513_; 
v___x_1497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1496_);
v___x_1513_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1492_, v_name_1488_);
if (v___x_1513_ == 0)
{
lean_inc(v_lineNo_1494_);
lean_inc_ref(v_constOrder_1493_);
lean_inc_ref(v_constMap_1492_);
lean_inc_ref(v_exprs_1491_);
lean_inc_ref(v_levels_1490_);
lean_inc_ref(v_names_1489_);
lean_dec(v_snd_1484_);
v_names_1499_ = v_names_1489_;
v_levels_1500_ = v_levels_1490_;
v_exprs_1501_ = v_exprs_1491_;
v_constMap_1502_ = v_constMap_1492_;
v_constOrder_1503_ = v_constOrder_1493_;
v_lineNo_1504_ = v_lineNo_1494_;
goto v___jp_1498_;
}
else
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
lean_dec_ref_known(v___x_1497_, 1);
lean_del_object(v___x_1486_);
v___x_1514_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1515_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1488_, v___x_1513_);
v___x_1516_ = lean_string_append(v___x_1514_, v___x_1515_);
lean_dec_ref(v___x_1515_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1516_, v_snd_1484_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
lean_dec(v_snd_1484_);
lean_dec_ref(v___x_1516_);
struct lean_results_1 _res = {v___y_1517_, v___y_1518_};
return _res;
}
v___jp_1498_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1510_; 
v___x_1505_ = lean_box(0);
lean_inc(v_name_1488_);
v___x_1506_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1502_, v_name_1488_, v___x_1497_);
v___x_1507_ = lean_array_push(v_constOrder_1503_, v_name_1488_);
v___x_1508_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1508_, 0, v_names_1499_);
lean_ctor_set(v___x_1508_, 1, v_levels_1500_);
lean_ctor_set(v___x_1508_, 2, v_exprs_1501_);
lean_ctor_set(v___x_1508_, 3, v___x_1506_);
lean_ctor_set(v___x_1508_, 4, v___x_1507_);
lean_ctor_set(v___x_1508_, 5, v_lineNo_1504_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 1, v___x_1508_);
lean_ctor_set(v___x_1486_, 0, v___x_1505_);
v___x_1510_ = v___x_1486_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1512_; 
v_reuseFailAlloc_1512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1512_, 0, v___x_1505_);
lean_ctor_set(v_reuseFailAlloc_1512_, 1, v___x_1508_);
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
}
}
else
{
uint8_t v_tag_1521_; 
lean_del_object(v___x_1479_);
v_tag_1521_ = 1;
struct lean_results_1 _res = {v___y_1481_, v_tag_1521_};
return _res;
}
}
}
case 1:
{
lean_object* v_cv_1523_; lean_object* v_value_1524_; lean_object* v_hints_1525_; lean_object* v_safety_1526_; lean_object* v_all_1527_; lean_object* v___y_1528_; uint8_t v___y_1529_; 
v_cv_1523_ = lean_ctor_get(v_x_1413_, 0);
lean_inc_ref(v_cv_1523_);
v_value_1524_ = lean_ctor_get(v_x_1413_, 1);
lean_inc(v_value_1524_);
v_hints_1525_ = lean_ctor_get(v_x_1413_, 2);
lean_inc(v_hints_1525_);
v_safety_1526_ = lean_ctor_get(v_x_1413_, 3);
lean_inc_ref(v_safety_1526_);
v_all_1527_ = lean_ctor_get(v_x_1413_, 4);
lean_inc(v_all_1527_);
lean_dec_ref_known(v_x_1413_, 5);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1523_, v_a_1414_);
v___y_1528_ = _res.v0;
v___y_1529_ = _res.v1;
}
if (v___y_1529_ == 0)
{
lean_object* v_fst_1530_; lean_object* v_snd_1531_; lean_object* v___y_1533_; uint8_t v___y_1534_; lean_object* v_fst_1535_; lean_object* v_snd_1536_; lean_object* v___y_1558_; uint8_t v_safety_1559_; lean_object* v___y_1560_; lean_object* v___y_1572_; 
v_fst_1530_ = lean_ctor_get(v___y_1528_, 0);
lean_inc(v_fst_1530_);
v_snd_1531_ = lean_ctor_get(v___y_1528_, 1);
lean_inc(v_snd_1531_);
lean_dec(v___y_1528_);
if (!lean_is_scalar(v_hints_1525_))
{
lean_object* v_n_1589_; uint32_t v___x_1590_; lean_object* v___x_1591_; 
v_n_1589_ = lean_ctor_get(v_hints_1525_, 0);
lean_inc(v_n_1589_);
lean_dec_ref_known(v_hints_1525_, 1);
v___x_1590_ = lean_uint32_of_nat(v_n_1589_);
lean_dec(v_n_1589_);
v___x_1591_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_1591_, 0, v___x_1590_);
v___y_1572_ = v___x_1591_;
goto v___jp_1571_;
}
else
switch(lean_unbox(v_hints_1525_))
{
case 0:
{
lean_object* v___x_1587_; 
v___x_1587_ = lean_box(1);
v___y_1572_ = v___x_1587_;
goto v___jp_1571_;
}
case 1:
{
lean_object* v___x_1588_; 
v___x_1588_ = lean_box(0);
v___y_1572_ = v___x_1588_;
goto v___jp_1571_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1532_:
{
lean_object* v___y_1537_; uint8_t v___y_1538_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1527_, v_snd_1536_);
v___y_1537_ = _res.v0;
v___y_1538_ = _res.v1;
}
if (v___y_1538_ == 0)
{
lean_object* v_snd_1539_; lean_object* v_fst_1540_; lean_object* v_name_1541_; lean_object* v_names_1542_; lean_object* v_levels_1543_; lean_object* v_exprs_1544_; lean_object* v_constMap_1545_; lean_object* v_constOrder_1546_; lean_object* v_lineNo_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; 
v_snd_1539_ = lean_ctor_get(v___y_1537_, 1);
lean_inc(v_snd_1539_);
v_fst_1540_ = lean_ctor_get(v___y_1537_, 0);
lean_inc(v_fst_1540_);
lean_dec(v___y_1537_);
v_name_1541_ = lean_ctor_get(v_fst_1530_, 0);
lean_inc(v_name_1541_);
v_names_1542_ = lean_ctor_get(v_snd_1539_, 0);
v_levels_1543_ = lean_ctor_get(v_snd_1539_, 1);
v_exprs_1544_ = lean_ctor_get(v_snd_1539_, 2);
v_constMap_1545_ = lean_ctor_get(v_snd_1539_, 3);
v_constOrder_1546_ = lean_ctor_get(v_snd_1539_, 4);
v_lineNo_1547_ = lean_ctor_get(v_snd_1539_, 5);
v___x_1548_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1548_, 0, v_fst_1530_);
lean_ctor_set(v___x_1548_, 1, v_fst_1535_);
lean_ctor_set(v___x_1548_, 2, v___y_1533_);
lean_ctor_set(v___x_1548_, 3, v_fst_1540_);
lean_ctor_set_uint8(v___x_1548_, sizeof(void*)*4, v___y_1534_);
v___x_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1548_);
v___x_1550_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1545_, v_name_1541_);
if (v___x_1550_ == 0)
{
lean_inc(v_lineNo_1547_);
lean_inc_ref(v_constOrder_1546_);
lean_inc_ref(v_constMap_1545_);
lean_inc_ref(v_exprs_1544_);
lean_inc_ref(v_levels_1543_);
lean_inc_ref(v_names_1542_);
lean_dec(v_snd_1539_);
v___y_1447_ = v_name_1541_;
v___y_1448_ = v___x_1549_;
v_names_1449_ = v_names_1542_;
v_levels_1450_ = v_levels_1543_;
v_exprs_1451_ = v_exprs_1544_;
v_constMap_1452_ = v_constMap_1545_;
v_constOrder_1453_ = v_constOrder_1546_;
v_lineNo_1454_ = v_lineNo_1547_;
goto v___jp_1446_;
}
else
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___y_1554_; uint8_t v___y_1555_; 
lean_dec_ref_known(v___x_1549_, 1);
v___x_1551_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1552_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1541_, v___x_1550_);
v___x_1553_ = lean_string_append(v___x_1551_, v___x_1552_);
lean_dec_ref(v___x_1552_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1553_, v_snd_1539_);
v___y_1554_ = _res.v0;
v___y_1555_ = _res.v1;
}
lean_dec(v_snd_1539_);
lean_dec_ref(v___x_1553_);
struct lean_results_1 _res = {v___y_1554_, v___y_1555_};
return _res;
}
}
else
{
uint8_t v_tag_1556_; 
lean_dec_ref(v_fst_1535_);
lean_dec(v___y_1533_);
lean_dec(v_fst_1530_);
v_tag_1556_ = 1;
struct lean_results_1 _res = {v___y_1537_, v_tag_1556_};
return _res;
}
}
v___jp_1557_:
{
lean_object* v_exprs_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; 
v_exprs_1561_ = lean_ctor_get(v___y_1560_, 2);
v___x_1562_ = lean_array_get_size(v_exprs_1561_);
v___x_1563_ = lean_nat_dec_lt(v_value_1524_, v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; uint8_t v_tag_1569_; 
lean_dec(v___y_1558_);
lean_dec(v_fst_1530_);
lean_dec(v_all_1527_);
v___x_1564_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1565_ = l_Nat_reprFast(v_value_1524_);
lean_dec(v_value_1524_);
v___x_1566_ = lean_string_append(v___x_1564_, v___x_1565_);
lean_dec_ref(v___x_1565_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1566_, v___y_1560_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
lean_dec_ref(v___y_1560_);
lean_dec_ref(v___x_1566_);
v_tag_1569_ = 1;
struct lean_results_1 _res = {v___y_1567_, v_tag_1569_};
return _res;
}
else
{
lean_object* v___x_1570_; 
v___x_1570_ = lean_array_fget(v_exprs_1561_, v_value_1524_);
lean_dec(v_value_1524_);
v___y_1533_ = v___y_1558_;
v___y_1534_ = v_safety_1559_;
v_fst_1535_ = v___x_1570_;
v_snd_1536_ = v___y_1560_;
goto v___jp_1532_;
}
}
v___jp_1571_:
{
lean_object* v___x_1573_; uint8_t v___x_1574_; 
v___x_1573_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__0));
v___x_1574_ = lean_string_dec_eq(v_safety_1526_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; uint8_t v___x_1576_; 
v___x_1575_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__1));
v___x_1576_ = lean_string_dec_eq(v_safety_1526_, v___x_1575_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; uint8_t v___x_1578_; 
v___x_1577_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__2));
v___x_1578_ = lean_string_dec_eq(v_safety_1526_, v___x_1577_);
if (v___x_1578_ == 0)
{
lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___y_1581_; uint8_t v___y_1582_; uint8_t v_tag_1583_; 
lean_dec(v___y_1572_);
lean_dec(v_fst_1530_);
lean_dec(v_all_1527_);
lean_dec(v_value_1524_);
v___x_1579_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__3));
v___x_1580_ = lean_string_append(v___x_1579_, v_safety_1526_);
lean_dec_ref(v_safety_1526_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1580_, v_snd_1531_);
v___y_1581_ = _res.v0;
v___y_1582_ = _res.v1;
}
lean_dec(v_snd_1531_);
lean_dec_ref(v___x_1580_);
v_tag_1583_ = 1;
struct lean_results_1 _res = {v___y_1581_, v_tag_1583_};
return _res;
}
else
{
uint8_t v___x_1584_; 
lean_dec_ref(v_safety_1526_);
v___x_1584_ = 2;
v___y_1558_ = v___y_1572_;
v_safety_1559_ = v___x_1584_;
v___y_1560_ = v_snd_1531_;
goto v___jp_1557_;
}
}
else
{
uint8_t v___x_1585_; 
lean_dec_ref(v_safety_1526_);
v___x_1585_ = 1;
v___y_1558_ = v___y_1572_;
v_safety_1559_ = v___x_1585_;
v___y_1560_ = v_snd_1531_;
goto v___jp_1557_;
}
}
else
{
uint8_t v___x_1586_; 
lean_dec_ref(v_safety_1526_);
v___x_1586_ = 0;
v___y_1558_ = v___y_1572_;
v_safety_1559_ = v___x_1586_;
v___y_1560_ = v_snd_1531_;
goto v___jp_1557_;
}
}
}
else
{
uint8_t v_tag_1592_; 
lean_dec(v_all_1527_);
lean_dec_ref(v_safety_1526_);
lean_dec(v_hints_1525_);
lean_dec(v_value_1524_);
v_tag_1592_ = 1;
struct lean_results_1 _res = {v___y_1528_, v_tag_1592_};
return _res;
}
}
case 2:
{
lean_object* v_cv_1593_; lean_object* v_value_1594_; lean_object* v_all_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1639_; 
v_cv_1593_ = lean_ctor_get(v_x_1413_, 0);
v_value_1594_ = lean_ctor_get(v_x_1413_, 1);
v_all_1595_ = lean_ctor_get(v_x_1413_, 2);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_x_1413_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1597_ = v_x_1413_;
v_isShared_1598_ = v_isSharedCheck_1639_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_all_1595_);
lean_inc(v_value_1594_);
lean_inc(v_cv_1593_);
lean_dec(v_x_1413_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1639_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___y_1599_; uint8_t v___y_1600_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1593_, v_a_1414_);
v___y_1599_ = _res.v0;
v___y_1600_ = _res.v1;
}
if (v___y_1600_ == 0)
{
lean_object* v_fst_1601_; lean_object* v_snd_1602_; lean_object* v_fst_1604_; lean_object* v_snd_1605_; lean_object* v_exprs_1628_; lean_object* v___x_1629_; uint8_t v___x_1630_; 
v_fst_1601_ = lean_ctor_get(v___y_1599_, 0);
lean_inc(v_fst_1601_);
v_snd_1602_ = lean_ctor_get(v___y_1599_, 1);
lean_inc(v_snd_1602_);
lean_dec(v___y_1599_);
v_exprs_1628_ = lean_ctor_get(v_snd_1602_, 2);
v___x_1629_ = lean_array_get_size(v_exprs_1628_);
v___x_1630_ = lean_nat_dec_lt(v_value_1594_, v___x_1629_);
if (v___x_1630_ == 0)
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___y_1634_; uint8_t v___y_1635_; uint8_t v_tag_1636_; 
lean_dec(v_fst_1601_);
lean_del_object(v___x_1597_);
lean_dec(v_all_1595_);
v___x_1631_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1632_ = l_Nat_reprFast(v_value_1594_);
lean_dec(v_value_1594_);
v___x_1633_ = lean_string_append(v___x_1631_, v___x_1632_);
lean_dec_ref(v___x_1632_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1633_, v_snd_1602_);
v___y_1634_ = _res.v0;
v___y_1635_ = _res.v1;
}
lean_dec(v_snd_1602_);
lean_dec_ref(v___x_1633_);
v_tag_1636_ = 1;
struct lean_results_1 _res = {v___y_1634_, v_tag_1636_};
return _res;
}
else
{
lean_object* v___x_1637_; 
v___x_1637_ = lean_array_fget(v_exprs_1628_, v_value_1594_);
lean_dec(v_value_1594_);
v_fst_1604_ = v___x_1637_;
v_snd_1605_ = v_snd_1602_;
goto v___jp_1603_;
}
v___jp_1603_:
{
lean_object* v___y_1606_; uint8_t v___y_1607_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1595_, v_snd_1605_);
v___y_1606_ = _res.v0;
v___y_1607_ = _res.v1;
}
if (v___y_1607_ == 0)
{
lean_object* v_snd_1608_; lean_object* v_fst_1609_; lean_object* v_name_1610_; lean_object* v_names_1611_; lean_object* v_levels_1612_; lean_object* v_exprs_1613_; lean_object* v_constMap_1614_; lean_object* v_constOrder_1615_; lean_object* v_lineNo_1616_; lean_object* v___x_1618_; 
v_snd_1608_ = lean_ctor_get(v___y_1606_, 1);
lean_inc(v_snd_1608_);
v_fst_1609_ = lean_ctor_get(v___y_1606_, 0);
lean_inc(v_fst_1609_);
lean_dec(v___y_1606_);
v_name_1610_ = lean_ctor_get(v_fst_1601_, 0);
lean_inc(v_name_1610_);
v_names_1611_ = lean_ctor_get(v_snd_1608_, 0);
v_levels_1612_ = lean_ctor_get(v_snd_1608_, 1);
v_exprs_1613_ = lean_ctor_get(v_snd_1608_, 2);
v_constMap_1614_ = lean_ctor_get(v_snd_1608_, 3);
v_constOrder_1615_ = lean_ctor_get(v_snd_1608_, 4);
v_lineNo_1616_ = lean_ctor_get(v_snd_1608_, 5);
if (v_isShared_1598_ == 0)
{
lean_ctor_set_tag(v___x_1597_, 0);
lean_ctor_set(v___x_1597_, 2, v_fst_1609_);
lean_ctor_set(v___x_1597_, 1, v_fst_1604_);
lean_ctor_set(v___x_1597_, 0, v_fst_1601_);
v___x_1618_ = v___x_1597_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v_fst_1601_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_fst_1604_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_fst_1609_);
v___x_1618_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1619_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1618_);
v___x_1620_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1614_, v_name_1610_);
if (v___x_1620_ == 0)
{
lean_inc(v_lineNo_1616_);
lean_inc_ref(v_constOrder_1615_);
lean_inc_ref(v_constMap_1614_);
lean_inc_ref(v_exprs_1613_);
lean_inc_ref(v_levels_1612_);
lean_inc_ref(v_names_1611_);
lean_dec(v_snd_1608_);
v___y_1432_ = v_name_1610_;
v___y_1433_ = v___x_1619_;
v_names_1434_ = v_names_1611_;
v_levels_1435_ = v_levels_1612_;
v_exprs_1436_ = v_exprs_1613_;
v_constMap_1437_ = v_constMap_1614_;
v_constOrder_1438_ = v_constOrder_1615_;
v_lineNo_1439_ = v_lineNo_1616_;
goto v___jp_1431_;
}
else
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___y_1624_; uint8_t v___y_1625_; 
lean_dec_ref_known(v___x_1619_, 1);
v___x_1621_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1622_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1610_, v___x_1620_);
v___x_1623_ = lean_string_append(v___x_1621_, v___x_1622_);
lean_dec_ref(v___x_1622_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1623_, v_snd_1608_);
v___y_1624_ = _res.v0;
v___y_1625_ = _res.v1;
}
lean_dec(v_snd_1608_);
lean_dec_ref(v___x_1623_);
struct lean_results_1 _res = {v___y_1624_, v___y_1625_};
return _res;
}
}
}
else
{
uint8_t v_tag_1627_; 
lean_dec_ref(v_fst_1604_);
lean_dec(v_fst_1601_);
lean_del_object(v___x_1597_);
v_tag_1627_ = 1;
struct lean_results_1 _res = {v___y_1606_, v_tag_1627_};
return _res;
}
}
}
else
{
uint8_t v_tag_1638_; 
lean_del_object(v___x_1597_);
lean_dec(v_all_1595_);
lean_dec(v_value_1594_);
v_tag_1638_ = 1;
struct lean_results_1 _res = {v___y_1599_, v_tag_1638_};
return _res;
}
}
}
case 3:
{
lean_object* v_cv_1640_; lean_object* v_value_1641_; uint8_t v_isUnsafe_1642_; lean_object* v_all_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1687_; 
v_cv_1640_ = lean_ctor_get(v_x_1413_, 0);
v_value_1641_ = lean_ctor_get(v_x_1413_, 1);
v_isUnsafe_1642_ = lean_ctor_get_uint8(v_x_1413_, sizeof(void*)*3);
v_all_1643_ = lean_ctor_get(v_x_1413_, 2);
v_isSharedCheck_1687_ = !lean_is_exclusive(v_x_1413_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1645_ = v_x_1413_;
v_isShared_1646_ = v_isSharedCheck_1687_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_all_1643_);
lean_inc(v_value_1641_);
lean_inc(v_cv_1640_);
lean_dec(v_x_1413_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1687_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v___y_1647_; uint8_t v___y_1648_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1640_, v_a_1414_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
lean_object* v_fst_1649_; lean_object* v_snd_1650_; lean_object* v_fst_1652_; lean_object* v_snd_1653_; lean_object* v_exprs_1676_; lean_object* v___x_1677_; uint8_t v___x_1678_; 
v_fst_1649_ = lean_ctor_get(v___y_1647_, 0);
lean_inc(v_fst_1649_);
v_snd_1650_ = lean_ctor_get(v___y_1647_, 1);
lean_inc(v_snd_1650_);
lean_dec(v___y_1647_);
v_exprs_1676_ = lean_ctor_get(v_snd_1650_, 2);
v___x_1677_ = lean_array_get_size(v_exprs_1676_);
v___x_1678_ = lean_nat_dec_lt(v_value_1641_, v___x_1677_);
if (v___x_1678_ == 0)
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___y_1682_; uint8_t v___y_1683_; uint8_t v_tag_1684_; 
lean_dec(v_fst_1649_);
lean_del_object(v___x_1645_);
lean_dec(v_all_1643_);
v___x_1679_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1680_ = l_Nat_reprFast(v_value_1641_);
lean_dec(v_value_1641_);
v___x_1681_ = lean_string_append(v___x_1679_, v___x_1680_);
lean_dec_ref(v___x_1680_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1681_, v_snd_1650_);
v___y_1682_ = _res.v0;
v___y_1683_ = _res.v1;
}
lean_dec(v_snd_1650_);
lean_dec_ref(v___x_1681_);
v_tag_1684_ = 1;
struct lean_results_1 _res = {v___y_1682_, v_tag_1684_};
return _res;
}
else
{
lean_object* v___x_1685_; 
v___x_1685_ = lean_array_fget(v_exprs_1676_, v_value_1641_);
lean_dec(v_value_1641_);
v_fst_1652_ = v___x_1685_;
v_snd_1653_ = v_snd_1650_;
goto v___jp_1651_;
}
v___jp_1651_:
{
lean_object* v___y_1654_; uint8_t v___y_1655_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1643_, v_snd_1653_);
v___y_1654_ = _res.v0;
v___y_1655_ = _res.v1;
}
if (v___y_1655_ == 0)
{
lean_object* v_snd_1656_; lean_object* v_fst_1657_; lean_object* v_name_1658_; lean_object* v_names_1659_; lean_object* v_levels_1660_; lean_object* v_exprs_1661_; lean_object* v_constMap_1662_; lean_object* v_constOrder_1663_; lean_object* v_lineNo_1664_; lean_object* v___x_1666_; 
v_snd_1656_ = lean_ctor_get(v___y_1654_, 1);
lean_inc(v_snd_1656_);
v_fst_1657_ = lean_ctor_get(v___y_1654_, 0);
lean_inc(v_fst_1657_);
lean_dec(v___y_1654_);
v_name_1658_ = lean_ctor_get(v_fst_1649_, 0);
lean_inc(v_name_1658_);
v_names_1659_ = lean_ctor_get(v_snd_1656_, 0);
v_levels_1660_ = lean_ctor_get(v_snd_1656_, 1);
v_exprs_1661_ = lean_ctor_get(v_snd_1656_, 2);
v_constMap_1662_ = lean_ctor_get(v_snd_1656_, 3);
v_constOrder_1663_ = lean_ctor_get(v_snd_1656_, 4);
v_lineNo_1664_ = lean_ctor_get(v_snd_1656_, 5);
if (v_isShared_1646_ == 0)
{
lean_ctor_set_tag(v___x_1645_, 0);
lean_ctor_set(v___x_1645_, 2, v_fst_1657_);
lean_ctor_set(v___x_1645_, 1, v_fst_1652_);
lean_ctor_set(v___x_1645_, 0, v_fst_1649_);
v___x_1666_ = v___x_1645_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v_fst_1649_);
lean_ctor_set(v_reuseFailAlloc_1674_, 1, v_fst_1652_);
lean_ctor_set(v_reuseFailAlloc_1674_, 2, v_fst_1657_);
lean_ctor_set_uint8(v_reuseFailAlloc_1674_, sizeof(void*)*3, v_isUnsafe_1642_);
v___x_1666_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
lean_object* v___x_1667_; uint8_t v___x_1668_; 
v___x_1667_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1666_);
v___x_1668_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1662_, v_name_1658_);
if (v___x_1668_ == 0)
{
lean_inc(v_lineNo_1664_);
lean_inc_ref(v_constOrder_1663_);
lean_inc_ref(v_constMap_1662_);
lean_inc_ref(v_exprs_1661_);
lean_inc_ref(v_levels_1660_);
lean_inc_ref(v_names_1659_);
lean_dec(v_snd_1656_);
v___y_1462_ = v___x_1667_;
v___y_1463_ = v_name_1658_;
v_names_1464_ = v_names_1659_;
v_levels_1465_ = v_levels_1660_;
v_exprs_1466_ = v_exprs_1661_;
v_constMap_1467_ = v_constMap_1662_;
v_constOrder_1468_ = v_constOrder_1663_;
v_lineNo_1469_ = v_lineNo_1664_;
goto v___jp_1461_;
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___y_1672_; uint8_t v___y_1673_; 
lean_dec_ref_known(v___x_1667_, 1);
v___x_1669_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1670_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1658_, v___x_1668_);
v___x_1671_ = lean_string_append(v___x_1669_, v___x_1670_);
lean_dec_ref(v___x_1670_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1671_, v_snd_1656_);
v___y_1672_ = _res.v0;
v___y_1673_ = _res.v1;
}
lean_dec(v_snd_1656_);
lean_dec_ref(v___x_1671_);
struct lean_results_1 _res = {v___y_1672_, v___y_1673_};
return _res;
}
}
}
else
{
uint8_t v_tag_1675_; 
lean_dec_ref(v_fst_1652_);
lean_dec(v_fst_1649_);
lean_del_object(v___x_1645_);
v_tag_1675_ = 1;
struct lean_results_1 _res = {v___y_1654_, v_tag_1675_};
return _res;
}
}
}
else
{
uint8_t v_tag_1686_; 
lean_del_object(v___x_1645_);
lean_dec(v_all_1643_);
lean_dec(v_value_1641_);
v_tag_1686_ = 1;
struct lean_results_1 _res = {v___y_1647_, v_tag_1686_};
return _res;
}
}
}
case 4:
{
lean_object* v_cv_1688_; lean_object* v_kind_1689_; lean_object* v___y_1690_; uint8_t v___y_1691_; 
v_cv_1688_ = lean_ctor_get(v_x_1413_, 0);
lean_inc_ref(v_cv_1688_);
v_kind_1689_ = lean_ctor_get(v_x_1413_, 1);
lean_inc_ref(v_kind_1689_);
lean_dec_ref_known(v_x_1413_, 2);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1688_, v_a_1414_);
v___y_1690_ = _res.v0;
v___y_1691_ = _res.v1;
}
if (v___y_1691_ == 0)
{
lean_object* v_fst_1692_; lean_object* v_snd_1693_; uint8_t v_kind_1695_; lean_object* v___y_1696_; lean_object* v___x_1712_; uint8_t v___x_1713_; 
v_fst_1692_ = lean_ctor_get(v___y_1690_, 0);
lean_inc(v_fst_1692_);
v_snd_1693_ = lean_ctor_get(v___y_1690_, 1);
lean_inc(v_snd_1693_);
lean_dec(v___y_1690_);
v___x_1712_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__4));
v___x_1713_ = lean_string_dec_eq(v_kind_1689_, v___x_1712_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; uint8_t v___x_1715_; 
v___x_1714_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__5));
v___x_1715_ = lean_string_dec_eq(v_kind_1689_, v___x_1714_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; uint8_t v___x_1717_; 
v___x_1716_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__6));
v___x_1717_ = lean_string_dec_eq(v_kind_1689_, v___x_1716_);
if (v___x_1717_ == 0)
{
lean_object* v___x_1718_; uint8_t v___x_1719_; 
v___x_1718_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__7));
v___x_1719_ = lean_string_dec_eq(v_kind_1689_, v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___y_1722_; uint8_t v___y_1723_; uint8_t v_tag_1724_; 
lean_dec(v_fst_1692_);
v___x_1720_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__8));
v___x_1721_ = lean_string_append(v___x_1720_, v_kind_1689_);
lean_dec_ref(v_kind_1689_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1721_, v_snd_1693_);
v___y_1722_ = _res.v0;
v___y_1723_ = _res.v1;
}
lean_dec(v_snd_1693_);
lean_dec_ref(v___x_1721_);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v___y_1722_, v_tag_1724_};
return _res;
}
else
{
uint8_t v___x_1725_; 
lean_dec_ref(v_kind_1689_);
v___x_1725_ = 3;
v_kind_1695_ = v___x_1725_;
v___y_1696_ = v_snd_1693_;
goto v___jp_1694_;
}
}
else
{
uint8_t v___x_1726_; 
lean_dec_ref(v_kind_1689_);
v___x_1726_ = 2;
v_kind_1695_ = v___x_1726_;
v___y_1696_ = v_snd_1693_;
goto v___jp_1694_;
}
}
else
{
uint8_t v___x_1727_; 
lean_dec_ref(v_kind_1689_);
v___x_1727_ = 1;
v_kind_1695_ = v___x_1727_;
v___y_1696_ = v_snd_1693_;
goto v___jp_1694_;
}
}
else
{
uint8_t v___x_1728_; 
lean_dec_ref(v_kind_1689_);
v___x_1728_ = 0;
v_kind_1695_ = v___x_1728_;
v___y_1696_ = v_snd_1693_;
goto v___jp_1694_;
}
v___jp_1694_:
{
lean_object* v_name_1697_; lean_object* v_names_1698_; lean_object* v_levels_1699_; lean_object* v_exprs_1700_; lean_object* v_constMap_1701_; lean_object* v_constOrder_1702_; lean_object* v_lineNo_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; 
v_name_1697_ = lean_ctor_get(v_fst_1692_, 0);
lean_inc(v_name_1697_);
v_names_1698_ = lean_ctor_get(v___y_1696_, 0);
v_levels_1699_ = lean_ctor_get(v___y_1696_, 1);
v_exprs_1700_ = lean_ctor_get(v___y_1696_, 2);
v_constMap_1701_ = lean_ctor_get(v___y_1696_, 3);
v_constOrder_1702_ = lean_ctor_get(v___y_1696_, 4);
v_lineNo_1703_ = lean_ctor_get(v___y_1696_, 5);
v___x_1704_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1704_, 0, v_fst_1692_);
lean_ctor_set_uint8(v___x_1704_, sizeof(void*)*1, v_kind_1695_);
v___x_1705_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1704_);
v___x_1706_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1701_, v_name_1697_);
if (v___x_1706_ == 0)
{
lean_inc(v_lineNo_1703_);
lean_inc_ref(v_constOrder_1702_);
lean_inc_ref(v_constMap_1701_);
lean_inc_ref(v_exprs_1700_);
lean_inc_ref(v_levels_1699_);
lean_inc_ref(v_names_1698_);
lean_dec_ref(v___y_1696_);
v___y_1417_ = v_name_1697_;
v___y_1418_ = v___x_1705_;
v_names_1419_ = v_names_1698_;
v_levels_1420_ = v_levels_1699_;
v_exprs_1421_ = v_exprs_1700_;
v_constMap_1422_ = v_constMap_1701_;
v_constOrder_1423_ = v_constOrder_1702_;
v_lineNo_1424_ = v_lineNo_1703_;
goto v___jp_1416_;
}
else
{
lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___y_1710_; uint8_t v___y_1711_; 
lean_dec_ref_known(v___x_1705_, 1);
v___x_1707_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1708_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1697_, v___x_1706_);
v___x_1709_ = lean_string_append(v___x_1707_, v___x_1708_);
lean_dec_ref(v___x_1708_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1709_, v___y_1696_);
v___y_1710_ = _res.v0;
v___y_1711_ = _res.v1;
}
lean_dec_ref(v___y_1696_);
lean_dec_ref(v___x_1709_);
struct lean_results_1 _res = {v___y_1710_, v___y_1711_};
return _res;
}
}
}
else
{
uint8_t v_tag_1729_; 
lean_dec_ref(v_kind_1689_);
v_tag_1729_ = 1;
struct lean_results_1 _res = {v___y_1690_, v_tag_1729_};
return _res;
}
}
case 5:
{
lean_object* v_types_1730_; lean_object* v_ctors_1731_; lean_object* v_recs_1732_; lean_object* v___y_1733_; uint8_t v___y_1734_; 
v_types_1730_ = lean_ctor_get(v_x_1413_, 0);
lean_inc(v_types_1730_);
v_ctors_1731_ = lean_ctor_get(v_x_1413_, 1);
lean_inc(v_ctors_1731_);
v_recs_1732_ = lean_ctor_get(v_x_1413_, 2);
lean_inc(v_recs_1732_);
lean_dec_ref_known(v_x_1413_, 3);
{
struct lean_results_1 _res = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_types_1730_, v_a_1414_);
v___y_1733_ = _res.v0;
v___y_1734_ = _res.v1;
}
if (v___y_1734_ == 0)
{
lean_object* v_snd_1735_; lean_object* v___y_1736_; uint8_t v___y_1737_; 
v_snd_1735_ = lean_ctor_get(v___y_1733_, 1);
lean_inc(v_snd_1735_);
lean_dec(v___y_1733_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_ctors_1731_, v_snd_1735_);
v___y_1736_ = _res.v0;
v___y_1737_ = _res.v1;
}
if (v___y_1737_ == 0)
{
lean_object* v_snd_1738_; 
v_snd_1738_ = lean_ctor_get(v___y_1736_, 1);
lean_inc(v_snd_1738_);
lean_dec(v___y_1736_);
return l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_recs_1732_, v_snd_1738_);
}
else
{
lean_dec(v_recs_1732_);
struct lean_results_1 _res = {v___y_1736_, v___y_1737_};
return _res;
}
}
else
{
lean_dec(v_recs_1732_);
lean_dec(v_ctors_1731_);
struct lean_results_1 _res = {v___y_1733_, v___y_1734_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1416_:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; uint8_t v_tag_1430_; 
v___x_1425_ = lean_box(0);
lean_inc(v___y_1417_);
v___x_1426_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1422_, v___y_1417_, v___y_1418_);
v___x_1427_ = lean_array_push(v_constOrder_1423_, v___y_1417_);
v___x_1428_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1428_, 0, v_names_1419_);
lean_ctor_set(v___x_1428_, 1, v_levels_1420_);
lean_ctor_set(v___x_1428_, 2, v_exprs_1421_);
lean_ctor_set(v___x_1428_, 3, v___x_1426_);
lean_ctor_set(v___x_1428_, 4, v___x_1427_);
lean_ctor_set(v___x_1428_, 5, v_lineNo_1424_);
v___x_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1429_, 0, v___x_1425_);
lean_ctor_set(v___x_1429_, 1, v___x_1428_);
v_tag_1430_ = 0;
struct lean_results_1 _res = {v___x_1429_, v_tag_1430_};
return _res;
}
v___jp_1431_:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v_tag_1445_; 
v___x_1440_ = lean_box(0);
lean_inc(v___y_1432_);
v___x_1441_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1437_, v___y_1432_, v___y_1433_);
v___x_1442_ = lean_array_push(v_constOrder_1438_, v___y_1432_);
v___x_1443_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1443_, 0, v_names_1434_);
lean_ctor_set(v___x_1443_, 1, v_levels_1435_);
lean_ctor_set(v___x_1443_, 2, v_exprs_1436_);
lean_ctor_set(v___x_1443_, 3, v___x_1441_);
lean_ctor_set(v___x_1443_, 4, v___x_1442_);
lean_ctor_set(v___x_1443_, 5, v_lineNo_1439_);
v___x_1444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1444_, 0, v___x_1440_);
lean_ctor_set(v___x_1444_, 1, v___x_1443_);
v_tag_1445_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1445_};
return _res;
}
v___jp_1446_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; uint8_t v_tag_1460_; 
v___x_1455_ = lean_box(0);
lean_inc(v___y_1447_);
v___x_1456_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1452_, v___y_1447_, v___y_1448_);
v___x_1457_ = lean_array_push(v_constOrder_1453_, v___y_1447_);
v___x_1458_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1458_, 0, v_names_1449_);
lean_ctor_set(v___x_1458_, 1, v_levels_1450_);
lean_ctor_set(v___x_1458_, 2, v_exprs_1451_);
lean_ctor_set(v___x_1458_, 3, v___x_1456_);
lean_ctor_set(v___x_1458_, 4, v___x_1457_);
lean_ctor_set(v___x_1458_, 5, v_lineNo_1454_);
v___x_1459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1455_);
lean_ctor_set(v___x_1459_, 1, v___x_1458_);
v_tag_1460_ = 0;
struct lean_results_1 _res = {v___x_1459_, v_tag_1460_};
return _res;
}
v___jp_1461_:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; uint8_t v_tag_1475_; 
v___x_1470_ = lean_box(0);
lean_inc(v___y_1463_);
v___x_1471_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1467_, v___y_1463_, v___y_1462_);
v___x_1472_ = lean_array_push(v_constOrder_1468_, v___y_1463_);
v___x_1473_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1473_, 0, v_names_1464_);
lean_ctor_set(v___x_1473_, 1, v_levels_1465_);
lean_ctor_set(v___x_1473_, 2, v_exprs_1466_);
lean_ctor_set(v___x_1473_, 3, v___x_1471_);
lean_ctor_set(v___x_1473_, 4, v___x_1472_);
lean_ctor_set(v___x_1473_, 5, v_lineNo_1469_);
v___x_1474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1470_);
lean_ctor_set(v___x_1474_, 1, v___x_1473_);
v_tag_1475_ = 0;
struct lean_results_1 _res = {v___x_1474_, v_tag_1475_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___boxed(lean_object* v_x_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_x_1741_, v_a_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
return v_res_1744_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(lean_object* v_r_1747_, lean_object* v_a_1748_){
_start:
{
lean_object* v___y_1751_; lean_object* v_names_1752_; lean_object* v_levels_1753_; lean_object* v_exprs_1754_; lean_object* v_constMap_1755_; lean_object* v_constOrder_1756_; lean_object* v_lineNo_1757_; lean_object* v___y_1764_; lean_object* v_names_1765_; lean_object* v_levels_1766_; lean_object* v_exprs_1767_; lean_object* v_constMap_1768_; lean_object* v_constOrder_1769_; lean_object* v_lineNo_1770_; lean_object* v___y_1777_; lean_object* v_names_1778_; lean_object* v_levels_1779_; lean_object* v_exprs_1780_; lean_object* v_constMap_1781_; lean_object* v_constOrder_1782_; lean_object* v_lineNo_1783_; lean_object* v___y_1790_; lean_object* v_names_1869_; lean_object* v_levels_1870_; lean_object* v_exprs_1871_; lean_object* v_constMap_1872_; lean_object* v_constOrder_1873_; lean_object* v_lineNo_1874_; lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1893_; 
v_names_1869_ = lean_ctor_get(v_a_1748_, 0);
v_levels_1870_ = lean_ctor_get(v_a_1748_, 1);
v_exprs_1871_ = lean_ctor_get(v_a_1748_, 2);
v_constMap_1872_ = lean_ctor_get(v_a_1748_, 3);
v_constOrder_1873_ = lean_ctor_get(v_a_1748_, 4);
v_lineNo_1874_ = lean_ctor_get(v_a_1748_, 5);
v_isSharedCheck_1893_ = !lean_is_exclusive(v_a_1748_);
if (v_isSharedCheck_1893_ == 0)
{
v___x_1876_ = v_a_1748_;
v_isShared_1877_ = v_isSharedCheck_1893_;
goto v_resetjp_1875_;
}
else
{
lean_inc(v_lineNo_1874_);
lean_inc(v_constOrder_1873_);
lean_inc(v_constMap_1872_);
lean_inc(v_exprs_1871_);
lean_inc(v_levels_1870_);
lean_inc(v_names_1869_);
lean_dec(v_a_1748_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1893_;
goto v_resetjp_1875_;
}
v___jp_1750_:
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; uint8_t v_tag_1762_; 
v___x_1758_ = lean_box(0);
v___x_1759_ = lean_array_push(v_names_1752_, v___y_1751_);
v___x_1760_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1760_, 0, v___x_1759_);
lean_ctor_set(v___x_1760_, 1, v_levels_1753_);
lean_ctor_set(v___x_1760_, 2, v_exprs_1754_);
lean_ctor_set(v___x_1760_, 3, v_constMap_1755_);
lean_ctor_set(v___x_1760_, 4, v_constOrder_1756_);
lean_ctor_set(v___x_1760_, 5, v_lineNo_1757_);
v___x_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1758_);
lean_ctor_set(v___x_1761_, 1, v___x_1760_);
v_tag_1762_ = 0;
struct lean_results_1 _res = {v___x_1761_, v_tag_1762_};
return _res;
}
v___jp_1763_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; uint8_t v_tag_1775_; 
v___x_1771_ = lean_box(0);
v___x_1772_ = lean_array_push(v_levels_1766_, v___y_1764_);
v___x_1773_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1773_, 0, v_names_1765_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
lean_ctor_set(v___x_1773_, 2, v_exprs_1767_);
lean_ctor_set(v___x_1773_, 3, v_constMap_1768_);
lean_ctor_set(v___x_1773_, 4, v_constOrder_1769_);
lean_ctor_set(v___x_1773_, 5, v_lineNo_1770_);
v___x_1774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1771_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
v_tag_1775_ = 0;
struct lean_results_1 _res = {v___x_1774_, v_tag_1775_};
return _res;
}
v___jp_1776_:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; uint8_t v_tag_1788_; 
v___x_1784_ = lean_box(0);
v___x_1785_ = lean_array_push(v_exprs_1780_, v___y_1777_);
v___x_1786_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1786_, 0, v_names_1778_);
lean_ctor_set(v___x_1786_, 1, v_levels_1779_);
lean_ctor_set(v___x_1786_, 2, v___x_1785_);
lean_ctor_set(v___x_1786_, 3, v_constMap_1781_);
lean_ctor_set(v___x_1786_, 4, v_constOrder_1782_);
lean_ctor_set(v___x_1786_, 5, v_lineNo_1783_);
v___x_1787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1787_, 0, v___x_1784_);
lean_ctor_set(v___x_1787_, 1, v___x_1786_);
v_tag_1788_ = 0;
struct lean_results_1 _res = {v___x_1787_, v_tag_1788_};
return _res;
}
v___jp_1789_:
{
switch(lean_obj_tag(v_r_1747_))
{
case 0:
{
lean_object* v_i_1791_; lean_object* v_r_1792_; lean_object* v___y_1793_; uint8_t v___y_1794_; 
v_i_1791_ = lean_ctor_get(v_r_1747_, 0);
lean_inc(v_i_1791_);
v_r_1792_ = lean_ctor_get(v_r_1747_, 1);
lean_inc_ref(v_r_1792_);
lean_dec_ref_known(v_r_1747_, 2);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(v_r_1792_, v___y_1790_);
v___y_1793_ = _res.v0;
v___y_1794_ = _res.v1;
}
if (v___y_1794_ == 0)
{
lean_object* v_snd_1795_; lean_object* v_fst_1796_; lean_object* v_names_1797_; lean_object* v_levels_1798_; lean_object* v_exprs_1799_; lean_object* v_constMap_1800_; lean_object* v_constOrder_1801_; lean_object* v_lineNo_1802_; lean_object* v___x_1803_; uint8_t v___x_1804_; 
v_snd_1795_ = lean_ctor_get(v___y_1793_, 1);
lean_inc(v_snd_1795_);
v_fst_1796_ = lean_ctor_get(v___y_1793_, 0);
lean_inc(v_fst_1796_);
lean_dec(v___y_1793_);
v_names_1797_ = lean_ctor_get(v_snd_1795_, 0);
v_levels_1798_ = lean_ctor_get(v_snd_1795_, 1);
v_exprs_1799_ = lean_ctor_get(v_snd_1795_, 2);
v_constMap_1800_ = lean_ctor_get(v_snd_1795_, 3);
v_constOrder_1801_ = lean_ctor_get(v_snd_1795_, 4);
v_lineNo_1802_ = lean_ctor_get(v_snd_1795_, 5);
v___x_1803_ = lean_array_get_size(v_names_1797_);
v___x_1804_ = lean_nat_dec_eq(v_i_1791_, v___x_1803_);
if (v___x_1804_ == 0)
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___y_1812_; uint8_t v___y_1813_; 
lean_dec(v_fst_1796_);
v___x_1805_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_1806_ = l_Nat_reprFast(v_i_1791_);
lean_dec(v_i_1791_);
v___x_1807_ = lean_string_append(v___x_1805_, v___x_1806_);
lean_dec_ref(v___x_1806_);
v___x_1808_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_1809_ = lean_string_append(v___x_1807_, v___x_1808_);
v___x_1810_ = l_Nat_reprFast(v___x_1803_);
v___x_1811_ = lean_string_append(v___x_1809_, v___x_1810_);
lean_dec_ref(v___x_1810_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1811_, v_snd_1795_);
v___y_1812_ = _res.v0;
v___y_1813_ = _res.v1;
}
lean_dec(v_snd_1795_);
lean_dec_ref(v___x_1811_);
struct lean_results_1 _res = {v___y_1812_, v___y_1813_};
return _res;
}
else
{
lean_inc(v_lineNo_1802_);
lean_inc_ref(v_constOrder_1801_);
lean_inc_ref(v_constMap_1800_);
lean_inc_ref(v_exprs_1799_);
lean_inc_ref(v_levels_1798_);
lean_inc_ref(v_names_1797_);
lean_dec(v_snd_1795_);
lean_dec(v_i_1791_);
v___y_1751_ = v_fst_1796_;
v_names_1752_ = v_names_1797_;
v_levels_1753_ = v_levels_1798_;
v_exprs_1754_ = v_exprs_1799_;
v_constMap_1755_ = v_constMap_1800_;
v_constOrder_1756_ = v_constOrder_1801_;
v_lineNo_1757_ = v_lineNo_1802_;
goto v___jp_1750_;
}
}
else
{
uint8_t v_tag_1814_; 
lean_dec(v_i_1791_);
v_tag_1814_ = 1;
struct lean_results_1 _res = {v___y_1793_, v_tag_1814_};
return _res;
}
}
case 1:
{
lean_object* v_i_1815_; lean_object* v_r_1816_; lean_object* v___y_1817_; uint8_t v___y_1818_; 
v_i_1815_ = lean_ctor_get(v_r_1747_, 0);
lean_inc(v_i_1815_);
v_r_1816_ = lean_ctor_get(v_r_1747_, 1);
lean_inc_ref(v_r_1816_);
lean_dec_ref_known(v_r_1747_, 2);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(v_r_1816_, v___y_1790_);
v___y_1817_ = _res.v0;
v___y_1818_ = _res.v1;
}
lean_dec_ref(v_r_1816_);
if (v___y_1818_ == 0)
{
lean_object* v_snd_1819_; lean_object* v_fst_1820_; lean_object* v_names_1821_; lean_object* v_levels_1822_; lean_object* v_exprs_1823_; lean_object* v_constMap_1824_; lean_object* v_constOrder_1825_; lean_object* v_lineNo_1826_; lean_object* v___x_1827_; uint8_t v___x_1828_; 
v_snd_1819_ = lean_ctor_get(v___y_1817_, 1);
lean_inc(v_snd_1819_);
v_fst_1820_ = lean_ctor_get(v___y_1817_, 0);
lean_inc(v_fst_1820_);
lean_dec(v___y_1817_);
v_names_1821_ = lean_ctor_get(v_snd_1819_, 0);
v_levels_1822_ = lean_ctor_get(v_snd_1819_, 1);
v_exprs_1823_ = lean_ctor_get(v_snd_1819_, 2);
v_constMap_1824_ = lean_ctor_get(v_snd_1819_, 3);
v_constOrder_1825_ = lean_ctor_get(v_snd_1819_, 4);
v_lineNo_1826_ = lean_ctor_get(v_snd_1819_, 5);
v___x_1827_ = lean_array_get_size(v_levels_1822_);
v___x_1828_ = lean_nat_dec_eq(v_i_1815_, v___x_1827_);
if (v___x_1828_ == 0)
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___y_1836_; uint8_t v___y_1837_; 
lean_dec(v_fst_1820_);
v___x_1829_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_1830_ = l_Nat_reprFast(v_i_1815_);
lean_dec(v_i_1815_);
v___x_1831_ = lean_string_append(v___x_1829_, v___x_1830_);
lean_dec_ref(v___x_1830_);
v___x_1832_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_1833_ = lean_string_append(v___x_1831_, v___x_1832_);
v___x_1834_ = l_Nat_reprFast(v___x_1827_);
v___x_1835_ = lean_string_append(v___x_1833_, v___x_1834_);
lean_dec_ref(v___x_1834_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1835_, v_snd_1819_);
v___y_1836_ = _res.v0;
v___y_1837_ = _res.v1;
}
lean_dec(v_snd_1819_);
lean_dec_ref(v___x_1835_);
struct lean_results_1 _res = {v___y_1836_, v___y_1837_};
return _res;
}
else
{
lean_inc(v_lineNo_1826_);
lean_inc_ref(v_constOrder_1825_);
lean_inc_ref(v_constMap_1824_);
lean_inc_ref(v_exprs_1823_);
lean_inc_ref(v_levels_1822_);
lean_inc_ref(v_names_1821_);
lean_dec(v_snd_1819_);
lean_dec(v_i_1815_);
v___y_1764_ = v_fst_1820_;
v_names_1765_ = v_names_1821_;
v_levels_1766_ = v_levels_1822_;
v_exprs_1767_ = v_exprs_1823_;
v_constMap_1768_ = v_constMap_1824_;
v_constOrder_1769_ = v_constOrder_1825_;
v_lineNo_1770_ = v_lineNo_1826_;
goto v___jp_1763_;
}
}
else
{
uint8_t v_tag_1838_; 
lean_dec(v_i_1815_);
v_tag_1838_ = 1;
struct lean_results_1 _res = {v___y_1817_, v_tag_1838_};
return _res;
}
}
case 2:
{
lean_object* v_i_1839_; lean_object* v_r_1840_; lean_object* v___y_1841_; uint8_t v___y_1842_; 
v_i_1839_ = lean_ctor_get(v_r_1747_, 0);
lean_inc(v_i_1839_);
v_r_1840_ = lean_ctor_get(v_r_1747_, 1);
lean_inc_ref(v_r_1840_);
lean_dec_ref_known(v_r_1747_, 2);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(v_r_1840_, v___y_1790_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
lean_object* v_snd_1843_; lean_object* v_fst_1844_; lean_object* v_names_1845_; lean_object* v_levels_1846_; lean_object* v_exprs_1847_; lean_object* v_constMap_1848_; lean_object* v_constOrder_1849_; lean_object* v_lineNo_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
v_snd_1843_ = lean_ctor_get(v___y_1841_, 1);
lean_inc(v_snd_1843_);
v_fst_1844_ = lean_ctor_get(v___y_1841_, 0);
lean_inc(v_fst_1844_);
lean_dec(v___y_1841_);
v_names_1845_ = lean_ctor_get(v_snd_1843_, 0);
v_levels_1846_ = lean_ctor_get(v_snd_1843_, 1);
v_exprs_1847_ = lean_ctor_get(v_snd_1843_, 2);
v_constMap_1848_ = lean_ctor_get(v_snd_1843_, 3);
v_constOrder_1849_ = lean_ctor_get(v_snd_1843_, 4);
v_lineNo_1850_ = lean_ctor_get(v_snd_1843_, 5);
v___x_1851_ = lean_array_get_size(v_exprs_1847_);
v___x_1852_ = lean_nat_dec_eq(v_i_1839_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___y_1860_; uint8_t v___y_1861_; 
lean_dec(v_fst_1844_);
v___x_1853_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_1854_ = l_Nat_reprFast(v_i_1839_);
lean_dec(v_i_1839_);
v___x_1855_ = lean_string_append(v___x_1853_, v___x_1854_);
lean_dec_ref(v___x_1854_);
v___x_1856_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_1857_ = lean_string_append(v___x_1855_, v___x_1856_);
v___x_1858_ = l_Nat_reprFast(v___x_1851_);
v___x_1859_ = lean_string_append(v___x_1857_, v___x_1858_);
lean_dec_ref(v___x_1858_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1859_, v_snd_1843_);
v___y_1860_ = _res.v0;
v___y_1861_ = _res.v1;
}
lean_dec(v_snd_1843_);
lean_dec_ref(v___x_1859_);
struct lean_results_1 _res = {v___y_1860_, v___y_1861_};
return _res;
}
else
{
lean_inc(v_lineNo_1850_);
lean_inc_ref(v_constOrder_1849_);
lean_inc_ref(v_constMap_1848_);
lean_inc_ref(v_exprs_1847_);
lean_inc_ref(v_levels_1846_);
lean_inc_ref(v_names_1845_);
lean_dec(v_snd_1843_);
lean_dec(v_i_1839_);
v___y_1777_ = v_fst_1844_;
v_names_1778_ = v_names_1845_;
v_levels_1779_ = v_levels_1846_;
v_exprs_1780_ = v_exprs_1847_;
v_constMap_1781_ = v_constMap_1848_;
v_constOrder_1782_ = v_constOrder_1849_;
v_lineNo_1783_ = v_lineNo_1850_;
goto v___jp_1776_;
}
}
else
{
uint8_t v_tag_1862_; 
lean_dec(v_i_1839_);
v_tag_1862_ = 1;
struct lean_results_1 _res = {v___y_1841_, v_tag_1862_};
return _res;
}
}
case 3:
{
lean_object* v_d_1863_; 
v_d_1863_ = lean_ctor_get(v_r_1747_, 0);
lean_inc_ref(v_d_1863_);
lean_dec_ref_known(v_r_1747_, 1);
return l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_d_1863_, v___y_1790_);
}
case 4:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; uint8_t v_tag_1868_; 
v___x_1866_ = lean_box(0);
v___x_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1866_);
lean_ctor_set(v___x_1867_, 1, v___y_1790_);
v_tag_1868_ = 0;
struct lean_results_1 _res = {v___x_1867_, v_tag_1868_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
v_resetjp_1875_:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1881_; 
v___x_1878_ = lean_unsigned_to_nat(1u);
v___x_1879_ = lean_nat_add(v_lineNo_1874_, v___x_1878_);
lean_dec(v_lineNo_1874_);
lean_inc(v___x_1879_);
if (v_isShared_1877_ == 0)
{
lean_ctor_set(v___x_1876_, 5, v___x_1879_);
v___x_1881_ = v___x_1876_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v_names_1869_);
lean_ctor_set(v_reuseFailAlloc_1892_, 1, v_levels_1870_);
lean_ctor_set(v_reuseFailAlloc_1892_, 2, v_exprs_1871_);
lean_ctor_set(v_reuseFailAlloc_1892_, 3, v_constMap_1872_);
lean_ctor_set(v_reuseFailAlloc_1892_, 4, v_constOrder_1873_);
lean_ctor_set(v_reuseFailAlloc_1892_, 5, v___x_1879_);
v___x_1881_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
uint8_t v___x_1882_; 
v___x_1882_ = lean_nat_dec_eq(v___x_1879_, v___x_1878_);
lean_dec(v___x_1879_);
if (lean_obj_tag(v_r_1747_) == 4)
{
if (v___x_1882_ == 0)
{
lean_object* v___x_1883_; lean_object* v___y_1884_; uint8_t v___y_1885_; 
v___x_1883_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0));
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1883_, v___x_1881_);
v___y_1884_ = _res.v0;
v___y_1885_ = _res.v1;
}
lean_dec_ref(v___x_1881_);
struct lean_results_1 _res = {v___y_1884_, v___y_1885_};
return _res;
}
else
{
lean_object* v___x_1886_; lean_object* v___x_1887_; uint8_t v_tag_1888_; 
v___x_1886_ = lean_box(0);
v___x_1887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1886_);
lean_ctor_set(v___x_1887_, 1, v___x_1881_);
v_tag_1888_ = 0;
struct lean_results_1 _res = {v___x_1887_, v_tag_1888_};
return _res;
}
}
else
{
if (v___x_1882_ == 0)
{
v___y_1790_ = v___x_1881_;
goto v___jp_1789_;
}
else
{
lean_object* v___x_1889_; lean_object* v___y_1890_; uint8_t v___y_1891_; 
lean_dec(v_r_1747_);
v___x_1889_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1));
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1889_, v___x_1881_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
lean_dec_ref(v___x_1881_);
struct lean_results_1 _res = {v___y_1890_, v___y_1891_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___boxed(lean_object* v_r_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_){
_start:
{
lean_object* v_res_1897_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_r_1894_, v_a_1895_);
v_res_1897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1897_, 0, _res.v0);
}
return v_res_1897_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(lean_object* v_e_1898_, size_t v_lineStart_1899_, lean_object* v_a_1900_){
_start:
{
lean_object* v_names_1902_; lean_object* v_levels_1903_; lean_object* v_exprs_1904_; lean_object* v_constMap_1905_; lean_object* v_constOrder_1906_; lean_object* v_lineNo_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1930_; 
v_names_1902_ = lean_ctor_get(v_a_1900_, 0);
v_levels_1903_ = lean_ctor_get(v_a_1900_, 1);
v_exprs_1904_ = lean_ctor_get(v_a_1900_, 2);
v_constMap_1905_ = lean_ctor_get(v_a_1900_, 3);
v_constOrder_1906_ = lean_ctor_get(v_a_1900_, 4);
v_lineNo_1907_ = lean_ctor_get(v_a_1900_, 5);
v_isSharedCheck_1930_ = !lean_is_exclusive(v_a_1900_);
if (v_isSharedCheck_1930_ == 0)
{
v___x_1909_ = v_a_1900_;
v_isShared_1910_ = v_isSharedCheck_1930_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_lineNo_1907_);
lean_inc(v_constOrder_1906_);
lean_inc(v_constMap_1905_);
lean_inc(v_exprs_1904_);
lean_inc(v_levels_1903_);
lean_inc(v_names_1902_);
lean_dec(v_a_1900_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1930_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v_offset_1911_; uint8_t v_what_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1929_; 
v_offset_1911_ = lean_ctor_get(v_e_1898_, 0);
v_what_1912_ = lean_ctor_get_uint8(v_e_1898_, sizeof(void*)*1);
v_isSharedCheck_1929_ = !lean_is_exclusive(v_e_1898_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1914_ = v_e_1898_;
v_isShared_1915_ = v_isSharedCheck_1929_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_offset_1911_);
lean_dec(v_e_1898_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1929_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1919_; 
v___x_1916_ = lean_unsigned_to_nat(1u);
v___x_1917_ = lean_nat_add(v_lineNo_1907_, v___x_1916_);
lean_dec(v_lineNo_1907_);
if (v_isShared_1910_ == 0)
{
lean_ctor_set(v___x_1909_, 5, v___x_1917_);
v___x_1919_ = v___x_1909_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v_names_1902_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v_levels_1903_);
lean_ctor_set(v_reuseFailAlloc_1928_, 2, v_exprs_1904_);
lean_ctor_set(v_reuseFailAlloc_1928_, 3, v_constMap_1905_);
lean_ctor_set(v_reuseFailAlloc_1928_, 4, v_constOrder_1906_);
lean_ctor_set(v_reuseFailAlloc_1928_, 5, v___x_1917_);
v___x_1919_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1920_ = lean_usize_to_nat(v_lineStart_1899_);
v___x_1921_ = lean_nat_sub(v_offset_1911_, v___x_1920_);
lean_dec(v___x_1920_);
lean_dec(v_offset_1911_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 0, v___x_1921_);
v___x_1923_ = v___x_1914_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1921_);
lean_ctor_set_uint8(v_reuseFailAlloc_1927_, sizeof(void*)*1, v_what_1912_);
v___x_1923_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
lean_object* v___x_1924_; lean_object* v___y_1925_; uint8_t v___y_1926_; 
v___x_1924_ = l_LeanExport_Scan_ScanErr_render(v___x_1923_);
lean_dec_ref(v___x_1923_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1924_, v___x_1919_);
v___y_1925_ = _res.v0;
v___y_1926_ = _res.v1;
}
lean_dec_ref(v___x_1919_);
lean_dec_ref(v___x_1924_);
struct lean_results_1 _res = {v___y_1925_, v___y_1926_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg___boxed(lean_object* v_e_1931_, lean_object* v_lineStart_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_){
_start:
{
size_t v_lineStart_boxed_1935_; lean_object* v_res_1936_; 
v_lineStart_boxed_1935_ = lean_unbox_usize(v_lineStart_1932_);
lean_dec(v_lineStart_1932_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_1931_, v_lineStart_boxed_1935_, v_a_1933_);
v_res_1936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1936_, 0, _res.v0);
}
return v_res_1936_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(lean_object* v_00_u03b1_1937_, lean_object* v_e_1938_, size_t v_lineStart_1939_, lean_object* v_a_1940_){
_start:
{
return l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_1938_, v_lineStart_1939_, v_a_1940_);
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___boxed(lean_object* v_00_u03b1_1944_, lean_object* v_e_1945_, lean_object* v_lineStart_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_){
_start:
{
size_t v_lineStart_boxed_1949_; lean_object* v_res_1950_; 
v_lineStart_boxed_1949_ = lean_unbox_usize(v_lineStart_1946_);
lean_dec(v_lineStart_1946_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(v_00_u03b1_1944_, v_e_1945_, v_lineStart_boxed_1949_, v_a_1947_);
v_res_1950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1950_, 0, _res.v0);
}
return v_res_1950_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_feed(lean_object* v_b_1951_, size_t v_i_1952_, lean_object* v_a_1953_){
_start:
{
size_t v___x_1955_; uint8_t v___x_1956_; 
v___x_1955_ = lean_sarray_size(v_b_1951_);
v___x_1956_ = lean_usize_dec_lt(v_i_1952_, v___x_1955_);
if (v___x_1956_ == 0)
{
lean_object* v___x_1957_; lean_object* v___x_1958_; uint8_t v_tag_1959_; 
v___x_1957_ = lean_box_usize(v_i_1952_);
v___x_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
lean_ctor_set(v___x_1958_, 1, v_a_1953_);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v___x_1958_, v_tag_1959_};
return _res;
}
else
{
lean_object* v___x_1960_; 
v___x_1960_ = l_LeanExport_Scan_scanLineFwd(v_b_1951_, v_i_1952_);
if (lean_ptr_tag(v___x_1960_) == 0)
{
lean_object* v_val_1961_; size_t v_pos_1962_; size_t v___x_1963_; uint8_t v___x_1964_; 
v_val_1961_ = lean_ctor_get(v___x_1960_, 0);
lean_inc(v_val_1961_);
v_pos_1962_ = lean_ctor_get_usize(v___x_1960_, 1);
lean_dec_ref_known(v___x_1960_, 1);
v___x_1963_ = ((size_t)0ULL);
v___x_1964_ = lean_usize_dec_eq(v_pos_1962_, v___x_1963_);
if (v___x_1964_ == 0)
{
lean_object* v___y_1965_; uint8_t v___y_1966_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_1961_, v_a_1953_);
v___y_1965_ = _res.v0;
v___y_1966_ = _res.v1;
}
if (v___y_1966_ == 0)
{
lean_object* v_snd_1967_; 
v_snd_1967_ = lean_ctor_get(v___y_1965_, 1);
lean_inc(v_snd_1967_);
lean_dec(v___y_1965_);
v_i_1952_ = v_pos_1962_;
v_a_1953_ = v_snd_1967_;
goto _start;
}
else
{
uint8_t v_tag_1970_; 
v_tag_1970_ = 1;
struct lean_results_1 _res = {v___y_1965_, v_tag_1970_};
return _res;
}
}
else
{
lean_object* v___x_1971_; lean_object* v___x_1972_; uint8_t v_tag_1973_; 
lean_dec(v_val_1961_);
v___x_1971_ = lean_box_usize(v_i_1952_);
v___x_1972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1971_);
lean_ctor_set(v___x_1972_, 1, v_a_1953_);
v_tag_1973_ = 0;
struct lean_results_1 _res = {v___x_1972_, v_tag_1973_};
return _res;
}
}
else
{
lean_object* v_e_1974_; uint8_t v___x_1975_; 
v_e_1974_ = lean_ctor_get(v___x_1960_, 0);
lean_inc_ref(v_e_1974_);
lean_dec_ref_known(v___x_1960_, 1);
v___x_1975_ = l_LeanExport_Scan_newlineFrom(v_b_1951_, v_i_1952_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; lean_object* v___x_1977_; uint8_t v_tag_1978_; 
lean_dec_ref(v_e_1974_);
v___x_1976_ = lean_box_usize(v_i_1952_);
v___x_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
lean_ctor_set(v___x_1977_, 1, v_a_1953_);
v_tag_1978_ = 0;
struct lean_results_1 _res = {v___x_1977_, v_tag_1978_};
return _res;
}
else
{
return l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_1974_, v_i_1952_, v_a_1953_);
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed___boxed(lean_object* v_b_1981_, lean_object* v_i_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_){
_start:
{
size_t v_i_boxed_1985_; lean_object* v_res_1986_; 
v_i_boxed_1985_ = lean_unbox_usize(v_i_1982_);
lean_dec(v_i_1982_);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v_b_1981_, v_i_boxed_1985_, v_a_1983_);
v_res_1986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1986_, 0, _res.v0);
}
lean_dec_ref(v_b_1981_);
return v_res_1986_;
}
}
static size_t _init_l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize(void){
_start:
{
size_t v___x_1987_; 
v___x_1987_ = ((size_t)1048576ULL);
return v___x_1987_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(lean_object* v_stream_1990_, lean_object* v_carry_1991_, lean_object* v_a_1992_){
_start:
{
lean_object* v_read_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v_read_1994_ = lean_ctor_get(v_stream_1990_, 1);
v___x_1995_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1));
lean_inc_ref(v_read_1994_);
v___x_1996_ = lean_apply_2(v_read_1994_, v___x_1995_, lean_box(0));
if (lean_ptr_tag(v___x_1996_) == 0)
{
lean_object* v_a_1997_; lean_object* v___y_1999_; uint8_t v___x_2012_; 
v_a_1997_ = lean_ctor_get(v___x_1996_, 0);
lean_inc(v_a_1997_);
lean_dec_ref_known(v___x_1996_, 1);
v___x_2012_ = l_ByteArray_isEmpty(v_a_1997_);
if (v___x_2012_ == 0)
{
uint8_t v___x_2013_; 
v___x_2013_ = l_ByteArray_isEmpty(v_carry_1991_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2014_ = lean_unsigned_to_nat(0u);
v___x_2015_ = lean_byte_array_size(v_carry_1991_);
v___x_2016_ = lean_byte_array_size(v_a_1997_);
v___x_2017_ = lean_byte_array_copy_slice(v_a_1997_, v___x_2014_, v_carry_1991_, v___x_2015_, v___x_2016_, v___x_2013_);
lean_dec(v_a_1997_);
v___y_1999_ = v___x_2017_;
goto v___jp_1998_;
}
else
{
lean_dec_ref(v_carry_1991_);
v___y_1999_ = v_a_1997_;
goto v___jp_1998_;
}
}
else
{
uint8_t v___x_2018_; 
lean_dec(v_a_1997_);
lean_dec_ref(v_stream_1990_);
v___x_2018_ = l_ByteArray_isEmpty(v_carry_1991_);
if (v___x_2018_ == 0)
{
size_t v___x_2019_; lean_object* v___x_2020_; 
v___x_2019_ = ((size_t)0ULL);
v___x_2020_ = l_LeanExport_Scan_scanLineFwd(v_carry_1991_, v___x_2019_);
lean_dec_ref(v_carry_1991_);
if (lean_ptr_tag(v___x_2020_) == 0)
{
lean_object* v_val_2021_; 
v_val_2021_ = lean_ctor_get(v___x_2020_, 0);
lean_inc(v_val_2021_);
lean_dec_ref_known(v___x_2020_, 1);
return l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_2021_, v_a_1992_);
}
else
{
lean_object* v_e_2024_; 
v_e_2024_ = lean_ctor_get(v___x_2020_, 0);
lean_inc_ref(v_e_2024_);
lean_dec_ref_known(v___x_2020_, 1);
return l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2024_, v___x_2019_, v_a_1992_);
}
}
else
{
lean_object* v___x_2027_; lean_object* v___x_2028_; uint8_t v_tag_2029_; 
lean_dec_ref(v_carry_1991_);
v___x_2027_ = lean_box(0);
v___x_2028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2028_, 0, v___x_2027_);
lean_ctor_set(v___x_2028_, 1, v_a_1992_);
v_tag_2029_ = 0;
struct lean_results_1 _res = {v___x_2028_, v_tag_2029_};
return _res;
}
}
v___jp_1998_:
{
size_t v___x_2000_; lean_object* v___y_2001_; uint8_t v___y_2002_; 
v___x_2000_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v___y_1999_, v___x_2000_, v_a_1992_);
v___y_2001_ = _res.v0;
v___y_2002_ = _res.v1;
}
if (v___y_2002_ == 0)
{
lean_object* v_fst_2003_; lean_object* v_snd_2004_; size_t v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
v_fst_2003_ = lean_ctor_get(v___y_2001_, 0);
lean_inc(v_fst_2003_);
v_snd_2004_ = lean_ctor_get(v___y_2001_, 1);
lean_inc(v_snd_2004_);
lean_dec(v___y_2001_);
v___x_2005_ = lean_unbox_usize(v_fst_2003_);
lean_dec(v_fst_2003_);
v___x_2006_ = lean_usize_to_nat(v___x_2005_);
v___x_2007_ = lean_byte_array_size(v___y_1999_);
v___x_2008_ = l_ByteArray_extract(v___y_1999_, v___x_2006_, v___x_2007_);
lean_dec(v___x_2006_);
lean_dec_ref(v___y_1999_);
v_carry_1991_ = v___x_2008_;
v_a_1992_ = v_snd_2004_;
goto _start;
}
else
{
uint8_t v_tag_2011_; 
lean_dec_ref(v___y_1999_);
lean_dec_ref(v_stream_1990_);
v_tag_2011_ = 1;
struct lean_results_1 _res = {v___y_2001_, v_tag_2011_};
return _res;
}
}
}
else
{
lean_object* v_a_2030_; uint8_t v_tag_2031_; 
lean_dec_ref(v_a_1992_);
lean_dec_ref(v_carry_1991_);
lean_dec_ref(v_stream_1990_);
v_a_2030_ = lean_ctor_get(v___x_1996_, 0);
lean_inc(v_a_2030_);
lean_dec_ref_known(v___x_1996_, 1);
v_tag_2031_ = 1;
struct lean_results_1 _res = {v_a_2030_, v_tag_2031_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed(lean_object* v_stream_2032_, lean_object* v_carry_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v_res_2036_; 
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2032_, v_carry_2033_, v_a_2034_);
v_res_2036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2036_, 0, _res.v0);
}
return v_res_2036_;
}
}
static lean_object* _init_l_LeanExport_parseStream___closed__3(void){
_start:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2047_ = lean_unsigned_to_nat(0u);
v___x_2048_ = lean_obj_once(&l_LeanExport_instInhabitedExportedEnv_default___closed__1, &l_LeanExport_instInhabitedExportedEnv_default___closed__1_once, _init_l_LeanExport_instInhabitedExportedEnv_default___closed__1);
v___x_2049_ = ((lean_object*)(l_LeanExport_parseStream___closed__2));
v___x_2050_ = ((lean_object*)(l_LeanExport_parseStream___closed__1));
v___x_2051_ = ((lean_object*)(l_LeanExport_parseStream___closed__0));
v___x_2052_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
lean_ctor_set(v___x_2052_, 1, v___x_2050_);
lean_ctor_set(v___x_2052_, 2, v___x_2049_);
lean_ctor_set(v___x_2052_, 3, v___x_2048_);
lean_ctor_set(v___x_2052_, 4, v___x_2049_);
lean_ctor_set(v___x_2052_, 5, v___x_2047_);
return v___x_2052_;
}
}
LEAN_EXPORT struct lean_results_1 l_LeanExport_parseStream(lean_object* v_stream_2053_){
_start:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___y_2057_; uint8_t v___y_2058_; 
v___x_2055_ = l_ByteArray_empty;
v___x_2056_ = lean_obj_once(&l_LeanExport_parseStream___closed__3, &l_LeanExport_parseStream___closed__3_once, _init_l_LeanExport_parseStream___closed__3);
{
struct lean_results_1 _res = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2053_, v___x_2055_, v___x_2056_);
v___y_2057_ = _res.v0;
v___y_2058_ = _res.v1;
}
if (v___y_2058_ == 0)
{
lean_object* v_snd_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2069_; 
v_snd_2059_ = lean_ctor_get(v___y_2057_, 1);
v_isSharedCheck_2069_ = !lean_is_exclusive(v___y_2057_);
if (v_isSharedCheck_2069_ == 0)
{
lean_object* v_unused_2070_; 
v_unused_2070_ = lean_ctor_get(v___y_2057_, 0);
lean_dec(v_unused_2070_);
v___x_2061_ = v___y_2057_;
v_isShared_2062_ = v_isSharedCheck_2069_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_snd_2059_);
lean_dec(v___y_2057_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2069_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v_constMap_2063_; lean_object* v_constOrder_2064_; lean_object* v___x_2066_; 
v_constMap_2063_ = lean_ctor_get(v_snd_2059_, 3);
lean_inc_ref(v_constMap_2063_);
v_constOrder_2064_ = lean_ctor_get(v_snd_2059_, 4);
lean_inc_ref(v_constOrder_2064_);
lean_dec(v_snd_2059_);
if (v_isShared_2062_ == 0)
{
lean_ctor_set(v___x_2061_, 1, v_constOrder_2064_);
lean_ctor_set(v___x_2061_, 0, v_constMap_2063_);
v___x_2066_ = v___x_2061_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v_constMap_2063_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v_constOrder_2064_);
v___x_2066_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
uint8_t v_tag_2067_; 
v_tag_2067_ = 0;
struct lean_results_1 _res = {v___x_2066_, v_tag_2067_};
return _res;
}
}
}
else
{
uint8_t v_tag_2071_; 
v_tag_2071_ = 1;
struct lean_results_1 _res = {v___y_2057_, v_tag_2071_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream___boxed(lean_object* v_stream_2072_, lean_object* v_a_2073_){
_start:
{
lean_object* v_res_2074_; 
{
struct lean_results_1 _res = l_LeanExport_parseStream(v_stream_2072_);
v_res_2074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2074_, 0, _res.v0);
}
return v_res_2074_;
}
}
lean_object* runtime_initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* runtime_initialize_Lean_Declaration(uint8_t builtin);
lean_object* runtime_initialize_LeanExport_Scan_Scanner(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_LeanExport_Parse(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Declaration(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_LeanExport_Scan_Scanner(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_LeanExport_instInhabitedExportedEnv_default = _init_l_LeanExport_instInhabitedExportedEnv_default();
lean_mark_persistent(l_LeanExport_instInhabitedExportedEnv_default);
l_LeanExport_instInhabitedExportedEnv = _init_l_LeanExport_instInhabitedExportedEnv();
lean_mark_persistent(l_LeanExport_instInhabitedExportedEnv);
l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize = _init_l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_LeanExport_Parse(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* initialize_Lean_Declaration(uint8_t builtin);
lean_object* initialize_LeanExport_Scan_Scanner(uint8_t builtin);
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanExport_Parse(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Declaration(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanExport_Scan_Scanner(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_LeanExport_Parse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_LeanExport_Parse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_LeanExport_Parse(builtin);
}
#ifdef __cplusplus
}
#endif
