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
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Name not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Name index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = " out of order, expected "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Level not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Level index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Expr not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Expr index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0_value;
static const lean_closure_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Duplicate declaration: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNames___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(uint8_t);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "the `meta` header may only be the first line"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "the first line must be the `meta` header"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(1048576ULL)}};
LEAN_EXPORT const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_LeanExport_parseStream___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_LeanExport_parseStream___closed__0 = (const lean_object*)&l_LeanExport_parseStream___closed__0_value;
static const lean_array_object l_LeanExport_parseStream___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_LeanExport_parseStream___closed__1 = (const lean_object*)&l_LeanExport_parseStream___closed__1_value;
static const lean_array_object l_LeanExport_parseStream___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_LeanExport_parseStream___closed__2 = (const lean_object*)&l_LeanExport_parseStream___closed__2_value;
static lean_once_cell_t l_LeanExport_parseStream___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_LeanExport_parseStream___closed__3;
LEAN_EXPORT lean_object* l_LeanExport_parseStream(lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(lean_object* v_msg_16_, lean_object* v_a_17_){
_start:
{
lean_object* v_lineNo_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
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
v___x_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___boxed(lean_object* v_msg_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v_msg_28_, v_a_29_);
lean_dec_ref(v_a_29_);
lean_dec_ref(v_msg_28_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail(lean_object* v_00_u03b1_32_, lean_object* v_msg_33_, lean_object* v_a_34_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v_msg_33_, v_a_34_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___boxed(lean_object* v_00_u03b1_37_, lean_object* v_msg_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail(v_00_u03b1_37_, v_msg_38_, v_a_39_);
lean_dec_ref(v_a_39_);
lean_dec_ref(v_msg_38_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName(lean_object* v_nidx_43_, lean_object* v_a_44_){
_start:
{
lean_object* v_names_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v_names_46_ = lean_ctor_get(v_a_44_, 0);
v___x_47_ = lean_array_get_size(v_names_46_);
v___x_48_ = lean_nat_dec_lt(v_nidx_43_, v___x_47_);
if (v___x_48_ == 0)
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_49_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_50_ = l_Nat_reprFast(v_nidx_43_);
v___x_51_ = lean_string_append(v___x_49_, v___x_50_);
lean_dec_ref(v___x_50_);
v___x_52_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_51_, v_a_44_);
lean_dec_ref(v_a_44_);
lean_dec_ref(v___x_51_);
return v___x_52_;
}
else
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_53_ = lean_array_fget(v_names_46_, v_nidx_43_);
v___x_54_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_54_, 0, v___x_53_);
lean_ctor_set(v___x_54_, 1, v_a_44_);
v___x_55_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_55_, 0, v___x_54_);
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___boxed(lean_object* v_nidx_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getName(v_nidx_56_, v_a_57_);
lean_dec(v_nidx_56_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName(lean_object* v_nidx_62_, lean_object* v_n_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_names_67_; lean_object* v_levels_68_; lean_object* v_exprs_69_; lean_object* v_constMap_70_; lean_object* v_constOrder_71_; lean_object* v_lineNo_72_; lean_object* v_names_78_; lean_object* v_levels_79_; lean_object* v_exprs_80_; lean_object* v_constMap_81_; lean_object* v_constOrder_82_; lean_object* v_lineNo_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v_names_78_ = lean_ctor_get(v_a_64_, 0);
v_levels_79_ = lean_ctor_get(v_a_64_, 1);
v_exprs_80_ = lean_ctor_get(v_a_64_, 2);
v_constMap_81_ = lean_ctor_get(v_a_64_, 3);
v_constOrder_82_ = lean_ctor_get(v_a_64_, 4);
v_lineNo_83_ = lean_ctor_get(v_a_64_, 5);
v___x_84_ = lean_array_get_size(v_names_78_);
v___x_85_ = lean_nat_dec_eq(v_nidx_62_, v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
lean_dec(v_n_63_);
v___x_86_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_87_ = l_Nat_reprFast(v_nidx_62_);
v___x_88_ = lean_string_append(v___x_86_, v___x_87_);
lean_dec_ref(v___x_87_);
v___x_89_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_90_ = lean_string_append(v___x_88_, v___x_89_);
v___x_91_ = l_Nat_reprFast(v___x_84_);
v___x_92_ = lean_string_append(v___x_90_, v___x_91_);
lean_dec_ref(v___x_91_);
v___x_93_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_92_, v_a_64_);
lean_dec_ref(v_a_64_);
lean_dec_ref(v___x_92_);
return v___x_93_;
}
else
{
lean_inc(v_lineNo_83_);
lean_inc_ref(v_constOrder_82_);
lean_inc_ref(v_constMap_81_);
lean_inc_ref(v_exprs_80_);
lean_inc_ref(v_levels_79_);
lean_inc_ref(v_names_78_);
lean_dec_ref(v_a_64_);
v_names_67_ = v_names_78_;
v_levels_68_ = v_levels_79_;
v_exprs_69_ = v_exprs_80_;
v_constMap_70_ = v_constMap_81_;
v_constOrder_71_ = v_constOrder_82_;
v_lineNo_72_ = v_lineNo_83_;
goto v___jp_66_;
}
v___jp_66_:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_73_ = lean_box(0);
v___x_74_ = lean_array_push(v_names_67_, v_n_63_);
v___x_75_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v_levels_68_);
lean_ctor_set(v___x_75_, 2, v_exprs_69_);
lean_ctor_set(v___x_75_, 3, v_constMap_70_);
lean_ctor_set(v___x_75_, 4, v_constOrder_71_);
lean_ctor_set(v___x_75_, 5, v_lineNo_72_);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_73_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
v___x_77_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
return v___x_77_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___boxed(lean_object* v_nidx_94_, lean_object* v_n_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addName(v_nidx_94_, v_n_95_, v_a_96_);
lean_dec(v_nidx_94_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(lean_object* v_uidx_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_levels_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
v_levels_103_ = lean_ctor_get(v_a_101_, 1);
v___x_104_ = lean_array_get_size(v_levels_103_);
v___x_105_ = lean_nat_dec_lt(v_uidx_100_, v___x_104_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_106_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_107_ = l_Nat_reprFast(v_uidx_100_);
v___x_108_ = lean_string_append(v___x_106_, v___x_107_);
lean_dec_ref(v___x_107_);
v___x_109_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_108_, v_a_101_);
lean_dec_ref(v_a_101_);
lean_dec_ref(v___x_108_);
return v___x_109_;
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_110_ = lean_array_fget(v_levels_103_, v_uidx_100_);
v___x_111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set(v___x_111_, 1, v_a_101_);
v___x_112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
return v___x_112_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___boxed(lean_object* v_uidx_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(v_uidx_113_, v_a_114_);
lean_dec(v_uidx_113_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(lean_object* v_uidx_118_, lean_object* v_l_119_, lean_object* v_a_120_){
_start:
{
lean_object* v_names_123_; lean_object* v_levels_124_; lean_object* v_exprs_125_; lean_object* v_constMap_126_; lean_object* v_constOrder_127_; lean_object* v_lineNo_128_; lean_object* v_names_134_; lean_object* v_levels_135_; lean_object* v_exprs_136_; lean_object* v_constMap_137_; lean_object* v_constOrder_138_; lean_object* v_lineNo_139_; lean_object* v___x_140_; uint8_t v___x_141_; 
v_names_134_ = lean_ctor_get(v_a_120_, 0);
v_levels_135_ = lean_ctor_get(v_a_120_, 1);
v_exprs_136_ = lean_ctor_get(v_a_120_, 2);
v_constMap_137_ = lean_ctor_get(v_a_120_, 3);
v_constOrder_138_ = lean_ctor_get(v_a_120_, 4);
v_lineNo_139_ = lean_ctor_get(v_a_120_, 5);
v___x_140_ = lean_array_get_size(v_levels_135_);
v___x_141_ = lean_nat_dec_eq(v_uidx_118_, v___x_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
lean_dec(v_l_119_);
v___x_142_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_143_ = l_Nat_reprFast(v_uidx_118_);
v___x_144_ = lean_string_append(v___x_142_, v___x_143_);
lean_dec_ref(v___x_143_);
v___x_145_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_146_ = lean_string_append(v___x_144_, v___x_145_);
v___x_147_ = l_Nat_reprFast(v___x_140_);
v___x_148_ = lean_string_append(v___x_146_, v___x_147_);
lean_dec_ref(v___x_147_);
v___x_149_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_148_, v_a_120_);
lean_dec_ref(v_a_120_);
lean_dec_ref(v___x_148_);
return v___x_149_;
}
else
{
lean_inc(v_lineNo_139_);
lean_inc_ref(v_constOrder_138_);
lean_inc_ref(v_constMap_137_);
lean_inc_ref(v_exprs_136_);
lean_inc_ref(v_levels_135_);
lean_inc_ref(v_names_134_);
lean_dec_ref(v_a_120_);
v_names_123_ = v_names_134_;
v_levels_124_ = v_levels_135_;
v_exprs_125_ = v_exprs_136_;
v_constMap_126_ = v_constMap_137_;
v_constOrder_127_ = v_constOrder_138_;
v_lineNo_128_ = v_lineNo_139_;
goto v___jp_122_;
}
v___jp_122_:
{
lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_129_ = lean_box(0);
v___x_130_ = lean_array_push(v_levels_124_, v_l_119_);
v___x_131_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_131_, 0, v_names_123_);
lean_ctor_set(v___x_131_, 1, v___x_130_);
lean_ctor_set(v___x_131_, 2, v_exprs_125_);
lean_ctor_set(v___x_131_, 3, v_constMap_126_);
lean_ctor_set(v___x_131_, 4, v_constOrder_127_);
lean_ctor_set(v___x_131_, 5, v_lineNo_128_);
v___x_132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_129_);
lean_ctor_set(v___x_132_, 1, v___x_131_);
v___x_133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___boxed(lean_object* v_uidx_150_, lean_object* v_l_151_, lean_object* v_a_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(v_uidx_150_, v_l_151_, v_a_152_);
lean_dec(v_uidx_150_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(lean_object* v_eidx_156_, lean_object* v_a_157_){
_start:
{
lean_object* v_exprs_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v_exprs_159_ = lean_ctor_get(v_a_157_, 2);
v___x_160_ = lean_array_get_size(v_exprs_159_);
v___x_161_ = lean_nat_dec_lt(v_eidx_156_, v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_162_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_163_ = l_Nat_reprFast(v_eidx_156_);
v___x_164_ = lean_string_append(v___x_162_, v___x_163_);
lean_dec_ref(v___x_163_);
v___x_165_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_164_, v_a_157_);
lean_dec_ref(v_a_157_);
lean_dec_ref(v___x_164_);
return v___x_165_;
}
else
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_166_ = lean_array_fget(v_exprs_159_, v_eidx_156_);
v___x_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
lean_ctor_set(v___x_167_, 1, v_a_157_);
v___x_168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___boxed(lean_object* v_eidx_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(v_eidx_169_, v_a_170_);
lean_dec(v_eidx_169_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(lean_object* v_eidx_174_, lean_object* v_e_175_, lean_object* v_a_176_){
_start:
{
lean_object* v_names_179_; lean_object* v_levels_180_; lean_object* v_exprs_181_; lean_object* v_constMap_182_; lean_object* v_constOrder_183_; lean_object* v_lineNo_184_; lean_object* v_names_190_; lean_object* v_levels_191_; lean_object* v_exprs_192_; lean_object* v_constMap_193_; lean_object* v_constOrder_194_; lean_object* v_lineNo_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_names_190_ = lean_ctor_get(v_a_176_, 0);
v_levels_191_ = lean_ctor_get(v_a_176_, 1);
v_exprs_192_ = lean_ctor_get(v_a_176_, 2);
v_constMap_193_ = lean_ctor_get(v_a_176_, 3);
v_constOrder_194_ = lean_ctor_get(v_a_176_, 4);
v_lineNo_195_ = lean_ctor_get(v_a_176_, 5);
v___x_196_ = lean_array_get_size(v_exprs_192_);
v___x_197_ = lean_nat_dec_eq(v_eidx_174_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
lean_dec_ref(v_e_175_);
v___x_198_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_199_ = l_Nat_reprFast(v_eidx_174_);
v___x_200_ = lean_string_append(v___x_198_, v___x_199_);
lean_dec_ref(v___x_199_);
v___x_201_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_202_ = lean_string_append(v___x_200_, v___x_201_);
v___x_203_ = l_Nat_reprFast(v___x_196_);
v___x_204_ = lean_string_append(v___x_202_, v___x_203_);
lean_dec_ref(v___x_203_);
v___x_205_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_204_, v_a_176_);
lean_dec_ref(v_a_176_);
lean_dec_ref(v___x_204_);
return v___x_205_;
}
else
{
lean_inc(v_lineNo_195_);
lean_inc_ref(v_constOrder_194_);
lean_inc_ref(v_constMap_193_);
lean_inc_ref(v_exprs_192_);
lean_inc_ref(v_levels_191_);
lean_inc_ref(v_names_190_);
lean_dec_ref(v_a_176_);
v_names_179_ = v_names_190_;
v_levels_180_ = v_levels_191_;
v_exprs_181_ = v_exprs_192_;
v_constMap_182_ = v_constMap_193_;
v_constOrder_183_ = v_constOrder_194_;
v_lineNo_184_ = v_lineNo_195_;
goto v___jp_178_;
}
v___jp_178_:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_185_ = lean_box(0);
v___x_186_ = lean_array_push(v_exprs_181_, v_e_175_);
v___x_187_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_187_, 0, v_names_179_);
lean_ctor_set(v___x_187_, 1, v_levels_180_);
lean_ctor_set(v___x_187_, 2, v___x_186_);
lean_ctor_set(v___x_187_, 3, v_constMap_182_);
lean_ctor_set(v___x_187_, 4, v_constOrder_183_);
lean_ctor_set(v___x_187_, 5, v_lineNo_184_);
v___x_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_188_, 0, v___x_185_);
lean_ctor_set(v___x_188_, 1, v___x_187_);
v___x_189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_189_, 0, v___x_188_);
return v___x_189_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___boxed(lean_object* v_eidx_206_, lean_object* v_e_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(v_eidx_206_, v_e_207_, v_a_208_);
lean_dec(v_eidx_206_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(lean_object* v_name_214_, lean_object* v_d_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_names_218_; lean_object* v_levels_219_; lean_object* v_exprs_220_; lean_object* v_constMap_221_; lean_object* v_constOrder_222_; lean_object* v_lineNo_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v_names_227_; lean_object* v_levels_228_; lean_object* v_exprs_229_; lean_object* v_constMap_230_; lean_object* v_constOrder_231_; lean_object* v_lineNo_232_; uint8_t v___x_239_; 
v_names_218_ = lean_ctor_get(v_a_216_, 0);
v_levels_219_ = lean_ctor_get(v_a_216_, 1);
v_exprs_220_ = lean_ctor_get(v_a_216_, 2);
v_constMap_221_ = lean_ctor_get(v_a_216_, 3);
v_constOrder_222_ = lean_ctor_get(v_a_216_, 4);
v_lineNo_223_ = lean_ctor_get(v_a_216_, 5);
v___x_224_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0));
v___x_225_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1));
lean_inc(v_name_214_);
v___x_239_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_224_, v___x_225_, v_constMap_221_, v_name_214_);
if (v___x_239_ == 0)
{
lean_inc(v_lineNo_223_);
lean_inc_ref(v_constOrder_222_);
lean_inc_ref(v_constMap_221_);
lean_inc_ref(v_exprs_220_);
lean_inc_ref(v_levels_219_);
lean_inc_ref(v_names_218_);
lean_dec_ref(v_a_216_);
v_names_227_ = v_names_218_;
v_levels_228_ = v_levels_219_;
v_exprs_229_ = v_exprs_220_;
v_constMap_230_ = v_constMap_221_;
v_constOrder_231_ = v_constOrder_222_;
v_lineNo_232_ = v_lineNo_223_;
goto v___jp_226_;
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
lean_dec_ref(v_d_215_);
v___x_240_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_241_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_214_, v___x_239_);
v___x_242_ = lean_string_append(v___x_240_, v___x_241_);
lean_dec_ref(v___x_241_);
v___x_243_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_242_, v_a_216_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v___x_242_);
return v___x_243_;
}
v___jp_226_:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_233_ = lean_box(0);
lean_inc(v_name_214_);
v___x_234_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_224_, v___x_225_, v_constMap_230_, v_name_214_, v_d_215_);
v___x_235_ = lean_array_push(v_constOrder_231_, v_name_214_);
v___x_236_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_236_, 0, v_names_227_);
lean_ctor_set(v___x_236_, 1, v_levels_228_);
lean_ctor_set(v___x_236_, 2, v_exprs_229_);
lean_ctor_set(v___x_236_, 3, v___x_234_);
lean_ctor_set(v___x_236_, 4, v___x_235_);
lean_ctor_set(v___x_236_, 5, v_lineNo_232_);
v___x_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_233_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
v___x_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
return v___x_238_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___boxed(lean_object* v_name_244_, lean_object* v_d_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(v_name_244_, v_d_245_, v_a_246_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(lean_object* v_x_249_, lean_object* v_x_250_, lean_object* v___y_251_){
_start:
{
if (!lean_is_scalar(v_x_249_))
{
lean_object* v_head_256_; lean_object* v_tail_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_284_; 
v_head_256_ = lean_ctor_get(v_x_249_, 0);
v_tail_257_ = lean_ctor_get(v_x_249_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v_x_249_);
if (v_isSharedCheck_284_ == 0)
{
v___x_259_ = v_x_249_;
v_isShared_260_ = v_isSharedCheck_284_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_tail_257_);
lean_inc(v_head_256_);
lean_dec(v_x_249_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_284_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v_fst_262_; lean_object* v_snd_263_; lean_object* v_names_268_; lean_object* v___x_269_; uint8_t v___x_270_; 
v_names_268_ = lean_ctor_get(v___y_251_, 0);
v___x_269_ = lean_array_get_size(v_names_268_);
v___x_270_ = lean_nat_dec_lt(v_head_256_, v___x_269_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v_a_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_282_; 
lean_del_object(v___x_259_);
lean_dec(v_tail_257_);
lean_dec(v_x_250_);
v___x_271_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_272_ = l_Nat_reprFast(v_head_256_);
lean_dec(v_head_256_);
v___x_273_ = lean_string_append(v___x_271_, v___x_272_);
lean_dec_ref(v___x_272_);
v___x_274_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_273_, v___y_251_);
lean_dec_ref(v___y_251_);
lean_dec_ref(v___x_273_);
v_a_275_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_282_ == 0)
{
v___x_277_ = v___x_274_;
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_a_275_);
lean_dec(v___x_274_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_280_; 
if (v_isShared_278_ == 0)
{
v___x_280_ = v___x_277_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_a_275_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
}
else
{
lean_object* v___x_283_; 
v___x_283_ = lean_array_fget(v_names_268_, v_head_256_);
lean_dec(v_head_256_);
v_fst_262_ = v___x_283_;
v_snd_263_ = v___y_251_;
goto v___jp_261_;
}
v___jp_261_:
{
lean_object* v___x_265_; 
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 1, v_x_250_);
lean_ctor_set(v___x_259_, 0, v_fst_262_);
v___x_265_ = v___x_259_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_fst_262_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_x_250_);
v___x_265_ = v_reuseFailAlloc_267_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
v_x_249_ = v_tail_257_;
v_x_250_ = v___x_265_;
v___y_251_ = v_snd_263_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_253_ = l_List_reverse___redArg(v_x_250_);
v___x_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
lean_ctor_set(v___x_254_, 1, v___y_251_);
v___x_255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
return v___x_255_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0___boxed(lean_object* v_x_285_, lean_object* v_x_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(v_x_285_, v_x_286_, v___y_287_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(lean_object* v_idxs_290_, lean_object* v_a_291_){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = lean_box(0);
v___x_294_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNames_spec__0(v_idxs_290_, v___x_293_, v_a_291_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNames___boxed(lean_object* v_idxs_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_idxs_295_, v_a_296_);
return v_res_298_;
}
}
LEAN_EXPORT uint8_t l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(uint8_t v_x_299_){
_start:
{
switch(v_x_299_)
{
case 0:
{
uint8_t v___x_300_; 
v___x_300_ = 0;
return v___x_300_;
}
case 1:
{
uint8_t v___x_301_; 
v___x_301_ = 1;
return v___x_301_;
}
case 2:
{
uint8_t v___x_302_; 
v___x_302_ = 2;
return v___x_302_;
}
case 3:
{
uint8_t v___x_303_; 
v___x_303_ = 3;
return v___x_303_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo___boxed(lean_object* v_x_304_){
_start:
{
uint8_t v_x_32__boxed_305_; uint8_t v_res_306_; lean_object* v_r_307_; 
v_x_32__boxed_305_ = lean_unbox(v_x_304_);
v_res_306_ = l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(v_x_32__boxed_305_);
v_r_307_ = lean_box(v_res_306_);
return v_r_307_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(lean_object* v_x_308_, lean_object* v_a_309_){
_start:
{
if (lean_ptr_tag(v_x_308_) == 0)
{
lean_object* v_pre_311_; lean_object* v_s_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_332_; 
v_pre_311_ = lean_ctor_get(v_x_308_, 0);
v_s_312_ = lean_ctor_get(v_x_308_, 1);
v_isSharedCheck_332_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_332_ == 0)
{
v___x_314_ = v_x_308_;
v_isShared_315_ = v_isSharedCheck_332_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_s_312_);
lean_inc(v_pre_311_);
lean_dec(v_x_308_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_332_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v_fst_317_; lean_object* v_snd_318_; lean_object* v_names_324_; lean_object* v___x_325_; uint8_t v___x_326_; 
v_names_324_ = lean_ctor_get(v_a_309_, 0);
v___x_325_ = lean_array_get_size(v_names_324_);
v___x_326_ = lean_nat_dec_lt(v_pre_311_, v___x_325_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
lean_del_object(v___x_314_);
lean_dec_ref(v_s_312_);
v___x_327_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_328_ = l_Nat_reprFast(v_pre_311_);
lean_dec(v_pre_311_);
v___x_329_ = lean_string_append(v___x_327_, v___x_328_);
lean_dec_ref(v___x_328_);
v___x_330_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_329_, v_a_309_);
lean_dec_ref(v_a_309_);
lean_dec_ref(v___x_329_);
return v___x_330_;
}
else
{
lean_object* v___x_331_; 
v___x_331_ = lean_array_fget(v_names_324_, v_pre_311_);
lean_dec(v_pre_311_);
v_fst_317_ = v___x_331_;
v_snd_318_ = v_a_309_;
goto v___jp_316_;
}
v___jp_316_:
{
lean_object* v___x_319_; lean_object* v___x_321_; 
v___x_319_ = l_Lean_Name_str___override(v_fst_317_, v_s_312_);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 1, v_snd_318_);
lean_ctor_set(v___x_314_, 0, v___x_319_);
v___x_321_ = v___x_314_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_319_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_snd_318_);
v___x_321_ = v_reuseFailAlloc_323_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_322_; 
v___x_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
return v___x_322_;
}
}
}
}
else
{
lean_object* v_pre_333_; lean_object* v_n_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_354_; 
v_pre_333_ = lean_ctor_get(v_x_308_, 0);
v_n_334_ = lean_ctor_get(v_x_308_, 1);
v_isSharedCheck_354_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_354_ == 0)
{
v___x_336_ = v_x_308_;
v_isShared_337_ = v_isSharedCheck_354_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_n_334_);
lean_inc(v_pre_333_);
lean_dec(v_x_308_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_354_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v_fst_339_; lean_object* v_snd_340_; lean_object* v_names_346_; lean_object* v___x_347_; uint8_t v___x_348_; 
v_names_346_ = lean_ctor_get(v_a_309_, 0);
v___x_347_ = lean_array_get_size(v_names_346_);
v___x_348_ = lean_nat_dec_lt(v_pre_333_, v___x_347_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
lean_del_object(v___x_336_);
lean_dec(v_n_334_);
v___x_349_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_350_ = l_Nat_reprFast(v_pre_333_);
lean_dec(v_pre_333_);
v___x_351_ = lean_string_append(v___x_349_, v___x_350_);
lean_dec_ref(v___x_350_);
v___x_352_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_351_, v_a_309_);
lean_dec_ref(v_a_309_);
lean_dec_ref(v___x_351_);
return v___x_352_;
}
else
{
lean_object* v___x_353_; 
v___x_353_ = lean_array_fget(v_names_346_, v_pre_333_);
lean_dec(v_pre_333_);
v_fst_339_ = v___x_353_;
v_snd_340_ = v_a_309_;
goto v___jp_338_;
}
v___jp_338_:
{
lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_341_ = l_Lean_Name_num___override(v_fst_339_, v_n_334_);
if (v_isShared_337_ == 0)
{
lean_ctor_set_tag(v___x_336_, 0);
lean_ctor_set(v___x_336_, 1, v_snd_340_);
lean_ctor_set(v___x_336_, 0, v___x_341_);
v___x_343_ = v___x_336_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_snd_340_);
v___x_343_ = v_reuseFailAlloc_345_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
lean_object* v___x_344_; 
v___x_344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_344_, 0, v___x_343_);
return v___x_344_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf___boxed(lean_object* v_x_355_, lean_object* v_a_356_, lean_object* v_a_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(v_x_355_, v_a_356_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(lean_object* v_x_359_, lean_object* v_a_360_){
_start:
{
lean_object* v___y_363_; lean_object* v_fst_364_; lean_object* v_snd_365_; lean_object* v_fst_370_; lean_object* v_snd_371_; lean_object* v___y_376_; lean_object* v_fst_377_; lean_object* v_snd_378_; lean_object* v_fst_383_; lean_object* v_snd_384_; 
switch(lean_ptr_tag(v_x_359_))
{
case 0:
{
lean_object* v_u_388_; lean_object* v_levels_389_; lean_object* v___x_390_; uint8_t v___x_391_; 
v_u_388_ = lean_ctor_get(v_x_359_, 0);
v_levels_389_ = lean_ctor_get(v_a_360_, 1);
v___x_390_ = lean_array_get_size(v_levels_389_);
v___x_391_ = lean_nat_dec_lt(v_u_388_, v___x_390_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_392_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_393_ = l_Nat_reprFast(v_u_388_);
v___x_394_ = lean_string_append(v___x_392_, v___x_393_);
lean_dec_ref(v___x_393_);
v___x_395_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_394_, v_a_360_);
lean_dec_ref(v_a_360_);
lean_dec_ref(v___x_394_);
return v___x_395_;
}
else
{
lean_object* v___x_396_; 
v___x_396_ = lean_array_fget(v_levels_389_, v_u_388_);
v_fst_370_ = v___x_396_;
v_snd_371_ = v_a_360_;
goto v___jp_369_;
}
}
case 1:
{
lean_object* v_u_397_; lean_object* v_v_398_; lean_object* v_fst_400_; lean_object* v_snd_401_; lean_object* v_levels_402_; lean_object* v_levels_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v_u_397_ = lean_ctor_get(v_x_359_, 0);
v_v_398_ = lean_ctor_get(v_x_359_, 1);
v_levels_410_ = lean_ctor_get(v_a_360_, 1);
v___x_411_ = lean_array_get_size(v_levels_410_);
v___x_412_ = lean_nat_dec_lt(v_u_397_, v___x_411_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_413_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_414_ = l_Nat_reprFast(v_u_397_);
v___x_415_ = lean_string_append(v___x_413_, v___x_414_);
lean_dec_ref(v___x_414_);
v___x_416_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_415_, v_a_360_);
lean_dec_ref(v_a_360_);
lean_dec_ref(v___x_415_);
return v___x_416_;
}
else
{
lean_object* v___x_417_; 
lean_inc_ref(v_levels_410_);
v___x_417_ = lean_array_fget(v_levels_410_, v_u_397_);
v_fst_400_ = v___x_417_;
v_snd_401_ = v_a_360_;
v_levels_402_ = v_levels_410_;
goto v___jp_399_;
}
v___jp_399_:
{
lean_object* v___x_403_; uint8_t v___x_404_; 
v___x_403_ = lean_array_get_size(v_levels_402_);
v___x_404_ = lean_nat_dec_lt(v_v_398_, v___x_403_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
lean_dec_ref(v_levels_402_);
lean_dec(v_fst_400_);
v___x_405_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_406_ = l_Nat_reprFast(v_v_398_);
v___x_407_ = lean_string_append(v___x_405_, v___x_406_);
lean_dec_ref(v___x_406_);
v___x_408_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_407_, v_snd_401_);
lean_dec_ref(v_snd_401_);
lean_dec_ref(v___x_407_);
return v___x_408_;
}
else
{
lean_object* v___x_409_; 
v___x_409_ = lean_array_fget(v_levels_402_, v_v_398_);
lean_dec_ref(v_levels_402_);
v___y_376_ = v_fst_400_;
v_fst_377_ = v___x_409_;
v_snd_378_ = v_snd_401_;
goto v___jp_375_;
}
}
}
case 2:
{
lean_object* v_u_418_; lean_object* v_v_419_; lean_object* v_fst_421_; lean_object* v_snd_422_; lean_object* v_levels_423_; lean_object* v_levels_431_; lean_object* v___x_432_; uint8_t v___x_433_; 
v_u_418_ = lean_ctor_get(v_x_359_, 0);
v_v_419_ = lean_ctor_get(v_x_359_, 1);
v_levels_431_ = lean_ctor_get(v_a_360_, 1);
v___x_432_ = lean_array_get_size(v_levels_431_);
v___x_433_ = lean_nat_dec_lt(v_u_418_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_434_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_435_ = l_Nat_reprFast(v_u_418_);
v___x_436_ = lean_string_append(v___x_434_, v___x_435_);
lean_dec_ref(v___x_435_);
v___x_437_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_436_, v_a_360_);
lean_dec_ref(v_a_360_);
lean_dec_ref(v___x_436_);
return v___x_437_;
}
else
{
lean_object* v___x_438_; 
lean_inc_ref(v_levels_431_);
v___x_438_ = lean_array_fget(v_levels_431_, v_u_418_);
v_fst_421_ = v___x_438_;
v_snd_422_ = v_a_360_;
v_levels_423_ = v_levels_431_;
goto v___jp_420_;
}
v___jp_420_:
{
lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_424_ = lean_array_get_size(v_levels_423_);
v___x_425_ = lean_nat_dec_lt(v_v_419_, v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
lean_dec_ref(v_levels_423_);
lean_dec(v_fst_421_);
v___x_426_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_427_ = l_Nat_reprFast(v_v_419_);
v___x_428_ = lean_string_append(v___x_426_, v___x_427_);
lean_dec_ref(v___x_427_);
v___x_429_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_428_, v_snd_422_);
lean_dec_ref(v_snd_422_);
lean_dec_ref(v___x_428_);
return v___x_429_;
}
else
{
lean_object* v___x_430_; 
v___x_430_ = lean_array_fget(v_levels_423_, v_v_419_);
lean_dec_ref(v_levels_423_);
v___y_363_ = v_fst_421_;
v_fst_364_ = v___x_430_;
v_snd_365_ = v_snd_422_;
goto v___jp_362_;
}
}
}
case 3:
{
lean_object* v_n_439_; lean_object* v_names_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v_n_439_ = lean_ctor_get(v_x_359_, 0);
v_names_440_ = lean_ctor_get(v_a_360_, 0);
v___x_441_ = lean_array_get_size(v_names_440_);
v___x_442_ = lean_nat_dec_lt(v_n_439_, v___x_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_454_; 
v___x_443_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_444_ = l_Nat_reprFast(v_n_439_);
v___x_445_ = lean_string_append(v___x_443_, v___x_444_);
lean_dec_ref(v___x_444_);
v___x_446_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_445_, v_a_360_);
lean_dec_ref(v_a_360_);
lean_dec_ref(v___x_445_);
v_a_447_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_454_ == 0)
{
v___x_449_ = v___x_446_;
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_452_; 
if (v_isShared_450_ == 0)
{
v___x_452_ = v___x_449_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_a_447_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
else
{
lean_object* v___x_455_; 
v___x_455_ = lean_array_fget(v_names_440_, v_n_439_);
v_fst_383_ = v___x_455_;
v_snd_384_ = v_a_360_;
goto v___jp_382_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_362_:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_366_ = l_Lean_Level_imax___override(v___y_363_, v_fst_364_);
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
lean_ctor_set(v___x_367_, 1, v_snd_365_);
v___x_368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
return v___x_368_;
}
v___jp_369_:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_372_ = l_Lean_Level_succ___override(v_fst_370_);
v___x_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
lean_ctor_set(v___x_373_, 1, v_snd_371_);
v___x_374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_374_, 0, v___x_373_);
return v___x_374_;
}
v___jp_375_:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = l_Lean_Level_max___override(v___y_376_, v_fst_377_);
v___x_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
lean_ctor_set(v___x_380_, 1, v_snd_378_);
v___x_381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
return v___x_381_;
}
v___jp_382_:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_385_ = l_Lean_Level_param___override(v_fst_383_);
v___x_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
lean_ctor_set(v___x_386_, 1, v_snd_384_);
v___x_387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf___boxed(lean_object* v_x_456_, lean_object* v_a_457_, lean_object* v_a_458_){
_start:
{
lean_object* v_res_459_; 
v_res_459_ = l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(v_x_456_, v_a_457_);
lean_dec_ref(v_x_456_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(lean_object* v_x_460_, lean_object* v_x_461_, lean_object* v___y_462_){
_start:
{
if (!lean_is_scalar(v_x_460_))
{
lean_object* v_head_467_; lean_object* v_tail_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_495_; 
v_head_467_ = lean_ctor_get(v_x_460_, 0);
v_tail_468_ = lean_ctor_get(v_x_460_, 1);
v_isSharedCheck_495_ = !lean_is_exclusive(v_x_460_);
if (v_isSharedCheck_495_ == 0)
{
v___x_470_ = v_x_460_;
v_isShared_471_ = v_isSharedCheck_495_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_tail_468_);
lean_inc(v_head_467_);
lean_dec(v_x_460_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_495_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v_fst_473_; lean_object* v_snd_474_; lean_object* v_levels_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v_levels_479_ = lean_ctor_get(v___y_462_, 1);
v___x_480_ = lean_array_get_size(v_levels_479_);
v___x_481_ = lean_nat_dec_lt(v_head_467_, v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_493_; 
lean_del_object(v___x_470_);
lean_dec(v_tail_468_);
lean_dec(v_x_461_);
v___x_482_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_483_ = l_Nat_reprFast(v_head_467_);
lean_dec(v_head_467_);
v___x_484_ = lean_string_append(v___x_482_, v___x_483_);
lean_dec_ref(v___x_483_);
v___x_485_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_484_, v___y_462_);
lean_dec_ref(v___y_462_);
lean_dec_ref(v___x_484_);
v_a_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_493_ == 0)
{
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_491_; 
if (v_isShared_489_ == 0)
{
v___x_491_ = v___x_488_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_a_486_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
else
{
lean_object* v___x_494_; 
v___x_494_ = lean_array_fget(v_levels_479_, v_head_467_);
lean_dec(v_head_467_);
v_fst_473_ = v___x_494_;
v_snd_474_ = v___y_462_;
goto v___jp_472_;
}
v___jp_472_:
{
lean_object* v___x_476_; 
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 1, v_x_461_);
lean_ctor_set(v___x_470_, 0, v_fst_473_);
v___x_476_ = v___x_470_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_fst_473_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v_x_461_);
v___x_476_ = v_reuseFailAlloc_478_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
v_x_460_ = v_tail_468_;
v_x_461_ = v___x_476_;
v___y_462_ = v_snd_474_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_464_ = l_List_reverse___redArg(v_x_461_);
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
lean_ctor_set(v___x_465_, 1, v___y_462_);
v___x_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
return v___x_466_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0___boxed(lean_object* v_x_496_, lean_object* v_x_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(v_x_496_, v_x_497_, v___y_498_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(lean_object* v_x_501_, lean_object* v_a_502_){
_start:
{
lean_object* v___y_505_; lean_object* v_fst_506_; lean_object* v_snd_507_; lean_object* v_fst_512_; lean_object* v_snd_513_; lean_object* v_fst_518_; lean_object* v_snd_519_; 
switch(lean_ptr_tag(v_x_501_))
{
case 0:
{
lean_object* v_k_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_533_; 
v_k_524_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_533_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_533_ == 0)
{
v___x_526_ = v_x_501_;
v_isShared_527_ = v_isSharedCheck_533_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_k_524_);
lean_dec(v_x_501_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_533_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_531_; 
v___x_528_ = l_Lean_Expr_bvar___override(v_k_524_);
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_528_);
lean_ctor_set(v___x_529_, 1, v_a_502_);
if (v_isShared_527_ == 0)
{
lean_ctor_set(v___x_526_, 0, v___x_529_);
v___x_531_ = v___x_526_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___x_529_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
case 1:
{
lean_object* v_u_534_; lean_object* v_levels_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v_u_534_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_u_534_);
lean_dec_ref_known(v_x_501_, 1);
v_levels_535_ = lean_ctor_get(v_a_502_, 1);
v___x_536_ = lean_array_get_size(v_levels_535_);
v___x_537_ = lean_nat_dec_lt(v_u_534_, v___x_536_);
if (v___x_537_ == 0)
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v_a_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_549_; 
v___x_538_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_539_ = l_Nat_reprFast(v_u_534_);
lean_dec(v_u_534_);
v___x_540_ = lean_string_append(v___x_538_, v___x_539_);
lean_dec_ref(v___x_539_);
v___x_541_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_540_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_540_);
v_a_542_ = lean_ctor_get(v___x_541_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v___x_541_);
if (v_isSharedCheck_549_ == 0)
{
v___x_544_ = v___x_541_;
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_a_542_);
lean_dec(v___x_541_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_547_; 
if (v_isShared_545_ == 0)
{
v___x_547_ = v___x_544_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_a_542_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
else
{
lean_object* v___x_550_; 
v___x_550_ = lean_array_fget(v_levels_535_, v_u_534_);
lean_dec(v_u_534_);
v_fst_512_ = v___x_550_;
v_snd_513_ = v_a_502_;
goto v___jp_511_;
}
}
case 2:
{
lean_object* v_name_551_; lean_object* v_us_552_; lean_object* v_fst_554_; lean_object* v_snd_555_; lean_object* v_names_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v_name_551_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_551_);
v_us_552_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_us_552_);
lean_dec_ref_known(v_x_501_, 2);
v_names_584_ = lean_ctor_get(v_a_502_, 0);
v___x_585_ = lean_array_get_size(v_names_584_);
v___x_586_ = lean_nat_dec_lt(v_name_551_, v___x_585_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v_a_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_598_; 
lean_dec(v_us_552_);
v___x_587_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_588_ = l_Nat_reprFast(v_name_551_);
lean_dec(v_name_551_);
v___x_589_ = lean_string_append(v___x_587_, v___x_588_);
lean_dec_ref(v___x_588_);
v___x_590_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_589_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_589_);
v_a_591_ = lean_ctor_get(v___x_590_, 0);
v_isSharedCheck_598_ = !lean_is_exclusive(v___x_590_);
if (v_isSharedCheck_598_ == 0)
{
v___x_593_ = v___x_590_;
v_isShared_594_ = v_isSharedCheck_598_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_a_591_);
lean_dec(v___x_590_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_598_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_596_; 
if (v_isShared_594_ == 0)
{
v___x_596_ = v___x_593_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_a_591_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
else
{
lean_object* v___x_599_; 
v___x_599_ = lean_array_fget(v_names_584_, v_name_551_);
lean_dec(v_name_551_);
v_fst_554_ = v___x_599_;
v_snd_555_ = v_a_502_;
goto v___jp_553_;
}
v___jp_553_:
{
lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_556_ = lean_box(0);
v___x_557_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_exprOf_spec__0(v_us_552_, v___x_556_, v_snd_555_);
if (lean_ptr_tag(v___x_557_) == 0)
{
lean_object* v_a_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_575_; 
v_a_558_ = lean_ctor_get(v___x_557_, 0);
v_isSharedCheck_575_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_575_ == 0)
{
v___x_560_ = v___x_557_;
v_isShared_561_ = v_isSharedCheck_575_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_a_558_);
lean_dec(v___x_557_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_575_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v_fst_562_; lean_object* v_snd_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_574_; 
v_fst_562_ = lean_ctor_get(v_a_558_, 0);
v_snd_563_ = lean_ctor_get(v_a_558_, 1);
v_isSharedCheck_574_ = !lean_is_exclusive(v_a_558_);
if (v_isSharedCheck_574_ == 0)
{
v___x_565_ = v_a_558_;
v_isShared_566_ = v_isSharedCheck_574_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_snd_563_);
lean_inc(v_fst_562_);
lean_dec(v_a_558_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_574_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_567_; lean_object* v___x_569_; 
v___x_567_ = l_Lean_Expr_const___override(v_fst_554_, v_fst_562_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 0, v___x_567_);
v___x_569_ = v___x_565_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_snd_563_);
v___x_569_ = v_reuseFailAlloc_573_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v___x_571_; 
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 0, v___x_569_);
v___x_571_ = v___x_560_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_569_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
return v___x_571_;
}
}
}
}
}
else
{
lean_object* v_a_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_583_; 
lean_dec(v_fst_554_);
v_a_576_ = lean_ctor_get(v___x_557_, 0);
v_isSharedCheck_583_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_583_ == 0)
{
v___x_578_ = v___x_557_;
v_isShared_579_ = v_isSharedCheck_583_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_a_576_);
lean_dec(v___x_557_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_583_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_581_; 
if (v_isShared_579_ == 0)
{
v___x_581_ = v___x_578_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_a_576_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
}
}
case 3:
{
lean_object* v_fn_600_; lean_object* v_arg_601_; lean_object* v_fst_603_; lean_object* v_snd_604_; lean_object* v_exprs_605_; lean_object* v_exprs_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v_fn_600_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_fn_600_);
v_arg_601_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_arg_601_);
lean_dec_ref_known(v_x_501_, 2);
v_exprs_613_ = lean_ctor_get(v_a_502_, 2);
v___x_614_ = lean_array_get_size(v_exprs_613_);
v___x_615_ = lean_nat_dec_lt(v_fn_600_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
lean_dec(v_arg_601_);
v___x_616_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_617_ = l_Nat_reprFast(v_fn_600_);
lean_dec(v_fn_600_);
v___x_618_ = lean_string_append(v___x_616_, v___x_617_);
lean_dec_ref(v___x_617_);
v___x_619_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_618_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_618_);
return v___x_619_;
}
else
{
lean_object* v___x_620_; 
lean_inc_ref(v_exprs_613_);
v___x_620_ = lean_array_fget(v_exprs_613_, v_fn_600_);
lean_dec(v_fn_600_);
v_fst_603_ = v___x_620_;
v_snd_604_ = v_a_502_;
v_exprs_605_ = v_exprs_613_;
goto v___jp_602_;
}
v___jp_602_:
{
lean_object* v___x_606_; uint8_t v___x_607_; 
v___x_606_ = lean_array_get_size(v_exprs_605_);
v___x_607_ = lean_nat_dec_lt(v_arg_601_, v___x_606_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
lean_dec_ref(v_exprs_605_);
lean_dec_ref(v_fst_603_);
v___x_608_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_609_ = l_Nat_reprFast(v_arg_601_);
lean_dec(v_arg_601_);
v___x_610_ = lean_string_append(v___x_608_, v___x_609_);
lean_dec_ref(v___x_609_);
v___x_611_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_610_, v_snd_604_);
lean_dec_ref(v_snd_604_);
lean_dec_ref(v___x_610_);
return v___x_611_;
}
else
{
lean_object* v___x_612_; 
v___x_612_ = lean_array_fget(v_exprs_605_, v_arg_601_);
lean_dec(v_arg_601_);
lean_dec_ref(v_exprs_605_);
v___y_505_ = v_fst_603_;
v_fst_506_ = v___x_612_;
v_snd_507_ = v_snd_604_;
goto v___jp_504_;
}
}
}
case 4:
{
lean_object* v_name_621_; uint8_t v_binderInfo_622_; lean_object* v_type_623_; lean_object* v_body_624_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v_fst_628_; lean_object* v_snd_629_; lean_object* v___y_635_; lean_object* v_fst_636_; lean_object* v_snd_637_; lean_object* v_exprs_638_; lean_object* v_fst_647_; lean_object* v_snd_648_; lean_object* v_exprs_649_; lean_object* v_names_657_; lean_object* v_exprs_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
v_name_621_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_621_);
v_binderInfo_622_ = lean_ctor_get_uint8(v_x_501_, sizeof(void*)*3);
v_type_623_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_type_623_);
v_body_624_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_body_624_);
lean_dec_ref_known(v_x_501_, 3);
v_names_657_ = lean_ctor_get(v_a_502_, 0);
v_exprs_658_ = lean_ctor_get(v_a_502_, 2);
v___x_659_ = lean_array_get_size(v_names_657_);
v___x_660_ = lean_nat_dec_lt(v_name_621_, v___x_659_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v_a_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_672_; 
lean_dec(v_body_624_);
lean_dec(v_type_623_);
v___x_661_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_662_ = l_Nat_reprFast(v_name_621_);
lean_dec(v_name_621_);
v___x_663_ = lean_string_append(v___x_661_, v___x_662_);
lean_dec_ref(v___x_662_);
v___x_664_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_663_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_663_);
v_a_665_ = lean_ctor_get(v___x_664_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v___x_664_);
if (v_isSharedCheck_672_ == 0)
{
v___x_667_ = v___x_664_;
v_isShared_668_ = v_isSharedCheck_672_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_a_665_);
lean_dec(v___x_664_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_672_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_670_; 
if (v_isShared_668_ == 0)
{
v___x_670_ = v___x_667_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_a_665_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
else
{
lean_object* v___x_673_; 
lean_inc_ref(v_exprs_658_);
v___x_673_ = lean_array_fget(v_names_657_, v_name_621_);
lean_dec(v_name_621_);
v_fst_647_ = v___x_673_;
v_snd_648_ = v_a_502_;
v_exprs_649_ = v_exprs_658_;
goto v___jp_646_;
}
v___jp_625_:
{
uint8_t v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_630_ = l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(v_binderInfo_622_);
v___x_631_ = l_Lean_Expr_lam___override(v___y_626_, v___y_627_, v_fst_628_, v___x_630_);
v___x_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v_snd_629_);
v___x_633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
return v___x_633_;
}
v___jp_634_:
{
lean_object* v___x_639_; uint8_t v___x_640_; 
v___x_639_ = lean_array_get_size(v_exprs_638_);
v___x_640_ = lean_nat_dec_lt(v_body_624_, v___x_639_);
if (v___x_640_ == 0)
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
lean_dec_ref(v_exprs_638_);
lean_dec_ref(v_fst_636_);
lean_dec(v___y_635_);
v___x_641_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_642_ = l_Nat_reprFast(v_body_624_);
lean_dec(v_body_624_);
v___x_643_ = lean_string_append(v___x_641_, v___x_642_);
lean_dec_ref(v___x_642_);
v___x_644_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_643_, v_snd_637_);
lean_dec_ref(v_snd_637_);
lean_dec_ref(v___x_643_);
return v___x_644_;
}
else
{
lean_object* v___x_645_; 
v___x_645_ = lean_array_fget(v_exprs_638_, v_body_624_);
lean_dec(v_body_624_);
lean_dec_ref(v_exprs_638_);
v___y_626_ = v___y_635_;
v___y_627_ = v_fst_636_;
v_fst_628_ = v___x_645_;
v_snd_629_ = v_snd_637_;
goto v___jp_625_;
}
}
v___jp_646_:
{
lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_650_ = lean_array_get_size(v_exprs_649_);
v___x_651_ = lean_nat_dec_lt(v_type_623_, v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
lean_dec_ref(v_exprs_649_);
lean_dec(v_fst_647_);
lean_dec(v_body_624_);
v___x_652_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_653_ = l_Nat_reprFast(v_type_623_);
lean_dec(v_type_623_);
v___x_654_ = lean_string_append(v___x_652_, v___x_653_);
lean_dec_ref(v___x_653_);
v___x_655_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_654_, v_snd_648_);
lean_dec_ref(v_snd_648_);
lean_dec_ref(v___x_654_);
return v___x_655_;
}
else
{
lean_object* v___x_656_; 
v___x_656_ = lean_array_fget(v_exprs_649_, v_type_623_);
lean_dec(v_type_623_);
v___y_635_ = v_fst_647_;
v_fst_636_ = v___x_656_;
v_snd_637_ = v_snd_648_;
v_exprs_638_ = v_exprs_649_;
goto v___jp_634_;
}
}
}
case 5:
{
lean_object* v_name_674_; uint8_t v_binderInfo_675_; lean_object* v_type_676_; lean_object* v_body_677_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v_fst_681_; lean_object* v_snd_682_; lean_object* v___y_688_; lean_object* v_fst_689_; lean_object* v_snd_690_; lean_object* v_exprs_691_; lean_object* v_fst_700_; lean_object* v_snd_701_; lean_object* v_exprs_702_; lean_object* v_names_710_; lean_object* v_exprs_711_; lean_object* v___x_712_; uint8_t v___x_713_; 
v_name_674_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_674_);
v_binderInfo_675_ = lean_ctor_get_uint8(v_x_501_, sizeof(void*)*3);
v_type_676_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_type_676_);
v_body_677_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_body_677_);
lean_dec_ref_known(v_x_501_, 3);
v_names_710_ = lean_ctor_get(v_a_502_, 0);
v_exprs_711_ = lean_ctor_get(v_a_502_, 2);
v___x_712_ = lean_array_get_size(v_names_710_);
v___x_713_ = lean_nat_dec_lt(v_name_674_, v___x_712_);
if (v___x_713_ == 0)
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v_a_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_725_; 
lean_dec(v_body_677_);
lean_dec(v_type_676_);
v___x_714_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_715_ = l_Nat_reprFast(v_name_674_);
lean_dec(v_name_674_);
v___x_716_ = lean_string_append(v___x_714_, v___x_715_);
lean_dec_ref(v___x_715_);
v___x_717_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_716_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_716_);
v_a_718_ = lean_ctor_get(v___x_717_, 0);
v_isSharedCheck_725_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_725_ == 0)
{
v___x_720_ = v___x_717_;
v_isShared_721_ = v_isSharedCheck_725_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_a_718_);
lean_dec(v___x_717_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_725_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_723_; 
if (v_isShared_721_ == 0)
{
v___x_723_ = v___x_720_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v_a_718_);
v___x_723_ = v_reuseFailAlloc_724_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
return v___x_723_;
}
}
}
else
{
lean_object* v___x_726_; 
lean_inc_ref(v_exprs_711_);
v___x_726_ = lean_array_fget(v_names_710_, v_name_674_);
lean_dec(v_name_674_);
v_fst_700_ = v___x_726_;
v_snd_701_ = v_a_502_;
v_exprs_702_ = v_exprs_711_;
goto v___jp_699_;
}
v___jp_678_:
{
uint8_t v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_683_ = l___private_LeanExport_Parse_0__LeanExport_Scan_BinderInfoRec_toBinderInfo(v_binderInfo_675_);
v___x_684_ = l_Lean_Expr_forallE___override(v___y_680_, v___y_679_, v_fst_681_, v___x_683_);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
lean_ctor_set(v___x_685_, 1, v_snd_682_);
v___x_686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_686_, 0, v___x_685_);
return v___x_686_;
}
v___jp_687_:
{
lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_692_ = lean_array_get_size(v_exprs_691_);
v___x_693_ = lean_nat_dec_lt(v_body_677_, v___x_692_);
if (v___x_693_ == 0)
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
lean_dec_ref(v_exprs_691_);
lean_dec_ref(v_fst_689_);
lean_dec(v___y_688_);
v___x_694_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_695_ = l_Nat_reprFast(v_body_677_);
lean_dec(v_body_677_);
v___x_696_ = lean_string_append(v___x_694_, v___x_695_);
lean_dec_ref(v___x_695_);
v___x_697_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_696_, v_snd_690_);
lean_dec_ref(v_snd_690_);
lean_dec_ref(v___x_696_);
return v___x_697_;
}
else
{
lean_object* v___x_698_; 
v___x_698_ = lean_array_fget(v_exprs_691_, v_body_677_);
lean_dec(v_body_677_);
lean_dec_ref(v_exprs_691_);
v___y_679_ = v_fst_689_;
v___y_680_ = v___y_688_;
v_fst_681_ = v___x_698_;
v_snd_682_ = v_snd_690_;
goto v___jp_678_;
}
}
v___jp_699_:
{
lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_703_ = lean_array_get_size(v_exprs_702_);
v___x_704_ = lean_nat_dec_lt(v_type_676_, v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
lean_dec_ref(v_exprs_702_);
lean_dec(v_fst_700_);
lean_dec(v_body_677_);
v___x_705_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_706_ = l_Nat_reprFast(v_type_676_);
lean_dec(v_type_676_);
v___x_707_ = lean_string_append(v___x_705_, v___x_706_);
lean_dec_ref(v___x_706_);
v___x_708_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_707_, v_snd_701_);
lean_dec_ref(v_snd_701_);
lean_dec_ref(v___x_707_);
return v___x_708_;
}
else
{
lean_object* v___x_709_; 
v___x_709_ = lean_array_fget(v_exprs_702_, v_type_676_);
lean_dec(v_type_676_);
v___y_688_ = v_fst_700_;
v_fst_689_ = v___x_709_;
v_snd_690_ = v_snd_701_;
v_exprs_691_ = v_exprs_702_;
goto v___jp_687_;
}
}
}
case 6:
{
lean_object* v_name_727_; lean_object* v_type_728_; lean_object* v_value_729_; lean_object* v_body_730_; uint8_t v_nondep_731_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___y_735_; lean_object* v_fst_736_; lean_object* v_snd_737_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v_fst_744_; lean_object* v_snd_745_; lean_object* v_exprs_746_; lean_object* v___y_755_; lean_object* v_fst_756_; lean_object* v_snd_757_; lean_object* v_exprs_758_; lean_object* v_fst_767_; lean_object* v_snd_768_; lean_object* v_exprs_769_; lean_object* v_names_777_; lean_object* v_exprs_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v_name_727_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_name_727_);
v_type_728_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_type_728_);
v_value_729_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_value_729_);
v_body_730_ = lean_ctor_get(v_x_501_, 3);
lean_inc(v_body_730_);
v_nondep_731_ = lean_ctor_get_uint8(v_x_501_, sizeof(void*)*4);
lean_dec_ref_known(v_x_501_, 4);
v_names_777_ = lean_ctor_get(v_a_502_, 0);
v_exprs_778_ = lean_ctor_get(v_a_502_, 2);
v___x_779_ = lean_array_get_size(v_names_777_);
v___x_780_ = lean_nat_dec_lt(v_name_727_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v_a_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_792_; 
lean_dec(v_body_730_);
lean_dec(v_value_729_);
lean_dec(v_type_728_);
v___x_781_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_782_ = l_Nat_reprFast(v_name_727_);
lean_dec(v_name_727_);
v___x_783_ = lean_string_append(v___x_781_, v___x_782_);
lean_dec_ref(v___x_782_);
v___x_784_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_783_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_783_);
v_a_785_ = lean_ctor_get(v___x_784_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v___x_784_);
if (v_isSharedCheck_792_ == 0)
{
v___x_787_ = v___x_784_;
v_isShared_788_ = v_isSharedCheck_792_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_a_785_);
lean_dec(v___x_784_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_792_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v___x_790_; 
if (v_isShared_788_ == 0)
{
v___x_790_ = v___x_787_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_a_785_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
else
{
lean_object* v___x_793_; 
lean_inc_ref(v_exprs_778_);
v___x_793_ = lean_array_fget(v_names_777_, v_name_727_);
lean_dec(v_name_727_);
v_fst_767_ = v___x_793_;
v_snd_768_ = v_a_502_;
v_exprs_769_ = v_exprs_778_;
goto v___jp_766_;
}
v___jp_732_:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_738_ = l_Lean_Expr_letE___override(v___y_734_, v___y_733_, v___y_735_, v_fst_736_, v_nondep_731_);
v___x_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
lean_ctor_set(v___x_739_, 1, v_snd_737_);
v___x_740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_740_, 0, v___x_739_);
return v___x_740_;
}
v___jp_741_:
{
lean_object* v___x_747_; uint8_t v___x_748_; 
v___x_747_ = lean_array_get_size(v_exprs_746_);
v___x_748_ = lean_nat_dec_lt(v_body_730_, v___x_747_);
if (v___x_748_ == 0)
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
lean_dec_ref(v_exprs_746_);
lean_dec_ref(v_fst_744_);
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
v___x_749_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_750_ = l_Nat_reprFast(v_body_730_);
lean_dec(v_body_730_);
v___x_751_ = lean_string_append(v___x_749_, v___x_750_);
lean_dec_ref(v___x_750_);
v___x_752_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_751_, v_snd_745_);
lean_dec_ref(v_snd_745_);
lean_dec_ref(v___x_751_);
return v___x_752_;
}
else
{
lean_object* v___x_753_; 
v___x_753_ = lean_array_fget(v_exprs_746_, v_body_730_);
lean_dec(v_body_730_);
lean_dec_ref(v_exprs_746_);
v___y_733_ = v___y_742_;
v___y_734_ = v___y_743_;
v___y_735_ = v_fst_744_;
v_fst_736_ = v___x_753_;
v_snd_737_ = v_snd_745_;
goto v___jp_732_;
}
}
v___jp_754_:
{
lean_object* v___x_759_; uint8_t v___x_760_; 
v___x_759_ = lean_array_get_size(v_exprs_758_);
v___x_760_ = lean_nat_dec_lt(v_value_729_, v___x_759_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
lean_dec_ref(v_exprs_758_);
lean_dec_ref(v_fst_756_);
lean_dec(v___y_755_);
lean_dec(v_body_730_);
v___x_761_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_762_ = l_Nat_reprFast(v_value_729_);
lean_dec(v_value_729_);
v___x_763_ = lean_string_append(v___x_761_, v___x_762_);
lean_dec_ref(v___x_762_);
v___x_764_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_763_, v_snd_757_);
lean_dec_ref(v_snd_757_);
lean_dec_ref(v___x_763_);
return v___x_764_;
}
else
{
lean_object* v___x_765_; 
v___x_765_ = lean_array_fget(v_exprs_758_, v_value_729_);
lean_dec(v_value_729_);
v___y_742_ = v_fst_756_;
v___y_743_ = v___y_755_;
v_fst_744_ = v___x_765_;
v_snd_745_ = v_snd_757_;
v_exprs_746_ = v_exprs_758_;
goto v___jp_741_;
}
}
v___jp_766_:
{
lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_770_ = lean_array_get_size(v_exprs_769_);
v___x_771_ = lean_nat_dec_lt(v_type_728_, v___x_770_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; 
lean_dec_ref(v_exprs_769_);
lean_dec(v_fst_767_);
lean_dec(v_body_730_);
lean_dec(v_value_729_);
v___x_772_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_773_ = l_Nat_reprFast(v_type_728_);
lean_dec(v_type_728_);
v___x_774_ = lean_string_append(v___x_772_, v___x_773_);
lean_dec_ref(v___x_773_);
v___x_775_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_774_, v_snd_768_);
lean_dec_ref(v_snd_768_);
lean_dec_ref(v___x_774_);
return v___x_775_;
}
else
{
lean_object* v___x_776_; 
v___x_776_ = lean_array_fget(v_exprs_769_, v_type_728_);
lean_dec(v_type_728_);
v___y_755_ = v_fst_767_;
v_fst_756_ = v___x_776_;
v_snd_757_ = v_snd_768_;
v_exprs_758_ = v_exprs_769_;
goto v___jp_754_;
}
}
}
case 7:
{
lean_object* v_typeName_794_; lean_object* v_idx_795_; lean_object* v_struct_796_; lean_object* v___y_798_; lean_object* v_fst_799_; lean_object* v_snd_800_; lean_object* v_fst_805_; lean_object* v_snd_806_; lean_object* v_exprs_807_; lean_object* v_names_815_; lean_object* v_exprs_816_; lean_object* v___x_817_; uint8_t v___x_818_; 
v_typeName_794_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_typeName_794_);
v_idx_795_ = lean_ctor_get(v_x_501_, 1);
lean_inc(v_idx_795_);
v_struct_796_ = lean_ctor_get(v_x_501_, 2);
lean_inc(v_struct_796_);
lean_dec_ref_known(v_x_501_, 3);
v_names_815_ = lean_ctor_get(v_a_502_, 0);
v_exprs_816_ = lean_ctor_get(v_a_502_, 2);
v___x_817_ = lean_array_get_size(v_names_815_);
v___x_818_ = lean_nat_dec_lt(v_typeName_794_, v___x_817_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v_a_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_830_; 
lean_dec(v_struct_796_);
lean_dec(v_idx_795_);
v___x_819_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_820_ = l_Nat_reprFast(v_typeName_794_);
lean_dec(v_typeName_794_);
v___x_821_ = lean_string_append(v___x_819_, v___x_820_);
lean_dec_ref(v___x_820_);
v___x_822_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_821_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_821_);
v_a_823_ = lean_ctor_get(v___x_822_, 0);
v_isSharedCheck_830_ = !lean_is_exclusive(v___x_822_);
if (v_isSharedCheck_830_ == 0)
{
v___x_825_ = v___x_822_;
v_isShared_826_ = v_isSharedCheck_830_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_a_823_);
lean_dec(v___x_822_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_830_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
lean_object* v___x_828_; 
if (v_isShared_826_ == 0)
{
v___x_828_ = v___x_825_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v_a_823_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
}
}
}
else
{
lean_object* v___x_831_; 
lean_inc_ref(v_exprs_816_);
v___x_831_ = lean_array_fget(v_names_815_, v_typeName_794_);
lean_dec(v_typeName_794_);
v_fst_805_ = v___x_831_;
v_snd_806_ = v_a_502_;
v_exprs_807_ = v_exprs_816_;
goto v___jp_804_;
}
v___jp_797_:
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_801_ = l_Lean_Expr_proj___override(v___y_798_, v_idx_795_, v_fst_799_);
v___x_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_802_, 0, v___x_801_);
lean_ctor_set(v___x_802_, 1, v_snd_800_);
v___x_803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_803_, 0, v___x_802_);
return v___x_803_;
}
v___jp_804_:
{
lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_808_ = lean_array_get_size(v_exprs_807_);
v___x_809_ = lean_nat_dec_lt(v_struct_796_, v___x_808_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
lean_dec_ref(v_exprs_807_);
lean_dec(v_fst_805_);
lean_dec(v_idx_795_);
v___x_810_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_811_ = l_Nat_reprFast(v_struct_796_);
lean_dec(v_struct_796_);
v___x_812_ = lean_string_append(v___x_810_, v___x_811_);
lean_dec_ref(v___x_811_);
v___x_813_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_812_, v_snd_806_);
lean_dec_ref(v_snd_806_);
lean_dec_ref(v___x_812_);
return v___x_813_;
}
else
{
lean_object* v___x_814_; 
v___x_814_ = lean_array_fget(v_exprs_807_, v_struct_796_);
lean_dec(v_struct_796_);
lean_dec_ref(v_exprs_807_);
v___y_798_ = v_fst_805_;
v_fst_799_ = v___x_814_;
v_snd_800_ = v_snd_806_;
goto v___jp_797_;
}
}
}
case 8:
{
lean_object* v_n_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_842_; 
v_n_832_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_842_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_842_ == 0)
{
v___x_834_ = v_x_501_;
v_isShared_835_ = v_isSharedCheck_842_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_n_832_);
lean_dec(v_x_501_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_842_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v___x_837_; 
if (v_isShared_835_ == 0)
{
lean_ctor_set_tag(v___x_834_, 0);
v___x_837_ = v___x_834_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_n_832_);
v___x_837_ = v_reuseFailAlloc_841_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_838_ = l_Lean_Expr_lit___override(v___x_837_);
v___x_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
lean_ctor_set(v___x_839_, 1, v_a_502_);
v___x_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
return v___x_840_;
}
}
}
case 9:
{
lean_object* v_s_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_853_; 
v_s_843_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_853_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_853_ == 0)
{
v___x_845_ = v_x_501_;
v_isShared_846_ = v_isSharedCheck_853_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_s_843_);
lean_dec(v_x_501_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_853_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set_tag(v___x_845_, 1);
v___x_848_ = v___x_845_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v_s_843_);
v___x_848_ = v_reuseFailAlloc_852_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_849_ = l_Lean_Expr_lit___override(v___x_848_);
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
lean_ctor_set(v___x_850_, 1, v_a_502_);
v___x_851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
return v___x_851_;
}
}
}
case 10:
{
lean_object* v_b_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_864_; 
v_b_854_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_864_ == 0)
{
v___x_856_ = v_x_501_;
v_isShared_857_ = v_isSharedCheck_864_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_b_854_);
lean_dec(v_x_501_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_864_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v___x_859_; 
if (v_isShared_857_ == 0)
{
lean_ctor_set_tag(v___x_856_, 2);
v___x_859_ = v___x_856_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_b_854_);
v___x_859_ = v_reuseFailAlloc_863_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_860_ = l_Lean_Expr_lit___override(v___x_859_);
v___x_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_861_, 0, v___x_860_);
lean_ctor_set(v___x_861_, 1, v_a_502_);
v___x_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
return v___x_862_;
}
}
}
case 11:
{
lean_object* v_expr_865_; lean_object* v_exprs_866_; lean_object* v___x_867_; uint8_t v___x_868_; 
v_expr_865_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_expr_865_);
lean_dec_ref_known(v_x_501_, 1);
v_exprs_866_ = lean_ctor_get(v_a_502_, 2);
v___x_867_ = lean_array_get_size(v_exprs_866_);
v___x_868_ = lean_nat_dec_lt(v_expr_865_, v___x_867_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_869_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_870_ = l_Nat_reprFast(v_expr_865_);
lean_dec(v_expr_865_);
v___x_871_ = lean_string_append(v___x_869_, v___x_870_);
lean_dec_ref(v___x_870_);
v___x_872_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_871_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_871_);
return v___x_872_;
}
else
{
lean_object* v___x_873_; 
v___x_873_ = lean_array_fget(v_exprs_866_, v_expr_865_);
lean_dec(v_expr_865_);
v_fst_518_ = v___x_873_;
v_snd_519_ = v_a_502_;
goto v___jp_517_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_504_:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_508_ = l_Lean_Expr_app___override(v___y_505_, v_fst_506_);
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v_snd_507_);
v___x_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
return v___x_510_;
}
v___jp_511_:
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_514_ = l_Lean_Expr_sort___override(v_fst_512_);
v___x_515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
lean_ctor_set(v___x_515_, 1, v_snd_513_);
v___x_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_516_, 0, v___x_515_);
return v___x_516_;
}
v___jp_517_:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_520_ = lean_box(0);
v___x_521_ = l_Lean_Expr_mdata___override(v___x_520_, v_fst_518_);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
lean_ctor_set(v___x_522_, 1, v_snd_519_);
v___x_523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
return v___x_523_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf___boxed(lean_object* v_x_874_, lean_object* v_a_875_, lean_object* v_a_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(v_x_874_, v_a_875_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(lean_object* v_cv_878_, lean_object* v_a_879_){
_start:
{
lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v_fst_884_; lean_object* v_snd_885_; lean_object* v_name_889_; lean_object* v_levelParams_890_; lean_object* v_type_891_; lean_object* v_fst_893_; lean_object* v_snd_894_; lean_object* v_names_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v_name_889_ = lean_ctor_get(v_cv_878_, 0);
lean_inc(v_name_889_);
v_levelParams_890_ = lean_ctor_get(v_cv_878_, 1);
lean_inc(v_levelParams_890_);
v_type_891_ = lean_ctor_get(v_cv_878_, 2);
lean_inc(v_type_891_);
lean_dec_ref(v_cv_878_);
v_names_923_ = lean_ctor_get(v_a_879_, 0);
v___x_924_ = lean_array_get_size(v_names_923_);
v___x_925_ = lean_nat_dec_lt(v_name_889_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v_a_930_; lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_937_; 
lean_dec(v_type_891_);
lean_dec(v_levelParams_890_);
v___x_926_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_927_ = l_Nat_reprFast(v_name_889_);
lean_dec(v_name_889_);
v___x_928_ = lean_string_append(v___x_926_, v___x_927_);
lean_dec_ref(v___x_927_);
v___x_929_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_928_, v_a_879_);
lean_dec_ref(v_a_879_);
lean_dec_ref(v___x_928_);
v_a_930_ = lean_ctor_get(v___x_929_, 0);
v_isSharedCheck_937_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_937_ == 0)
{
v___x_932_ = v___x_929_;
v_isShared_933_ = v_isSharedCheck_937_;
goto v_resetjp_931_;
}
else
{
lean_inc(v_a_930_);
lean_dec(v___x_929_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_937_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_935_; 
if (v_isShared_933_ == 0)
{
v___x_935_ = v___x_932_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v_a_930_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
else
{
lean_object* v___x_938_; 
v___x_938_ = lean_array_fget(v_names_923_, v_name_889_);
lean_dec(v_name_889_);
v_fst_893_ = v___x_938_;
v_snd_894_ = v_a_879_;
goto v___jp_892_;
}
v___jp_881_:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_886_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_886_, 0, v___y_882_);
lean_ctor_set(v___x_886_, 1, v___y_883_);
lean_ctor_set(v___x_886_, 2, v_fst_884_);
v___x_887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
lean_ctor_set(v___x_887_, 1, v_snd_885_);
v___x_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
return v___x_888_;
}
v___jp_892_:
{
lean_object* v___x_895_; 
v___x_895_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_levelParams_890_, v_snd_894_);
if (lean_ptr_tag(v___x_895_) == 0)
{
lean_object* v_a_896_; lean_object* v_snd_897_; lean_object* v_fst_898_; lean_object* v_exprs_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v_a_896_ = lean_ctor_get(v___x_895_, 0);
lean_inc(v_a_896_);
lean_dec_ref_known(v___x_895_, 1);
v_snd_897_ = lean_ctor_get(v_a_896_, 1);
lean_inc(v_snd_897_);
v_fst_898_ = lean_ctor_get(v_a_896_, 0);
lean_inc(v_fst_898_);
lean_dec(v_a_896_);
v_exprs_899_ = lean_ctor_get(v_snd_897_, 2);
v___x_900_ = lean_array_get_size(v_exprs_899_);
v___x_901_ = lean_nat_dec_lt(v_type_891_, v___x_900_);
if (v___x_901_ == 0)
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v_a_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_913_; 
lean_dec(v_fst_898_);
lean_dec(v_fst_893_);
v___x_902_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_903_ = l_Nat_reprFast(v_type_891_);
lean_dec(v_type_891_);
v___x_904_ = lean_string_append(v___x_902_, v___x_903_);
lean_dec_ref(v___x_903_);
v___x_905_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_904_, v_snd_897_);
lean_dec(v_snd_897_);
lean_dec_ref(v___x_904_);
v_a_906_ = lean_ctor_get(v___x_905_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_905_);
if (v_isSharedCheck_913_ == 0)
{
v___x_908_ = v___x_905_;
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_a_906_);
lean_dec(v___x_905_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_911_; 
if (v_isShared_909_ == 0)
{
v___x_911_ = v___x_908_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_a_906_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
else
{
lean_object* v___x_914_; 
v___x_914_ = lean_array_fget(v_exprs_899_, v_type_891_);
lean_dec(v_type_891_);
v___y_882_ = v_fst_893_;
v___y_883_ = v_fst_898_;
v_fst_884_ = v___x_914_;
v_snd_885_ = v_snd_897_;
goto v___jp_881_;
}
}
else
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
lean_dec(v_fst_893_);
lean_dec(v_type_891_);
v_a_915_ = lean_ctor_get(v___x_895_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_895_);
if (v_isSharedCheck_922_ == 0)
{
v___x_917_ = v___x_895_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_895_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_a_915_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal___boxed(lean_object* v_cv_939_, lean_object* v_a_940_, lean_object* v_a_941_){
_start:
{
lean_object* v_res_942_; 
v_res_942_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_939_, v_a_940_);
return v_res_942_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(lean_object* v_a_943_, lean_object* v_x_944_){
_start:
{
if (!lean_is_scalar(v_x_944_))
{
lean_object* v_key_946_; lean_object* v_tail_947_; uint8_t v___x_948_; 
v_key_946_ = lean_ctor_get(v_x_944_, 0);
v_tail_947_ = lean_ctor_get(v_x_944_, 2);
v___x_948_ = lean_name_eq(v_key_946_, v_a_943_);
if (v___x_948_ == 0)
{
v_x_944_ = v_tail_947_;
goto _start;
}
else
{
return v___x_948_;
}
}
else
{
uint8_t v___x_945_; 
v___x_945_ = 0;
return v___x_945_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg___boxed(lean_object* v_a_950_, lean_object* v_x_951_){
_start:
{
uint8_t v_res_952_; lean_object* v_r_953_; 
v_res_952_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_950_, v_x_951_);
lean_dec(v_x_951_);
lean_dec(v_a_950_);
v_r_953_ = lean_box(v_res_952_);
return v_r_953_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(lean_object* v_m_954_, lean_object* v_a_955_){
_start:
{
lean_object* v_buckets_956_; lean_object* v___x_957_; uint64_t v___y_959_; 
v_buckets_956_ = lean_ctor_get(v_m_954_, 1);
v___x_957_ = lean_array_get_size(v_buckets_956_);
if (lean_obj_tag(v_a_955_) == 0)
{
uint64_t v___x_973_; 
v___x_973_ = 1723ULL;
v___y_959_ = v___x_973_;
goto v___jp_958_;
}
else
{
uint64_t v_hash_974_; 
v_hash_974_ = lean_ctor_get_uint64(v_a_955_, sizeof(void*)*2);
v___y_959_ = v_hash_974_;
goto v___jp_958_;
}
v___jp_958_:
{
uint64_t v___x_960_; uint64_t v___x_961_; uint64_t v_fold_962_; uint64_t v___x_963_; uint64_t v___x_964_; uint64_t v___x_965_; size_t v___x_966_; size_t v___x_967_; size_t v___x_968_; size_t v___x_969_; size_t v___x_970_; lean_object* v___x_971_; uint8_t v___x_972_; 
v___x_960_ = 32ULL;
v___x_961_ = lean_uint64_shift_right(v___y_959_, v___x_960_);
v_fold_962_ = lean_uint64_xor(v___y_959_, v___x_961_);
v___x_963_ = 16ULL;
v___x_964_ = lean_uint64_shift_right(v_fold_962_, v___x_963_);
v___x_965_ = lean_uint64_xor(v_fold_962_, v___x_964_);
v___x_966_ = lean_uint64_to_usize(v___x_965_);
v___x_967_ = lean_usize_of_nat(v___x_957_);
v___x_968_ = ((size_t)1ULL);
v___x_969_ = lean_usize_sub(v___x_967_, v___x_968_);
v___x_970_ = lean_usize_land(v___x_966_, v___x_969_);
v___x_971_ = lean_array_uget_borrowed(v_buckets_956_, v___x_970_);
v___x_972_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_955_, v___x_971_);
return v___x_972_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg___boxed(lean_object* v_m_975_, lean_object* v_a_976_){
_start:
{
uint8_t v_res_977_; lean_object* v_r_978_; 
v_res_977_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_m_975_, v_a_976_);
lean_dec(v_a_976_);
lean_dec_ref(v_m_975_);
v_r_978_ = lean_box(v_res_977_);
return v_r_978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(lean_object* v_a_979_, lean_object* v_b_980_, lean_object* v_x_981_){
_start:
{
if (!lean_is_scalar(v_x_981_))
{
lean_object* v_key_982_; lean_object* v_value_983_; lean_object* v_tail_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_996_; 
v_key_982_ = lean_ctor_get(v_x_981_, 0);
v_value_983_ = lean_ctor_get(v_x_981_, 1);
v_tail_984_ = lean_ctor_get(v_x_981_, 2);
v_isSharedCheck_996_ = !lean_is_exclusive(v_x_981_);
if (v_isSharedCheck_996_ == 0)
{
v___x_986_ = v_x_981_;
v_isShared_987_ = v_isSharedCheck_996_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_tail_984_);
lean_inc(v_value_983_);
lean_inc(v_key_982_);
lean_dec(v_x_981_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_996_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
uint8_t v___x_988_; 
v___x_988_ = lean_name_eq(v_key_982_, v_a_979_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; lean_object* v___x_991_; 
v___x_989_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_979_, v_b_980_, v_tail_984_);
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 2, v___x_989_);
v___x_991_ = v___x_986_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v_key_982_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_value_983_);
lean_ctor_set(v_reuseFailAlloc_992_, 2, v___x_989_);
v___x_991_ = v_reuseFailAlloc_992_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
return v___x_991_;
}
}
else
{
lean_object* v___x_994_; 
lean_dec(v_value_983_);
lean_dec(v_key_982_);
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 1, v_b_980_);
lean_ctor_set(v___x_986_, 0, v_a_979_);
v___x_994_ = v___x_986_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_a_979_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_b_980_);
lean_ctor_set(v_reuseFailAlloc_995_, 2, v_tail_984_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
}
else
{
lean_dec(v_b_980_);
lean_dec(v_a_979_);
return v_x_981_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_997_, lean_object* v_x_998_){
_start:
{
if (!lean_is_scalar(v_x_998_))
{
lean_object* v_key_999_; lean_object* v_value_1000_; lean_object* v_tail_1001_; lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1027_; 
v_key_999_ = lean_ctor_get(v_x_998_, 0);
v_value_1000_ = lean_ctor_get(v_x_998_, 1);
v_tail_1001_ = lean_ctor_get(v_x_998_, 2);
v_isSharedCheck_1027_ = !lean_is_exclusive(v_x_998_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1003_ = v_x_998_;
v_isShared_1004_ = v_isSharedCheck_1027_;
goto v_resetjp_1002_;
}
else
{
lean_inc(v_tail_1001_);
lean_inc(v_value_1000_);
lean_inc(v_key_999_);
lean_dec(v_x_998_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1027_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
lean_object* v___x_1005_; uint64_t v___y_1007_; 
v___x_1005_ = lean_array_get_size(v_x_997_);
if (lean_obj_tag(v_key_999_) == 0)
{
uint64_t v___x_1025_; 
v___x_1025_ = 1723ULL;
v___y_1007_ = v___x_1025_;
goto v___jp_1006_;
}
else
{
uint64_t v_hash_1026_; 
v_hash_1026_ = lean_ctor_get_uint64(v_key_999_, sizeof(void*)*2);
v___y_1007_ = v_hash_1026_;
goto v___jp_1006_;
}
v___jp_1006_:
{
uint64_t v___x_1008_; uint64_t v___x_1009_; uint64_t v_fold_1010_; uint64_t v___x_1011_; uint64_t v___x_1012_; uint64_t v___x_1013_; size_t v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; size_t v___x_1017_; size_t v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1021_; 
v___x_1008_ = 32ULL;
v___x_1009_ = lean_uint64_shift_right(v___y_1007_, v___x_1008_);
v_fold_1010_ = lean_uint64_xor(v___y_1007_, v___x_1009_);
v___x_1011_ = 16ULL;
v___x_1012_ = lean_uint64_shift_right(v_fold_1010_, v___x_1011_);
v___x_1013_ = lean_uint64_xor(v_fold_1010_, v___x_1012_);
v___x_1014_ = lean_uint64_to_usize(v___x_1013_);
v___x_1015_ = lean_usize_of_nat(v___x_1005_);
v___x_1016_ = ((size_t)1ULL);
v___x_1017_ = lean_usize_sub(v___x_1015_, v___x_1016_);
v___x_1018_ = lean_usize_land(v___x_1014_, v___x_1017_);
v___x_1019_ = lean_array_uget_borrowed(v_x_997_, v___x_1018_);
lean_inc(v___x_1019_);
if (v_isShared_1004_ == 0)
{
lean_ctor_set(v___x_1003_, 2, v___x_1019_);
v___x_1021_ = v___x_1003_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v_key_999_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_value_1000_);
lean_ctor_set(v_reuseFailAlloc_1024_, 2, v___x_1019_);
v___x_1021_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_array_uset(v_x_997_, v___x_1018_, v___x_1021_);
v_x_997_ = v___x_1022_;
v_x_998_ = v_tail_1001_;
goto _start;
}
}
}
}
else
{
return v_x_997_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1028_, lean_object* v_source_1029_, lean_object* v_target_1030_){
_start:
{
lean_object* v___x_1031_; uint8_t v___x_1032_; 
v___x_1031_ = lean_array_get_size(v_source_1029_);
v___x_1032_ = lean_nat_dec_lt(v_i_1028_, v___x_1031_);
if (v___x_1032_ == 0)
{
lean_dec_ref(v_source_1029_);
lean_dec(v_i_1028_);
return v_target_1030_;
}
else
{
lean_object* v_xs_1033_; lean_object* v_es_1034_; lean_object* v___x_1035_; lean_object* v_source_1036_; lean_object* v_target_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v_xs_1033_ = lean_ensure_exclusive_array(v_source_1029_);
v_es_1034_ = lean_array_fget_borrowed(v_xs_1033_, v_i_1028_);
v___x_1035_ = lean_box(0);
v_source_1036_ = lean_array_fset_exclusive_no_dec(v_xs_1033_, v_i_1028_, v___x_1035_);
v_target_1037_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_target_1030_, v_es_1034_);
v___x_1038_ = lean_unsigned_to_nat(1u);
v___x_1039_ = lean_nat_add(v_i_1028_, v___x_1038_);
lean_dec(v_i_1028_);
v_i_1028_ = v___x_1039_;
v_source_1029_ = v_source_1036_;
v_target_1030_ = v_target_1037_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(lean_object* v_data_1041_){
_start:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v_nbuckets_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1042_ = lean_array_get_size(v_data_1041_);
v___x_1043_ = lean_unsigned_to_nat(2u);
v_nbuckets_1044_ = lean_nat_mul(v___x_1042_, v___x_1043_);
v___x_1045_ = lean_unsigned_to_nat(0u);
v___x_1046_ = lean_box(0);
v___x_1047_ = lean_mk_array(v_nbuckets_1044_, v___x_1046_);
v___x_1048_ = lean_array_propagate_mark(v_data_1041_, v___x_1047_);
v___x_1049_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v___x_1045_, v_data_1041_, v___x_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(lean_object* v_m_1050_, lean_object* v_a_1051_, lean_object* v_b_1052_){
_start:
{
lean_object* v_size_1053_; lean_object* v_buckets_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1100_; 
v_size_1053_ = lean_ctor_get(v_m_1050_, 0);
v_buckets_1054_ = lean_ctor_get(v_m_1050_, 1);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_m_1050_);
if (v_isSharedCheck_1100_ == 0)
{
v___x_1056_ = v_m_1050_;
v_isShared_1057_ = v_isSharedCheck_1100_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_buckets_1054_);
lean_inc(v_size_1053_);
lean_dec(v_m_1050_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1100_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1058_; uint64_t v___y_1060_; 
v___x_1058_ = lean_array_get_size(v_buckets_1054_);
if (lean_obj_tag(v_a_1051_) == 0)
{
uint64_t v___x_1098_; 
v___x_1098_ = 1723ULL;
v___y_1060_ = v___x_1098_;
goto v___jp_1059_;
}
else
{
uint64_t v_hash_1099_; 
v_hash_1099_ = lean_ctor_get_uint64(v_a_1051_, sizeof(void*)*2);
v___y_1060_ = v_hash_1099_;
goto v___jp_1059_;
}
v___jp_1059_:
{
uint64_t v___x_1061_; uint64_t v___x_1062_; uint64_t v_fold_1063_; uint64_t v___x_1064_; uint64_t v___x_1065_; uint64_t v___x_1066_; size_t v___x_1067_; size_t v___x_1068_; size_t v___x_1069_; size_t v___x_1070_; size_t v___x_1071_; lean_object* v_bkt_1072_; uint8_t v___x_1073_; 
v___x_1061_ = 32ULL;
v___x_1062_ = lean_uint64_shift_right(v___y_1060_, v___x_1061_);
v_fold_1063_ = lean_uint64_xor(v___y_1060_, v___x_1062_);
v___x_1064_ = 16ULL;
v___x_1065_ = lean_uint64_shift_right(v_fold_1063_, v___x_1064_);
v___x_1066_ = lean_uint64_xor(v_fold_1063_, v___x_1065_);
v___x_1067_ = lean_uint64_to_usize(v___x_1066_);
v___x_1068_ = lean_usize_of_nat(v___x_1058_);
v___x_1069_ = ((size_t)1ULL);
v___x_1070_ = lean_usize_sub(v___x_1068_, v___x_1069_);
v___x_1071_ = lean_usize_land(v___x_1067_, v___x_1070_);
v_bkt_1072_ = lean_array_uget_borrowed(v_buckets_1054_, v___x_1071_);
v___x_1073_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_1051_, v_bkt_1072_);
if (v___x_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v_size_x27_1075_; lean_object* v___x_1076_; lean_object* v_buckets_x27_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; uint8_t v___x_1083_; 
v___x_1074_ = lean_unsigned_to_nat(1u);
v_size_x27_1075_ = lean_nat_add(v_size_1053_, v___x_1074_);
lean_dec(v_size_1053_);
lean_inc(v_bkt_1072_);
v___x_1076_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1076_, 0, v_a_1051_);
lean_ctor_set(v___x_1076_, 1, v_b_1052_);
lean_ctor_set(v___x_1076_, 2, v_bkt_1072_);
v_buckets_x27_1077_ = lean_array_uset(v_buckets_1054_, v___x_1071_, v___x_1076_);
v___x_1078_ = lean_unsigned_to_nat(4u);
v___x_1079_ = lean_nat_mul(v_size_x27_1075_, v___x_1078_);
v___x_1080_ = lean_unsigned_to_nat(3u);
v___x_1081_ = lean_nat_div(v___x_1079_, v___x_1080_);
lean_dec(v___x_1079_);
v___x_1082_ = lean_array_get_size(v_buckets_x27_1077_);
v___x_1083_ = lean_nat_dec_le(v___x_1081_, v___x_1082_);
lean_dec(v___x_1081_);
if (v___x_1083_ == 0)
{
lean_object* v_val_1084_; lean_object* v___x_1086_; 
v_val_1084_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_buckets_x27_1077_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v_val_1084_);
lean_ctor_set(v___x_1056_, 0, v_size_x27_1075_);
v___x_1086_ = v___x_1056_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_size_x27_1075_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v_val_1084_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
else
{
lean_object* v___x_1089_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v_buckets_x27_1077_);
lean_ctor_set(v___x_1056_, 0, v_size_x27_1075_);
v___x_1089_ = v___x_1056_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v_size_x27_1075_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_buckets_x27_1077_);
v___x_1089_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
return v___x_1089_;
}
}
}
else
{
lean_object* v___x_1091_; lean_object* v_buckets_x27_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1096_; 
lean_inc(v_bkt_1072_);
v___x_1091_ = lean_box(0);
v_buckets_x27_1092_ = lean_array_uset(v_buckets_1054_, v___x_1071_, v___x_1091_);
v___x_1093_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_1051_, v_b_1052_, v_bkt_1072_);
v___x_1094_ = lean_array_uset(v_buckets_x27_1092_, v___x_1071_, v___x_1093_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v___x_1094_);
v___x_1096_ = v___x_1056_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v_size_1053_);
lean_ctor_set(v_reuseFailAlloc_1097_, 1, v___x_1094_);
v___x_1096_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
return v___x_1096_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(lean_object* v_r_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v_cv_1104_; lean_object* v_ctors_1105_; uint8_t v_isRec_1106_; uint8_t v_isUnsafe_1107_; lean_object* v_numIndices_1108_; lean_object* v_numNested_1109_; lean_object* v_numParams_1110_; lean_object* v_all_1111_; uint8_t v_isImpredicative_1112_; uint8_t v_isK_1113_; uint8_t v_hasProjections_1114_; uint8_t v_hasEta_1115_; uint8_t v_hasLargeElim_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1197_; 
v_cv_1104_ = lean_ctor_get(v_r_1101_, 0);
v_ctors_1105_ = lean_ctor_get(v_r_1101_, 1);
v_isRec_1106_ = lean_ctor_get_uint8(v_r_1101_, sizeof(void*)*6);
v_isUnsafe_1107_ = lean_ctor_get_uint8(v_r_1101_, sizeof(void*)*6 + 1);
v_numIndices_1108_ = lean_ctor_get(v_r_1101_, 2);
v_numNested_1109_ = lean_ctor_get(v_r_1101_, 3);
v_numParams_1110_ = lean_ctor_get(v_r_1101_, 4);
v_all_1111_ = lean_ctor_get(v_r_1101_, 5);
v_isImpredicative_1112_ = lean_ctor_get_uint8(v_r_1101_, sizeof(void*)*6 + 2);
v_isK_1113_ = lean_ctor_get_uint8(v_r_1101_, sizeof(void*)*6 + 3);
v_hasProjections_1114_ = lean_ctor_get_uint8(v_r_1101_, sizeof(void*)*6 + 4);
v_hasEta_1115_ = lean_ctor_get_uint8(v_r_1101_, sizeof(void*)*6 + 5);
v_hasLargeElim_1116_ = lean_ctor_get_uint8(v_r_1101_, sizeof(void*)*6 + 6);
v_isSharedCheck_1197_ = !lean_is_exclusive(v_r_1101_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1118_ = v_r_1101_;
v_isShared_1119_ = v_isSharedCheck_1197_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_all_1111_);
lean_inc(v_numParams_1110_);
lean_inc(v_numNested_1109_);
lean_inc(v_numIndices_1108_);
lean_inc(v_ctors_1105_);
lean_inc(v_cv_1104_);
lean_dec(v_r_1101_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1197_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1120_; 
v___x_1120_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1104_, v_a_1102_);
if (lean_ptr_tag(v___x_1120_) == 0)
{
lean_object* v_a_1121_; lean_object* v_fst_1122_; lean_object* v_snd_1123_; lean_object* v___x_1124_; 
v_a_1121_ = lean_ctor_get(v___x_1120_, 0);
lean_inc(v_a_1121_);
lean_dec_ref_known(v___x_1120_, 1);
v_fst_1122_ = lean_ctor_get(v_a_1121_, 0);
lean_inc(v_fst_1122_);
v_snd_1123_ = lean_ctor_get(v_a_1121_, 1);
lean_inc(v_snd_1123_);
lean_dec(v_a_1121_);
v___x_1124_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1111_, v_snd_1123_);
if (lean_ptr_tag(v___x_1124_) == 0)
{
lean_object* v_a_1125_; lean_object* v_fst_1126_; lean_object* v_snd_1127_; lean_object* v___x_1128_; 
v_a_1125_ = lean_ctor_get(v___x_1124_, 0);
lean_inc(v_a_1125_);
lean_dec_ref_known(v___x_1124_, 1);
v_fst_1126_ = lean_ctor_get(v_a_1125_, 0);
lean_inc(v_fst_1126_);
v_snd_1127_ = lean_ctor_get(v_a_1125_, 1);
lean_inc(v_snd_1127_);
lean_dec(v_a_1125_);
v___x_1128_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_ctors_1105_, v_snd_1127_);
if (lean_ptr_tag(v___x_1128_) == 0)
{
lean_object* v_a_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1172_; 
v_a_1129_ = lean_ctor_get(v___x_1128_, 0);
v_isSharedCheck_1172_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1172_ == 0)
{
v___x_1131_ = v___x_1128_;
v_isShared_1132_ = v_isSharedCheck_1172_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_a_1129_);
lean_dec(v___x_1128_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1172_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v_snd_1133_; lean_object* v_fst_1134_; lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1171_; 
v_snd_1133_ = lean_ctor_get(v_a_1129_, 1);
v_fst_1134_ = lean_ctor_get(v_a_1129_, 0);
v_isSharedCheck_1171_ = !lean_is_exclusive(v_a_1129_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1136_ = v_a_1129_;
v_isShared_1137_ = v_isSharedCheck_1171_;
goto v_resetjp_1135_;
}
else
{
lean_inc(v_snd_1133_);
lean_inc(v_fst_1134_);
lean_dec(v_a_1129_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1171_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v_name_1138_; lean_object* v_names_1139_; lean_object* v_levels_1140_; lean_object* v_exprs_1141_; lean_object* v_constMap_1142_; lean_object* v_constOrder_1143_; lean_object* v_lineNo_1144_; lean_object* v___x_1146_; 
v_name_1138_ = lean_ctor_get(v_fst_1122_, 0);
lean_inc(v_name_1138_);
v_names_1139_ = lean_ctor_get(v_snd_1133_, 0);
v_levels_1140_ = lean_ctor_get(v_snd_1133_, 1);
v_exprs_1141_ = lean_ctor_get(v_snd_1133_, 2);
v_constMap_1142_ = lean_ctor_get(v_snd_1133_, 3);
v_constOrder_1143_ = lean_ctor_get(v_snd_1133_, 4);
v_lineNo_1144_ = lean_ctor_get(v_snd_1133_, 5);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 5, v_numNested_1109_);
lean_ctor_set(v___x_1118_, 4, v_fst_1134_);
lean_ctor_set(v___x_1118_, 3, v_fst_1126_);
lean_ctor_set(v___x_1118_, 1, v_numParams_1110_);
lean_ctor_set(v___x_1118_, 0, v_fst_1122_);
v___x_1146_ = v___x_1118_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_fst_1122_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v_numParams_1110_);
lean_ctor_set(v_reuseFailAlloc_1170_, 2, v_numIndices_1108_);
lean_ctor_set(v_reuseFailAlloc_1170_, 3, v_fst_1126_);
lean_ctor_set(v_reuseFailAlloc_1170_, 4, v_fst_1134_);
lean_ctor_set(v_reuseFailAlloc_1170_, 5, v_numNested_1109_);
lean_ctor_set_uint8(v_reuseFailAlloc_1170_, sizeof(void*)*6, v_isRec_1106_);
lean_ctor_set_uint8(v_reuseFailAlloc_1170_, sizeof(void*)*6 + 1, v_isUnsafe_1107_);
lean_ctor_set_uint8(v_reuseFailAlloc_1170_, sizeof(void*)*6 + 2, v_isImpredicative_1112_);
lean_ctor_set_uint8(v_reuseFailAlloc_1170_, sizeof(void*)*6 + 3, v_isK_1113_);
lean_ctor_set_uint8(v_reuseFailAlloc_1170_, sizeof(void*)*6 + 4, v_hasProjections_1114_);
lean_ctor_set_uint8(v_reuseFailAlloc_1170_, sizeof(void*)*6 + 5, v_hasEta_1115_);
lean_ctor_set_uint8(v_reuseFailAlloc_1170_, sizeof(void*)*6 + 6, v_hasLargeElim_1116_);
v___x_1146_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
lean_object* v___x_1147_; lean_object* v_names_1149_; lean_object* v_levels_1150_; lean_object* v_exprs_1151_; lean_object* v_constMap_1152_; lean_object* v_constOrder_1153_; lean_object* v_lineNo_1154_; uint8_t v___x_1165_; 
v___x_1147_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1146_);
v___x_1165_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1142_, v_name_1138_);
if (v___x_1165_ == 0)
{
lean_inc(v_lineNo_1144_);
lean_inc_ref(v_constOrder_1143_);
lean_inc_ref(v_constMap_1142_);
lean_inc_ref(v_exprs_1141_);
lean_inc_ref(v_levels_1140_);
lean_inc_ref(v_names_1139_);
lean_dec(v_snd_1133_);
v_names_1149_ = v_names_1139_;
v_levels_1150_ = v_levels_1140_;
v_exprs_1151_ = v_exprs_1141_;
v_constMap_1152_ = v_constMap_1142_;
v_constOrder_1153_ = v_constOrder_1143_;
v_lineNo_1154_ = v_lineNo_1144_;
goto v___jp_1148_;
}
else
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
lean_dec_ref_known(v___x_1147_, 1);
lean_del_object(v___x_1136_);
lean_del_object(v___x_1131_);
v___x_1166_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1167_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1138_, v___x_1165_);
v___x_1168_ = lean_string_append(v___x_1166_, v___x_1167_);
lean_dec_ref(v___x_1167_);
v___x_1169_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1168_, v_snd_1133_);
lean_dec(v_snd_1133_);
lean_dec_ref(v___x_1168_);
return v___x_1169_;
}
v___jp_1148_:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1160_; 
v___x_1155_ = lean_box(0);
lean_inc(v_name_1138_);
v___x_1156_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1152_, v_name_1138_, v___x_1147_);
v___x_1157_ = lean_array_push(v_constOrder_1153_, v_name_1138_);
v___x_1158_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1158_, 0, v_names_1149_);
lean_ctor_set(v___x_1158_, 1, v_levels_1150_);
lean_ctor_set(v___x_1158_, 2, v_exprs_1151_);
lean_ctor_set(v___x_1158_, 3, v___x_1156_);
lean_ctor_set(v___x_1158_, 4, v___x_1157_);
lean_ctor_set(v___x_1158_, 5, v_lineNo_1154_);
if (v_isShared_1137_ == 0)
{
lean_ctor_set(v___x_1136_, 1, v___x_1158_);
lean_ctor_set(v___x_1136_, 0, v___x_1155_);
v___x_1160_ = v___x_1136_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v___x_1155_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v___x_1158_);
v___x_1160_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___x_1162_; 
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 0, v___x_1160_);
v___x_1162_ = v___x_1131_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v___x_1160_);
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
}
}
}
else
{
lean_object* v_a_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1180_; 
lean_dec(v_fst_1126_);
lean_dec(v_fst_1122_);
lean_del_object(v___x_1118_);
lean_dec(v_numParams_1110_);
lean_dec(v_numNested_1109_);
lean_dec(v_numIndices_1108_);
v_a_1173_ = lean_ctor_get(v___x_1128_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1175_ = v___x_1128_;
v_isShared_1176_ = v_isSharedCheck_1180_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_a_1173_);
lean_dec(v___x_1128_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1180_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1178_; 
if (v_isShared_1176_ == 0)
{
v___x_1178_ = v___x_1175_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_a_1173_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
}
}
else
{
lean_object* v_a_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1188_; 
lean_dec(v_fst_1122_);
lean_del_object(v___x_1118_);
lean_dec(v_numParams_1110_);
lean_dec(v_numNested_1109_);
lean_dec(v_numIndices_1108_);
lean_dec(v_ctors_1105_);
v_a_1181_ = lean_ctor_get(v___x_1124_, 0);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___x_1124_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1183_ = v___x_1124_;
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_a_1181_);
lean_dec(v___x_1124_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___x_1186_; 
if (v_isShared_1184_ == 0)
{
v___x_1186_ = v___x_1183_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v_a_1181_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
}
else
{
lean_object* v_a_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1196_; 
lean_del_object(v___x_1118_);
lean_dec(v_all_1111_);
lean_dec(v_numParams_1110_);
lean_dec(v_numNested_1109_);
lean_dec(v_numIndices_1108_);
lean_dec(v_ctors_1105_);
v_a_1189_ = lean_ctor_get(v___x_1120_, 0);
v_isSharedCheck_1196_ = !lean_is_exclusive(v___x_1120_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1191_ = v___x_1120_;
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_a_1189_);
lean_dec(v___x_1120_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1194_; 
if (v_isShared_1192_ == 0)
{
v___x_1194_ = v___x_1191_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v_a_1189_);
v___x_1194_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
return v___x_1194_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType___boxed(lean_object* v_r_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_r_1198_, v_a_1199_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0(lean_object* v_00_u03b2_1202_, lean_object* v_m_1203_, lean_object* v_a_1204_, lean_object* v_b_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_m_1203_, v_a_1204_, v_b_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(lean_object* v_00_u03b2_1207_, lean_object* v_m_1208_, lean_object* v_a_1209_){
_start:
{
uint8_t v___x_1210_; 
v___x_1210_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_m_1208_, v_a_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___boxed(lean_object* v_00_u03b2_1211_, lean_object* v_m_1212_, lean_object* v_a_1213_){
_start:
{
uint8_t v_res_1214_; lean_object* v_r_1215_; 
v_res_1214_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(v_00_u03b2_1211_, v_m_1212_, v_a_1213_);
lean_dec(v_a_1213_);
lean_dec_ref(v_m_1212_);
v_r_1215_ = lean_box(v_res_1214_);
return v_r_1215_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(lean_object* v_00_u03b2_1216_, lean_object* v_a_1217_, lean_object* v_x_1218_){
_start:
{
uint8_t v___x_1219_; 
v___x_1219_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_1217_, v_x_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1220_, lean_object* v_a_1221_, lean_object* v_x_1222_){
_start:
{
uint8_t v_res_1223_; lean_object* v_r_1224_; 
v_res_1223_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(v_00_u03b2_1220_, v_a_1221_, v_x_1222_);
lean_dec(v_x_1222_);
lean_dec(v_a_1221_);
v_r_1224_ = lean_box(v_res_1223_);
return v_r_1224_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1(lean_object* v_00_u03b2_1225_, lean_object* v_data_1226_){
_start:
{
lean_object* v___x_1227_; 
v___x_1227_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_data_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2(lean_object* v_00_u03b2_1228_, lean_object* v_a_1229_, lean_object* v_b_1230_, lean_object* v_x_1231_){
_start:
{
lean_object* v___x_1232_; 
v___x_1232_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_1229_, v_b_1230_, v_x_1231_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1233_, lean_object* v_i_1234_, lean_object* v_source_1235_, lean_object* v_target_1236_){
_start:
{
lean_object* v___x_1237_; 
v___x_1237_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v_i_1234_, v_source_1235_, v_target_1236_);
return v___x_1237_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1238_, lean_object* v_x_1239_, lean_object* v_x_1240_){
_start:
{
lean_object* v___x_1241_; 
v___x_1241_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1239_, v_x_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(lean_object* v_r_1242_, lean_object* v_a_1243_){
_start:
{
lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v_names_1248_; lean_object* v_levels_1249_; lean_object* v_exprs_1250_; lean_object* v_constMap_1251_; lean_object* v_constOrder_1252_; lean_object* v_lineNo_1253_; lean_object* v_cv_1260_; uint8_t v_isUnsafe_1261_; lean_object* v_numFields_1262_; lean_object* v_numParams_1263_; lean_object* v_cidx_1264_; lean_object* v_induct_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1316_; 
v_cv_1260_ = lean_ctor_get(v_r_1242_, 0);
v_isUnsafe_1261_ = lean_ctor_get_uint8(v_r_1242_, sizeof(void*)*5);
v_numFields_1262_ = lean_ctor_get(v_r_1242_, 1);
v_numParams_1263_ = lean_ctor_get(v_r_1242_, 2);
v_cidx_1264_ = lean_ctor_get(v_r_1242_, 3);
v_induct_1265_ = lean_ctor_get(v_r_1242_, 4);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_r_1242_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1267_ = v_r_1242_;
v_isShared_1268_ = v_isSharedCheck_1316_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_induct_1265_);
lean_inc(v_cidx_1264_);
lean_inc(v_numParams_1263_);
lean_inc(v_numFields_1262_);
lean_inc(v_cv_1260_);
lean_dec(v_r_1242_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1316_;
goto v_resetjp_1266_;
}
v___jp_1245_:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1254_ = lean_box(0);
lean_inc(v___y_1246_);
v___x_1255_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1251_, v___y_1246_, v___y_1247_);
v___x_1256_ = lean_array_push(v_constOrder_1252_, v___y_1246_);
v___x_1257_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1257_, 0, v_names_1248_);
lean_ctor_set(v___x_1257_, 1, v_levels_1249_);
lean_ctor_set(v___x_1257_, 2, v_exprs_1250_);
lean_ctor_set(v___x_1257_, 3, v___x_1255_);
lean_ctor_set(v___x_1257_, 4, v___x_1256_);
lean_ctor_set(v___x_1257_, 5, v_lineNo_1253_);
v___x_1258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1254_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
v___x_1259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
return v___x_1259_;
}
v_resetjp_1266_:
{
lean_object* v___x_1269_; 
v___x_1269_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1260_, v_a_1243_);
if (lean_ptr_tag(v___x_1269_) == 0)
{
lean_object* v_a_1270_; lean_object* v_fst_1271_; lean_object* v_snd_1272_; lean_object* v_fst_1274_; lean_object* v_snd_1275_; lean_object* v_names_1292_; lean_object* v___x_1293_; uint8_t v___x_1294_; 
v_a_1270_ = lean_ctor_get(v___x_1269_, 0);
lean_inc(v_a_1270_);
lean_dec_ref_known(v___x_1269_, 1);
v_fst_1271_ = lean_ctor_get(v_a_1270_, 0);
lean_inc(v_fst_1271_);
v_snd_1272_ = lean_ctor_get(v_a_1270_, 1);
lean_inc(v_snd_1272_);
lean_dec(v_a_1270_);
v_names_1292_ = lean_ctor_get(v_snd_1272_, 0);
v___x_1293_ = lean_array_get_size(v_names_1292_);
v___x_1294_ = lean_nat_dec_lt(v_induct_1265_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v_a_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1306_; 
lean_dec(v_fst_1271_);
lean_del_object(v___x_1267_);
lean_dec(v_cidx_1264_);
lean_dec(v_numParams_1263_);
lean_dec(v_numFields_1262_);
v___x_1295_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1296_ = l_Nat_reprFast(v_induct_1265_);
lean_dec(v_induct_1265_);
v___x_1297_ = lean_string_append(v___x_1295_, v___x_1296_);
lean_dec_ref(v___x_1296_);
v___x_1298_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1297_, v_snd_1272_);
lean_dec(v_snd_1272_);
lean_dec_ref(v___x_1297_);
v_a_1299_ = lean_ctor_get(v___x_1298_, 0);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1298_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1301_ = v___x_1298_;
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_a_1299_);
lean_dec(v___x_1298_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1304_; 
if (v_isShared_1302_ == 0)
{
v___x_1304_ = v___x_1301_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_a_1299_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
}
else
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_array_fget(v_names_1292_, v_induct_1265_);
lean_dec(v_induct_1265_);
v_fst_1274_ = v___x_1307_;
v_snd_1275_ = v_snd_1272_;
goto v___jp_1273_;
}
v___jp_1273_:
{
lean_object* v_name_1276_; lean_object* v_names_1277_; lean_object* v_levels_1278_; lean_object* v_exprs_1279_; lean_object* v_constMap_1280_; lean_object* v_constOrder_1281_; lean_object* v_lineNo_1282_; lean_object* v___x_1284_; 
v_name_1276_ = lean_ctor_get(v_fst_1271_, 0);
lean_inc(v_name_1276_);
v_names_1277_ = lean_ctor_get(v_snd_1275_, 0);
v_levels_1278_ = lean_ctor_get(v_snd_1275_, 1);
v_exprs_1279_ = lean_ctor_get(v_snd_1275_, 2);
v_constMap_1280_ = lean_ctor_get(v_snd_1275_, 3);
v_constOrder_1281_ = lean_ctor_get(v_snd_1275_, 4);
v_lineNo_1282_ = lean_ctor_get(v_snd_1275_, 5);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 4, v_numFields_1262_);
lean_ctor_set(v___x_1267_, 3, v_numParams_1263_);
lean_ctor_set(v___x_1267_, 2, v_cidx_1264_);
lean_ctor_set(v___x_1267_, 1, v_fst_1274_);
lean_ctor_set(v___x_1267_, 0, v_fst_1271_);
v___x_1284_ = v___x_1267_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_fst_1271_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_fst_1274_);
lean_ctor_set(v_reuseFailAlloc_1291_, 2, v_cidx_1264_);
lean_ctor_set(v_reuseFailAlloc_1291_, 3, v_numParams_1263_);
lean_ctor_set(v_reuseFailAlloc_1291_, 4, v_numFields_1262_);
lean_ctor_set_uint8(v_reuseFailAlloc_1291_, sizeof(void*)*5, v_isUnsafe_1261_);
v___x_1284_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___x_1285_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
v___x_1286_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1280_, v_name_1276_);
if (v___x_1286_ == 0)
{
lean_inc(v_lineNo_1282_);
lean_inc_ref(v_constOrder_1281_);
lean_inc_ref(v_constMap_1280_);
lean_inc_ref(v_exprs_1279_);
lean_inc_ref(v_levels_1278_);
lean_inc_ref(v_names_1277_);
lean_dec_ref(v_snd_1275_);
v___y_1246_ = v_name_1276_;
v___y_1247_ = v___x_1285_;
v_names_1248_ = v_names_1277_;
v_levels_1249_ = v_levels_1278_;
v_exprs_1250_ = v_exprs_1279_;
v_constMap_1251_ = v_constMap_1280_;
v_constOrder_1252_ = v_constOrder_1281_;
v_lineNo_1253_ = v_lineNo_1282_;
goto v___jp_1245_;
}
else
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
lean_dec_ref_known(v___x_1285_, 1);
v___x_1287_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1288_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1276_, v___x_1286_);
v___x_1289_ = lean_string_append(v___x_1287_, v___x_1288_);
lean_dec_ref(v___x_1288_);
v___x_1290_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1289_, v_snd_1275_);
lean_dec_ref(v_snd_1275_);
lean_dec_ref(v___x_1289_);
return v___x_1290_;
}
}
}
}
else
{
lean_object* v_a_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1315_; 
lean_del_object(v___x_1267_);
lean_dec(v_induct_1265_);
lean_dec(v_cidx_1264_);
lean_dec(v_numParams_1263_);
lean_dec(v_numFields_1262_);
v_a_1308_ = lean_ctor_get(v___x_1269_, 0);
v_isSharedCheck_1315_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1310_ = v___x_1269_;
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_a_1308_);
lean_dec(v___x_1269_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1313_; 
if (v_isShared_1311_ == 0)
{
v___x_1313_ = v___x_1310_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_a_1308_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor___boxed(lean_object* v_r_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_){
_start:
{
lean_object* v_res_1320_; 
v_res_1320_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_r_1317_, v_a_1318_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(lean_object* v_x_1321_, lean_object* v_x_1322_, lean_object* v___y_1323_){
_start:
{
if (!lean_is_scalar(v_x_1321_))
{
lean_object* v_head_1328_; lean_object* v_tail_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1387_; 
v_head_1328_ = lean_ctor_get(v_x_1321_, 0);
v_tail_1329_ = lean_ctor_get(v_x_1321_, 1);
v_isSharedCheck_1387_ = !lean_is_exclusive(v_x_1321_);
if (v_isSharedCheck_1387_ == 0)
{
v___x_1331_ = v_x_1321_;
v_isShared_1332_ = v_isSharedCheck_1387_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_tail_1329_);
lean_inc(v_head_1328_);
lean_dec(v_x_1321_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1387_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v_ctor_1333_; lean_object* v_nfields_1334_; lean_object* v_rhs_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1386_; 
v_ctor_1333_ = lean_ctor_get(v_head_1328_, 0);
v_nfields_1334_ = lean_ctor_get(v_head_1328_, 1);
v_rhs_1335_ = lean_ctor_get(v_head_1328_, 2);
v_isSharedCheck_1386_ = !lean_is_exclusive(v_head_1328_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1337_ = v_head_1328_;
v_isShared_1338_ = v_isSharedCheck_1386_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_rhs_1335_);
lean_inc(v_nfields_1334_);
lean_inc(v_ctor_1333_);
lean_dec(v_head_1328_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1386_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___y_1340_; lean_object* v_fst_1341_; lean_object* v_snd_1342_; lean_object* v_fst_1351_; lean_object* v_snd_1352_; lean_object* v_exprs_1353_; lean_object* v_names_1369_; lean_object* v_exprs_1370_; lean_object* v___x_1371_; uint8_t v___x_1372_; 
v_names_1369_ = lean_ctor_get(v___y_1323_, 0);
v_exprs_1370_ = lean_ctor_get(v___y_1323_, 2);
v___x_1371_ = lean_array_get_size(v_names_1369_);
v___x_1372_ = lean_nat_dec_lt(v_ctor_1333_, v___x_1371_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v_a_1377_; lean_object* v___x_1379_; uint8_t v_isShared_1380_; uint8_t v_isSharedCheck_1384_; 
lean_del_object(v___x_1337_);
lean_dec(v_rhs_1335_);
lean_dec(v_nfields_1334_);
lean_del_object(v___x_1331_);
lean_dec(v_tail_1329_);
lean_dec(v_x_1322_);
v___x_1373_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1374_ = l_Nat_reprFast(v_ctor_1333_);
lean_dec(v_ctor_1333_);
v___x_1375_ = lean_string_append(v___x_1373_, v___x_1374_);
lean_dec_ref(v___x_1374_);
v___x_1376_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1375_, v___y_1323_);
lean_dec_ref(v___y_1323_);
lean_dec_ref(v___x_1375_);
v_a_1377_ = lean_ctor_get(v___x_1376_, 0);
v_isSharedCheck_1384_ = !lean_is_exclusive(v___x_1376_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1379_ = v___x_1376_;
v_isShared_1380_ = v_isSharedCheck_1384_;
goto v_resetjp_1378_;
}
else
{
lean_inc(v_a_1377_);
lean_dec(v___x_1376_);
v___x_1379_ = lean_box(0);
v_isShared_1380_ = v_isSharedCheck_1384_;
goto v_resetjp_1378_;
}
v_resetjp_1378_:
{
lean_object* v___x_1382_; 
if (v_isShared_1380_ == 0)
{
v___x_1382_ = v___x_1379_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_a_1377_);
v___x_1382_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
return v___x_1382_;
}
}
}
else
{
lean_object* v___x_1385_; 
lean_inc_ref(v_exprs_1370_);
v___x_1385_ = lean_array_fget(v_names_1369_, v_ctor_1333_);
lean_dec(v_ctor_1333_);
v_fst_1351_ = v___x_1385_;
v_snd_1352_ = v___y_1323_;
v_exprs_1353_ = v_exprs_1370_;
goto v___jp_1350_;
}
v___jp_1339_:
{
lean_object* v___x_1344_; 
if (v_isShared_1338_ == 0)
{
lean_ctor_set(v___x_1337_, 2, v_fst_1341_);
lean_ctor_set(v___x_1337_, 0, v___y_1340_);
v___x_1344_ = v___x_1337_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v___y_1340_);
lean_ctor_set(v_reuseFailAlloc_1349_, 1, v_nfields_1334_);
lean_ctor_set(v_reuseFailAlloc_1349_, 2, v_fst_1341_);
v___x_1344_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
lean_object* v___x_1346_; 
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 1, v_x_1322_);
lean_ctor_set(v___x_1331_, 0, v___x_1344_);
v___x_1346_ = v___x_1331_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v___x_1344_);
lean_ctor_set(v_reuseFailAlloc_1348_, 1, v_x_1322_);
v___x_1346_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
v_x_1321_ = v_tail_1329_;
v_x_1322_ = v___x_1346_;
v___y_1323_ = v_snd_1342_;
goto _start;
}
}
}
v___jp_1350_:
{
lean_object* v___x_1354_; uint8_t v___x_1355_; 
v___x_1354_ = lean_array_get_size(v_exprs_1353_);
v___x_1355_ = lean_nat_dec_lt(v_rhs_1335_, v___x_1354_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v_a_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1367_; 
lean_dec_ref(v_exprs_1353_);
lean_dec(v_fst_1351_);
lean_del_object(v___x_1337_);
lean_dec(v_nfields_1334_);
lean_del_object(v___x_1331_);
lean_dec(v_tail_1329_);
lean_dec(v_x_1322_);
v___x_1356_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1357_ = l_Nat_reprFast(v_rhs_1335_);
lean_dec(v_rhs_1335_);
v___x_1358_ = lean_string_append(v___x_1356_, v___x_1357_);
lean_dec_ref(v___x_1357_);
v___x_1359_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1358_, v_snd_1352_);
lean_dec_ref(v_snd_1352_);
lean_dec_ref(v___x_1358_);
v_a_1360_ = lean_ctor_get(v___x_1359_, 0);
v_isSharedCheck_1367_ = !lean_is_exclusive(v___x_1359_);
if (v_isSharedCheck_1367_ == 0)
{
v___x_1362_ = v___x_1359_;
v_isShared_1363_ = v_isSharedCheck_1367_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_a_1360_);
lean_dec(v___x_1359_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1367_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___x_1365_; 
if (v_isShared_1363_ == 0)
{
v___x_1365_ = v___x_1362_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v_a_1360_);
v___x_1365_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
return v___x_1365_;
}
}
}
else
{
lean_object* v___x_1368_; 
v___x_1368_ = lean_array_fget(v_exprs_1353_, v_rhs_1335_);
lean_dec(v_rhs_1335_);
lean_dec_ref(v_exprs_1353_);
v___y_1340_ = v_fst_1351_;
v_fst_1341_ = v___x_1368_;
v_snd_1342_ = v_snd_1352_;
goto v___jp_1339_;
}
}
}
}
}
else
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = l_List_reverse___redArg(v_x_1322_);
v___x_1326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1325_);
lean_ctor_set(v___x_1326_, 1, v___y_1323_);
v___x_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
return v___x_1327_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0___boxed(lean_object* v_x_1388_, lean_object* v_x_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v_res_1392_; 
v_res_1392_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_x_1388_, v_x_1389_, v___y_1390_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(lean_object* v_r_1393_, lean_object* v_a_1394_){
_start:
{
lean_object* v_cv_1396_; uint8_t v_isUnsafe_1397_; uint8_t v_k_1398_; lean_object* v_numIndices_1399_; lean_object* v_numMinors_1400_; lean_object* v_numMotives_1401_; lean_object* v_numParams_1402_; lean_object* v_rules_1403_; lean_object* v_all_1404_; lean_object* v___x_1406_; uint8_t v_isShared_1407_; uint8_t v_isSharedCheck_1486_; 
v_cv_1396_ = lean_ctor_get(v_r_1393_, 0);
v_isUnsafe_1397_ = lean_ctor_get_uint8(v_r_1393_, sizeof(void*)*7);
v_k_1398_ = lean_ctor_get_uint8(v_r_1393_, sizeof(void*)*7 + 1);
v_numIndices_1399_ = lean_ctor_get(v_r_1393_, 1);
v_numMinors_1400_ = lean_ctor_get(v_r_1393_, 2);
v_numMotives_1401_ = lean_ctor_get(v_r_1393_, 3);
v_numParams_1402_ = lean_ctor_get(v_r_1393_, 4);
v_rules_1403_ = lean_ctor_get(v_r_1393_, 5);
v_all_1404_ = lean_ctor_get(v_r_1393_, 6);
v_isSharedCheck_1486_ = !lean_is_exclusive(v_r_1393_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1406_ = v_r_1393_;
v_isShared_1407_ = v_isSharedCheck_1486_;
goto v_resetjp_1405_;
}
else
{
lean_inc(v_all_1404_);
lean_inc(v_rules_1403_);
lean_inc(v_numParams_1402_);
lean_inc(v_numMotives_1401_);
lean_inc(v_numMinors_1400_);
lean_inc(v_numIndices_1399_);
lean_inc(v_cv_1396_);
lean_dec(v_r_1393_);
v___x_1406_ = lean_box(0);
v_isShared_1407_ = v_isSharedCheck_1486_;
goto v_resetjp_1405_;
}
v_resetjp_1405_:
{
lean_object* v___x_1408_; 
v___x_1408_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1396_, v_a_1394_);
if (lean_ptr_tag(v___x_1408_) == 0)
{
lean_object* v_a_1409_; lean_object* v_fst_1410_; lean_object* v_snd_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v_a_1409_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_a_1409_);
lean_dec_ref_known(v___x_1408_, 1);
v_fst_1410_ = lean_ctor_get(v_a_1409_, 0);
lean_inc(v_fst_1410_);
v_snd_1411_ = lean_ctor_get(v_a_1409_, 1);
lean_inc(v_snd_1411_);
lean_dec(v_a_1409_);
v___x_1412_ = lean_box(0);
v___x_1413_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_rules_1403_, v___x_1412_, v_snd_1411_);
if (lean_ptr_tag(v___x_1413_) == 0)
{
lean_object* v_a_1414_; lean_object* v_fst_1415_; lean_object* v_snd_1416_; lean_object* v___x_1417_; 
v_a_1414_ = lean_ctor_get(v___x_1413_, 0);
lean_inc(v_a_1414_);
lean_dec_ref_known(v___x_1413_, 1);
v_fst_1415_ = lean_ctor_get(v_a_1414_, 0);
lean_inc(v_fst_1415_);
v_snd_1416_ = lean_ctor_get(v_a_1414_, 1);
lean_inc(v_snd_1416_);
lean_dec(v_a_1414_);
v___x_1417_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1404_, v_snd_1416_);
if (lean_ptr_tag(v___x_1417_) == 0)
{
lean_object* v_a_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1461_; 
v_a_1418_ = lean_ctor_get(v___x_1417_, 0);
v_isSharedCheck_1461_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1420_ = v___x_1417_;
v_isShared_1421_ = v_isSharedCheck_1461_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_a_1418_);
lean_dec(v___x_1417_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1461_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v_snd_1422_; lean_object* v_fst_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1460_; 
v_snd_1422_ = lean_ctor_get(v_a_1418_, 1);
v_fst_1423_ = lean_ctor_get(v_a_1418_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v_a_1418_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1425_ = v_a_1418_;
v_isShared_1426_ = v_isSharedCheck_1460_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_snd_1422_);
lean_inc(v_fst_1423_);
lean_dec(v_a_1418_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1460_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v_name_1427_; lean_object* v_names_1428_; lean_object* v_levels_1429_; lean_object* v_exprs_1430_; lean_object* v_constMap_1431_; lean_object* v_constOrder_1432_; lean_object* v_lineNo_1433_; lean_object* v___x_1435_; 
v_name_1427_ = lean_ctor_get(v_fst_1410_, 0);
lean_inc(v_name_1427_);
v_names_1428_ = lean_ctor_get(v_snd_1422_, 0);
v_levels_1429_ = lean_ctor_get(v_snd_1422_, 1);
v_exprs_1430_ = lean_ctor_get(v_snd_1422_, 2);
v_constMap_1431_ = lean_ctor_get(v_snd_1422_, 3);
v_constOrder_1432_ = lean_ctor_get(v_snd_1422_, 4);
v_lineNo_1433_ = lean_ctor_get(v_snd_1422_, 5);
if (v_isShared_1407_ == 0)
{
lean_ctor_set(v___x_1406_, 6, v_fst_1415_);
lean_ctor_set(v___x_1406_, 5, v_numMinors_1400_);
lean_ctor_set(v___x_1406_, 4, v_numMotives_1401_);
lean_ctor_set(v___x_1406_, 3, v_numIndices_1399_);
lean_ctor_set(v___x_1406_, 2, v_numParams_1402_);
lean_ctor_set(v___x_1406_, 1, v_fst_1423_);
lean_ctor_set(v___x_1406_, 0, v_fst_1410_);
v___x_1435_ = v___x_1406_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_fst_1410_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v_fst_1423_);
lean_ctor_set(v_reuseFailAlloc_1459_, 2, v_numParams_1402_);
lean_ctor_set(v_reuseFailAlloc_1459_, 3, v_numIndices_1399_);
lean_ctor_set(v_reuseFailAlloc_1459_, 4, v_numMotives_1401_);
lean_ctor_set(v_reuseFailAlloc_1459_, 5, v_numMinors_1400_);
lean_ctor_set(v_reuseFailAlloc_1459_, 6, v_fst_1415_);
v___x_1435_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
lean_object* v___x_1436_; lean_object* v_names_1438_; lean_object* v_levels_1439_; lean_object* v_exprs_1440_; lean_object* v_constMap_1441_; lean_object* v_constOrder_1442_; lean_object* v_lineNo_1443_; uint8_t v___x_1454_; 
lean_ctor_set_uint8(v___x_1435_, sizeof(void*)*7, v_k_1398_);
lean_ctor_set_uint8(v___x_1435_, sizeof(void*)*7 + 1, v_isUnsafe_1397_);
v___x_1436_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
v___x_1454_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1431_, v_name_1427_);
if (v___x_1454_ == 0)
{
lean_inc(v_lineNo_1433_);
lean_inc_ref(v_constOrder_1432_);
lean_inc_ref(v_constMap_1431_);
lean_inc_ref(v_exprs_1430_);
lean_inc_ref(v_levels_1429_);
lean_inc_ref(v_names_1428_);
lean_dec(v_snd_1422_);
v_names_1438_ = v_names_1428_;
v_levels_1439_ = v_levels_1429_;
v_exprs_1440_ = v_exprs_1430_;
v_constMap_1441_ = v_constMap_1431_;
v_constOrder_1442_ = v_constOrder_1432_;
v_lineNo_1443_ = v_lineNo_1433_;
goto v___jp_1437_;
}
else
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
lean_dec_ref_known(v___x_1436_, 1);
lean_del_object(v___x_1425_);
lean_del_object(v___x_1420_);
v___x_1455_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1456_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1427_, v___x_1454_);
v___x_1457_ = lean_string_append(v___x_1455_, v___x_1456_);
lean_dec_ref(v___x_1456_);
v___x_1458_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1457_, v_snd_1422_);
lean_dec(v_snd_1422_);
lean_dec_ref(v___x_1457_);
return v___x_1458_;
}
v___jp_1437_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1449_; 
v___x_1444_ = lean_box(0);
lean_inc(v_name_1427_);
v___x_1445_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1441_, v_name_1427_, v___x_1436_);
v___x_1446_ = lean_array_push(v_constOrder_1442_, v_name_1427_);
v___x_1447_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1447_, 0, v_names_1438_);
lean_ctor_set(v___x_1447_, 1, v_levels_1439_);
lean_ctor_set(v___x_1447_, 2, v_exprs_1440_);
lean_ctor_set(v___x_1447_, 3, v___x_1445_);
lean_ctor_set(v___x_1447_, 4, v___x_1446_);
lean_ctor_set(v___x_1447_, 5, v_lineNo_1443_);
if (v_isShared_1426_ == 0)
{
lean_ctor_set(v___x_1425_, 1, v___x_1447_);
lean_ctor_set(v___x_1425_, 0, v___x_1444_);
v___x_1449_ = v___x_1425_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v___x_1444_);
lean_ctor_set(v_reuseFailAlloc_1453_, 1, v___x_1447_);
v___x_1449_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
lean_object* v___x_1451_; 
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v___x_1449_);
v___x_1451_ = v___x_1420_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v___x_1449_);
v___x_1451_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
return v___x_1451_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1462_; lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1469_; 
lean_dec(v_fst_1415_);
lean_dec(v_fst_1410_);
lean_del_object(v___x_1406_);
lean_dec(v_numParams_1402_);
lean_dec(v_numMotives_1401_);
lean_dec(v_numMinors_1400_);
lean_dec(v_numIndices_1399_);
v_a_1462_ = lean_ctor_get(v___x_1417_, 0);
v_isSharedCheck_1469_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1469_ == 0)
{
v___x_1464_ = v___x_1417_;
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
else
{
lean_inc(v_a_1462_);
lean_dec(v___x_1417_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1467_; 
if (v_isShared_1465_ == 0)
{
v___x_1467_ = v___x_1464_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1468_; 
v_reuseFailAlloc_1468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1468_, 0, v_a_1462_);
v___x_1467_ = v_reuseFailAlloc_1468_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
return v___x_1467_;
}
}
}
}
else
{
lean_object* v_a_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1477_; 
lean_dec(v_fst_1410_);
lean_del_object(v___x_1406_);
lean_dec(v_all_1404_);
lean_dec(v_numParams_1402_);
lean_dec(v_numMotives_1401_);
lean_dec(v_numMinors_1400_);
lean_dec(v_numIndices_1399_);
v_a_1470_ = lean_ctor_get(v___x_1413_, 0);
v_isSharedCheck_1477_ = !lean_is_exclusive(v___x_1413_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1472_ = v___x_1413_;
v_isShared_1473_ = v_isSharedCheck_1477_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_a_1470_);
lean_dec(v___x_1413_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1477_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v___x_1475_; 
if (v_isShared_1473_ == 0)
{
v___x_1475_ = v___x_1472_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v_a_1470_);
v___x_1475_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
return v___x_1475_;
}
}
}
}
else
{
lean_object* v_a_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1485_; 
lean_del_object(v___x_1406_);
lean_dec(v_all_1404_);
lean_dec(v_rules_1403_);
lean_dec(v_numParams_1402_);
lean_dec(v_numMotives_1401_);
lean_dec(v_numMinors_1400_);
lean_dec(v_numIndices_1399_);
v_a_1478_ = lean_ctor_get(v___x_1408_, 0);
v_isSharedCheck_1485_ = !lean_is_exclusive(v___x_1408_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1480_ = v___x_1408_;
v_isShared_1481_ = v_isSharedCheck_1485_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_a_1478_);
lean_dec(v___x_1408_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1485_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1483_; 
if (v_isShared_1481_ == 0)
{
v___x_1483_ = v___x_1480_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v_a_1478_);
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
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec___boxed(lean_object* v_r_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_r_1487_, v_a_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(lean_object* v_as_1491_, lean_object* v___y_1492_){
_start:
{
if (!lean_is_scalar(v_as_1491_))
{
lean_object* v_head_1497_; lean_object* v_tail_1498_; lean_object* v___x_1499_; 
v_head_1497_ = lean_ctor_get(v_as_1491_, 0);
lean_inc(v_head_1497_);
v_tail_1498_ = lean_ctor_get(v_as_1491_, 1);
lean_inc(v_tail_1498_);
lean_dec_ref_known(v_as_1491_, 2);
v___x_1499_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_head_1497_, v___y_1492_);
if (lean_ptr_tag(v___x_1499_) == 0)
{
lean_object* v_a_1500_; lean_object* v_snd_1501_; 
v_a_1500_ = lean_ctor_get(v___x_1499_, 0);
lean_inc(v_a_1500_);
lean_dec_ref_known(v___x_1499_, 1);
v_snd_1501_ = lean_ctor_get(v_a_1500_, 1);
lean_inc(v_snd_1501_);
lean_dec(v_a_1500_);
v_as_1491_ = v_tail_1498_;
v___y_1492_ = v_snd_1501_;
goto _start;
}
else
{
lean_dec(v_tail_1498_);
return v___x_1499_;
}
}
else
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1494_ = lean_box(0);
v___x_1495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1495_, 0, v___x_1494_);
lean_ctor_set(v___x_1495_, 1, v___y_1492_);
v___x_1496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1495_);
return v___x_1496_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1___boxed(lean_object* v_as_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
lean_object* v_res_1506_; 
v_res_1506_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_as_1503_, v___y_1504_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(lean_object* v_as_1507_, lean_object* v___y_1508_){
_start:
{
if (!lean_is_scalar(v_as_1507_))
{
lean_object* v_head_1513_; lean_object* v_tail_1514_; lean_object* v___x_1515_; 
v_head_1513_ = lean_ctor_get(v_as_1507_, 0);
lean_inc(v_head_1513_);
v_tail_1514_ = lean_ctor_get(v_as_1507_, 1);
lean_inc(v_tail_1514_);
lean_dec_ref_known(v_as_1507_, 2);
v___x_1515_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_head_1513_, v___y_1508_);
if (lean_ptr_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v_snd_1517_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc(v_a_1516_);
lean_dec_ref_known(v___x_1515_, 1);
v_snd_1517_ = lean_ctor_get(v_a_1516_, 1);
lean_inc(v_snd_1517_);
lean_dec(v_a_1516_);
v_as_1507_ = v_tail_1514_;
v___y_1508_ = v_snd_1517_;
goto _start;
}
else
{
lean_dec(v_tail_1514_);
return v___x_1515_;
}
}
else
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1510_ = lean_box(0);
v___x_1511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1510_);
lean_ctor_set(v___x_1511_, 1, v___y_1508_);
v___x_1512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1512_, 0, v___x_1511_);
return v___x_1512_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0___boxed(lean_object* v_as_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_as_1519_, v___y_1520_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(lean_object* v_as_1523_, lean_object* v___y_1524_){
_start:
{
if (!lean_is_scalar(v_as_1523_))
{
lean_object* v_head_1529_; lean_object* v_tail_1530_; lean_object* v___x_1531_; 
v_head_1529_ = lean_ctor_get(v_as_1523_, 0);
lean_inc(v_head_1529_);
v_tail_1530_ = lean_ctor_get(v_as_1523_, 1);
lean_inc(v_tail_1530_);
lean_dec_ref_known(v_as_1523_, 2);
v___x_1531_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_head_1529_, v___y_1524_);
if (lean_ptr_tag(v___x_1531_) == 0)
{
lean_object* v_a_1532_; lean_object* v_snd_1533_; 
v_a_1532_ = lean_ctor_get(v___x_1531_, 0);
lean_inc(v_a_1532_);
lean_dec_ref_known(v___x_1531_, 1);
v_snd_1533_ = lean_ctor_get(v_a_1532_, 1);
lean_inc(v_snd_1533_);
lean_dec(v_a_1532_);
v_as_1523_ = v_tail_1530_;
v___y_1524_ = v_snd_1533_;
goto _start;
}
else
{
lean_dec(v_tail_1530_);
return v___x_1531_;
}
}
else
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1526_ = lean_box(0);
v___x_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
lean_ctor_set(v___x_1527_, 1, v___y_1524_);
v___x_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
return v___x_1528_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2___boxed(lean_object* v_as_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_as_1535_, v___y_1536_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(lean_object* v_x_1548_, lean_object* v_a_1549_){
_start:
{
lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v_names_1554_; lean_object* v_levels_1555_; lean_object* v_exprs_1556_; lean_object* v_constMap_1557_; lean_object* v_constOrder_1558_; lean_object* v_lineNo_1559_; lean_object* v___y_1567_; lean_object* v___y_1568_; lean_object* v_names_1569_; lean_object* v_levels_1570_; lean_object* v_exprs_1571_; lean_object* v_constMap_1572_; lean_object* v_constOrder_1573_; lean_object* v_lineNo_1574_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v_names_1584_; lean_object* v_levels_1585_; lean_object* v_exprs_1586_; lean_object* v_constMap_1587_; lean_object* v_constOrder_1588_; lean_object* v_lineNo_1589_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v_names_1599_; lean_object* v_levels_1600_; lean_object* v_exprs_1601_; lean_object* v_constMap_1602_; lean_object* v_constOrder_1603_; lean_object* v_lineNo_1604_; 
switch(lean_ptr_tag(v_x_1548_))
{
case 0:
{
lean_object* v_cv_1611_; uint8_t v_isUnsafe_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1669_; 
v_cv_1611_ = lean_ctor_get(v_x_1548_, 0);
v_isUnsafe_1612_ = lean_ctor_get_uint8(v_x_1548_, sizeof(void*)*1);
v_isSharedCheck_1669_ = !lean_is_exclusive(v_x_1548_);
if (v_isSharedCheck_1669_ == 0)
{
v___x_1614_ = v_x_1548_;
v_isShared_1615_ = v_isSharedCheck_1669_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_cv_1611_);
lean_dec(v_x_1548_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1669_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1616_; 
v___x_1616_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1611_, v_a_1549_);
if (lean_ptr_tag(v___x_1616_) == 0)
{
lean_object* v_a_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1660_; 
v_a_1617_ = lean_ctor_get(v___x_1616_, 0);
v_isSharedCheck_1660_ = !lean_is_exclusive(v___x_1616_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1619_ = v___x_1616_;
v_isShared_1620_ = v_isSharedCheck_1660_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_a_1617_);
lean_dec(v___x_1616_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1660_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v_fst_1621_; lean_object* v_snd_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1659_; 
v_fst_1621_ = lean_ctor_get(v_a_1617_, 0);
v_snd_1622_ = lean_ctor_get(v_a_1617_, 1);
v_isSharedCheck_1659_ = !lean_is_exclusive(v_a_1617_);
if (v_isSharedCheck_1659_ == 0)
{
v___x_1624_ = v_a_1617_;
v_isShared_1625_ = v_isSharedCheck_1659_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_snd_1622_);
lean_inc(v_fst_1621_);
lean_dec(v_a_1617_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1659_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v_name_1626_; lean_object* v_names_1627_; lean_object* v_levels_1628_; lean_object* v_exprs_1629_; lean_object* v_constMap_1630_; lean_object* v_constOrder_1631_; lean_object* v_lineNo_1632_; lean_object* v___x_1634_; 
v_name_1626_ = lean_ctor_get(v_fst_1621_, 0);
lean_inc(v_name_1626_);
v_names_1627_ = lean_ctor_get(v_snd_1622_, 0);
v_levels_1628_ = lean_ctor_get(v_snd_1622_, 1);
v_exprs_1629_ = lean_ctor_get(v_snd_1622_, 2);
v_constMap_1630_ = lean_ctor_get(v_snd_1622_, 3);
v_constOrder_1631_ = lean_ctor_get(v_snd_1622_, 4);
v_lineNo_1632_ = lean_ctor_get(v_snd_1622_, 5);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 0, v_fst_1621_);
v___x_1634_ = v___x_1614_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v_fst_1621_);
lean_ctor_set_uint8(v_reuseFailAlloc_1658_, sizeof(void*)*1, v_isUnsafe_1612_);
v___x_1634_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
lean_object* v___x_1635_; lean_object* v_names_1637_; lean_object* v_levels_1638_; lean_object* v_exprs_1639_; lean_object* v_constMap_1640_; lean_object* v_constOrder_1641_; lean_object* v_lineNo_1642_; uint8_t v___x_1653_; 
v___x_1635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1634_);
v___x_1653_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1630_, v_name_1626_);
if (v___x_1653_ == 0)
{
lean_inc(v_lineNo_1632_);
lean_inc_ref(v_constOrder_1631_);
lean_inc_ref(v_constMap_1630_);
lean_inc_ref(v_exprs_1629_);
lean_inc_ref(v_levels_1628_);
lean_inc_ref(v_names_1627_);
lean_dec(v_snd_1622_);
v_names_1637_ = v_names_1627_;
v_levels_1638_ = v_levels_1628_;
v_exprs_1639_ = v_exprs_1629_;
v_constMap_1640_ = v_constMap_1630_;
v_constOrder_1641_ = v_constOrder_1631_;
v_lineNo_1642_ = v_lineNo_1632_;
goto v___jp_1636_;
}
else
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
lean_dec_ref_known(v___x_1635_, 1);
lean_del_object(v___x_1624_);
lean_del_object(v___x_1619_);
v___x_1654_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1655_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1626_, v___x_1653_);
v___x_1656_ = lean_string_append(v___x_1654_, v___x_1655_);
lean_dec_ref(v___x_1655_);
v___x_1657_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1656_, v_snd_1622_);
lean_dec(v_snd_1622_);
lean_dec_ref(v___x_1656_);
return v___x_1657_;
}
v___jp_1636_:
{
lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1648_; 
v___x_1643_ = lean_box(0);
lean_inc(v_name_1626_);
v___x_1644_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1640_, v_name_1626_, v___x_1635_);
v___x_1645_ = lean_array_push(v_constOrder_1641_, v_name_1626_);
v___x_1646_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1646_, 0, v_names_1637_);
lean_ctor_set(v___x_1646_, 1, v_levels_1638_);
lean_ctor_set(v___x_1646_, 2, v_exprs_1639_);
lean_ctor_set(v___x_1646_, 3, v___x_1644_);
lean_ctor_set(v___x_1646_, 4, v___x_1645_);
lean_ctor_set(v___x_1646_, 5, v_lineNo_1642_);
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 1, v___x_1646_);
lean_ctor_set(v___x_1624_, 0, v___x_1643_);
v___x_1648_ = v___x_1624_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1643_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v___x_1646_);
v___x_1648_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1650_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1648_);
v___x_1650_ = v___x_1619_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1648_);
v___x_1650_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
return v___x_1650_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1668_; 
lean_del_object(v___x_1614_);
v_a_1661_ = lean_ctor_get(v___x_1616_, 0);
v_isSharedCheck_1668_ = !lean_is_exclusive(v___x_1616_);
if (v_isSharedCheck_1668_ == 0)
{
v___x_1663_ = v___x_1616_;
v_isShared_1664_ = v_isSharedCheck_1668_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_a_1661_);
lean_dec(v___x_1616_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1668_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1666_; 
if (v_isShared_1664_ == 0)
{
v___x_1666_ = v___x_1663_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v_a_1661_);
v___x_1666_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
return v___x_1666_;
}
}
}
}
}
case 1:
{
lean_object* v_cv_1670_; lean_object* v_value_1671_; lean_object* v_hints_1672_; lean_object* v_safety_1673_; lean_object* v_all_1674_; lean_object* v___x_1675_; 
v_cv_1670_ = lean_ctor_get(v_x_1548_, 0);
lean_inc_ref(v_cv_1670_);
v_value_1671_ = lean_ctor_get(v_x_1548_, 1);
lean_inc(v_value_1671_);
v_hints_1672_ = lean_ctor_get(v_x_1548_, 2);
lean_inc(v_hints_1672_);
v_safety_1673_ = lean_ctor_get(v_x_1548_, 3);
lean_inc_ref(v_safety_1673_);
v_all_1674_ = lean_ctor_get(v_x_1548_, 4);
lean_inc(v_all_1674_);
lean_dec_ref_known(v_x_1548_, 5);
v___x_1675_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1670_, v_a_1549_);
if (lean_ptr_tag(v___x_1675_) == 0)
{
lean_object* v_a_1676_; lean_object* v_fst_1677_; lean_object* v_snd_1678_; lean_object* v___y_1680_; uint8_t v___y_1681_; lean_object* v_fst_1682_; lean_object* v_snd_1683_; lean_object* v___y_1711_; uint8_t v_safety_1712_; lean_object* v___y_1713_; lean_object* v___y_1731_; 
v_a_1676_ = lean_ctor_get(v___x_1675_, 0);
lean_inc(v_a_1676_);
lean_dec_ref_known(v___x_1675_, 1);
v_fst_1677_ = lean_ctor_get(v_a_1676_, 0);
lean_inc(v_fst_1677_);
v_snd_1678_ = lean_ctor_get(v_a_1676_, 1);
lean_inc(v_snd_1678_);
lean_dec(v_a_1676_);
if (!lean_is_scalar(v_hints_1672_))
{
lean_object* v_n_1754_; uint32_t v___x_1755_; lean_object* v___x_1756_; 
v_n_1754_ = lean_ctor_get(v_hints_1672_, 0);
lean_inc(v_n_1754_);
lean_dec_ref_known(v_hints_1672_, 1);
v___x_1755_ = lean_uint32_of_nat(v_n_1754_);
lean_dec(v_n_1754_);
v___x_1756_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_1756_, 0, v___x_1755_);
v___y_1731_ = v___x_1756_;
goto v___jp_1730_;
}
else
switch(lean_unbox(v_hints_1672_))
{
case 0:
{
lean_object* v___x_1752_; 
v___x_1752_ = lean_box(1);
v___y_1731_ = v___x_1752_;
goto v___jp_1730_;
}
case 1:
{
lean_object* v___x_1753_; 
v___x_1753_ = lean_box(0);
v___y_1731_ = v___x_1753_;
goto v___jp_1730_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1679_:
{
lean_object* v___x_1684_; 
v___x_1684_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1674_, v_snd_1683_);
if (lean_ptr_tag(v___x_1684_) == 0)
{
lean_object* v_a_1685_; lean_object* v_snd_1686_; lean_object* v_fst_1687_; lean_object* v_name_1688_; lean_object* v_names_1689_; lean_object* v_levels_1690_; lean_object* v_exprs_1691_; lean_object* v_constMap_1692_; lean_object* v_constOrder_1693_; lean_object* v_lineNo_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; 
v_a_1685_ = lean_ctor_get(v___x_1684_, 0);
lean_inc(v_a_1685_);
lean_dec_ref_known(v___x_1684_, 1);
v_snd_1686_ = lean_ctor_get(v_a_1685_, 1);
lean_inc(v_snd_1686_);
v_fst_1687_ = lean_ctor_get(v_a_1685_, 0);
lean_inc(v_fst_1687_);
lean_dec(v_a_1685_);
v_name_1688_ = lean_ctor_get(v_fst_1677_, 0);
lean_inc(v_name_1688_);
v_names_1689_ = lean_ctor_get(v_snd_1686_, 0);
v_levels_1690_ = lean_ctor_get(v_snd_1686_, 1);
v_exprs_1691_ = lean_ctor_get(v_snd_1686_, 2);
v_constMap_1692_ = lean_ctor_get(v_snd_1686_, 3);
v_constOrder_1693_ = lean_ctor_get(v_snd_1686_, 4);
v_lineNo_1694_ = lean_ctor_get(v_snd_1686_, 5);
v___x_1695_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1695_, 0, v_fst_1677_);
lean_ctor_set(v___x_1695_, 1, v_fst_1682_);
lean_ctor_set(v___x_1695_, 2, v___y_1680_);
lean_ctor_set(v___x_1695_, 3, v_fst_1687_);
lean_ctor_set_uint8(v___x_1695_, sizeof(void*)*4, v___y_1681_);
v___x_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1696_, 0, v___x_1695_);
v___x_1697_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1692_, v_name_1688_);
if (v___x_1697_ == 0)
{
lean_inc(v_lineNo_1694_);
lean_inc_ref(v_constOrder_1693_);
lean_inc_ref(v_constMap_1692_);
lean_inc_ref(v_exprs_1691_);
lean_inc_ref(v_levels_1690_);
lean_inc_ref(v_names_1689_);
lean_dec(v_snd_1686_);
v___y_1582_ = v_name_1688_;
v___y_1583_ = v___x_1696_;
v_names_1584_ = v_names_1689_;
v_levels_1585_ = v_levels_1690_;
v_exprs_1586_ = v_exprs_1691_;
v_constMap_1587_ = v_constMap_1692_;
v_constOrder_1588_ = v_constOrder_1693_;
v_lineNo_1589_ = v_lineNo_1694_;
goto v___jp_1581_;
}
else
{
lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; 
lean_dec_ref_known(v___x_1696_, 1);
v___x_1698_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1699_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1688_, v___x_1697_);
v___x_1700_ = lean_string_append(v___x_1698_, v___x_1699_);
lean_dec_ref(v___x_1699_);
v___x_1701_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1700_, v_snd_1686_);
lean_dec(v_snd_1686_);
lean_dec_ref(v___x_1700_);
return v___x_1701_;
}
}
else
{
lean_object* v_a_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1709_; 
lean_dec_ref(v_fst_1682_);
lean_dec(v___y_1680_);
lean_dec(v_fst_1677_);
v_a_1702_ = lean_ctor_get(v___x_1684_, 0);
v_isSharedCheck_1709_ = !lean_is_exclusive(v___x_1684_);
if (v_isSharedCheck_1709_ == 0)
{
v___x_1704_ = v___x_1684_;
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_a_1702_);
lean_dec(v___x_1684_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v___x_1707_; 
if (v_isShared_1705_ == 0)
{
v___x_1707_ = v___x_1704_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v_a_1702_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
}
}
v___jp_1710_:
{
lean_object* v_exprs_1714_; lean_object* v___x_1715_; uint8_t v___x_1716_; 
v_exprs_1714_ = lean_ctor_get(v___y_1713_, 2);
v___x_1715_ = lean_array_get_size(v_exprs_1714_);
v___x_1716_ = lean_nat_dec_lt(v_value_1671_, v___x_1715_);
if (v___x_1716_ == 0)
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v_a_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1728_; 
lean_dec(v___y_1711_);
lean_dec(v_fst_1677_);
lean_dec(v_all_1674_);
v___x_1717_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1718_ = l_Nat_reprFast(v_value_1671_);
lean_dec(v_value_1671_);
v___x_1719_ = lean_string_append(v___x_1717_, v___x_1718_);
lean_dec_ref(v___x_1718_);
v___x_1720_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1719_, v___y_1713_);
lean_dec_ref(v___y_1713_);
lean_dec_ref(v___x_1719_);
v_a_1721_ = lean_ctor_get(v___x_1720_, 0);
v_isSharedCheck_1728_ = !lean_is_exclusive(v___x_1720_);
if (v_isSharedCheck_1728_ == 0)
{
v___x_1723_ = v___x_1720_;
v_isShared_1724_ = v_isSharedCheck_1728_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_a_1721_);
lean_dec(v___x_1720_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1728_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1726_; 
if (v_isShared_1724_ == 0)
{
v___x_1726_ = v___x_1723_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1727_; 
v_reuseFailAlloc_1727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1727_, 0, v_a_1721_);
v___x_1726_ = v_reuseFailAlloc_1727_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
return v___x_1726_;
}
}
}
else
{
lean_object* v___x_1729_; 
v___x_1729_ = lean_array_fget(v_exprs_1714_, v_value_1671_);
lean_dec(v_value_1671_);
v___y_1680_ = v___y_1711_;
v___y_1681_ = v_safety_1712_;
v_fst_1682_ = v___x_1729_;
v_snd_1683_ = v___y_1713_;
goto v___jp_1679_;
}
}
v___jp_1730_:
{
lean_object* v___x_1732_; uint8_t v___x_1733_; 
v___x_1732_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__0));
v___x_1733_ = lean_string_dec_eq(v_safety_1673_, v___x_1732_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1734_; uint8_t v___x_1735_; 
v___x_1734_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__1));
v___x_1735_ = lean_string_dec_eq(v_safety_1673_, v___x_1734_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1736_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__2));
v___x_1737_ = lean_string_dec_eq(v_safety_1673_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v_a_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1748_; 
lean_dec(v___y_1731_);
lean_dec(v_fst_1677_);
lean_dec(v_all_1674_);
lean_dec(v_value_1671_);
v___x_1738_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__3));
v___x_1739_ = lean_string_append(v___x_1738_, v_safety_1673_);
lean_dec_ref(v_safety_1673_);
v___x_1740_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1739_, v_snd_1678_);
lean_dec(v_snd_1678_);
lean_dec_ref(v___x_1739_);
v_a_1741_ = lean_ctor_get(v___x_1740_, 0);
v_isSharedCheck_1748_ = !lean_is_exclusive(v___x_1740_);
if (v_isSharedCheck_1748_ == 0)
{
v___x_1743_ = v___x_1740_;
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_a_1741_);
lean_dec(v___x_1740_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1746_; 
if (v_isShared_1744_ == 0)
{
v___x_1746_ = v___x_1743_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v_a_1741_);
v___x_1746_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
return v___x_1746_;
}
}
}
else
{
uint8_t v___x_1749_; 
lean_dec_ref(v_safety_1673_);
v___x_1749_ = 2;
v___y_1711_ = v___y_1731_;
v_safety_1712_ = v___x_1749_;
v___y_1713_ = v_snd_1678_;
goto v___jp_1710_;
}
}
else
{
uint8_t v___x_1750_; 
lean_dec_ref(v_safety_1673_);
v___x_1750_ = 1;
v___y_1711_ = v___y_1731_;
v_safety_1712_ = v___x_1750_;
v___y_1713_ = v_snd_1678_;
goto v___jp_1710_;
}
}
else
{
uint8_t v___x_1751_; 
lean_dec_ref(v_safety_1673_);
v___x_1751_ = 0;
v___y_1711_ = v___y_1731_;
v_safety_1712_ = v___x_1751_;
v___y_1713_ = v_snd_1678_;
goto v___jp_1710_;
}
}
}
else
{
lean_object* v_a_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1764_; 
lean_dec(v_all_1674_);
lean_dec_ref(v_safety_1673_);
lean_dec(v_hints_1672_);
lean_dec(v_value_1671_);
v_a_1757_ = lean_ctor_get(v___x_1675_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v___x_1675_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1759_ = v___x_1675_;
v_isShared_1760_ = v_isSharedCheck_1764_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_a_1757_);
lean_dec(v___x_1675_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1764_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v___x_1762_; 
if (v_isShared_1760_ == 0)
{
v___x_1762_ = v___x_1759_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_a_1757_);
v___x_1762_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
return v___x_1762_;
}
}
}
}
case 2:
{
lean_object* v_cv_1765_; lean_object* v_value_1766_; lean_object* v_all_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1830_; 
v_cv_1765_ = lean_ctor_get(v_x_1548_, 0);
v_value_1766_ = lean_ctor_get(v_x_1548_, 1);
v_all_1767_ = lean_ctor_get(v_x_1548_, 2);
v_isSharedCheck_1830_ = !lean_is_exclusive(v_x_1548_);
if (v_isSharedCheck_1830_ == 0)
{
v___x_1769_ = v_x_1548_;
v_isShared_1770_ = v_isSharedCheck_1830_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_all_1767_);
lean_inc(v_value_1766_);
lean_inc(v_cv_1765_);
lean_dec(v_x_1548_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1830_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1771_; 
v___x_1771_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1765_, v_a_1549_);
if (lean_ptr_tag(v___x_1771_) == 0)
{
lean_object* v_a_1772_; lean_object* v_fst_1773_; lean_object* v_snd_1774_; lean_object* v_fst_1776_; lean_object* v_snd_1777_; lean_object* v_exprs_1806_; lean_object* v___x_1807_; uint8_t v___x_1808_; 
v_a_1772_ = lean_ctor_get(v___x_1771_, 0);
lean_inc(v_a_1772_);
lean_dec_ref_known(v___x_1771_, 1);
v_fst_1773_ = lean_ctor_get(v_a_1772_, 0);
lean_inc(v_fst_1773_);
v_snd_1774_ = lean_ctor_get(v_a_1772_, 1);
lean_inc(v_snd_1774_);
lean_dec(v_a_1772_);
v_exprs_1806_ = lean_ctor_get(v_snd_1774_, 2);
v___x_1807_ = lean_array_get_size(v_exprs_1806_);
v___x_1808_ = lean_nat_dec_lt(v_value_1766_, v___x_1807_);
if (v___x_1808_ == 0)
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v_a_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1820_; 
lean_dec(v_fst_1773_);
lean_del_object(v___x_1769_);
lean_dec(v_all_1767_);
v___x_1809_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1810_ = l_Nat_reprFast(v_value_1766_);
lean_dec(v_value_1766_);
v___x_1811_ = lean_string_append(v___x_1809_, v___x_1810_);
lean_dec_ref(v___x_1810_);
v___x_1812_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1811_, v_snd_1774_);
lean_dec(v_snd_1774_);
lean_dec_ref(v___x_1811_);
v_a_1813_ = lean_ctor_get(v___x_1812_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___x_1812_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1815_ = v___x_1812_;
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_a_1813_);
lean_dec(v___x_1812_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1818_; 
if (v_isShared_1816_ == 0)
{
v___x_1818_ = v___x_1815_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v_a_1813_);
v___x_1818_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
return v___x_1818_;
}
}
}
else
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_array_fget(v_exprs_1806_, v_value_1766_);
lean_dec(v_value_1766_);
v_fst_1776_ = v___x_1821_;
v_snd_1777_ = v_snd_1774_;
goto v___jp_1775_;
}
v___jp_1775_:
{
lean_object* v___x_1778_; 
v___x_1778_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1767_, v_snd_1777_);
if (lean_ptr_tag(v___x_1778_) == 0)
{
lean_object* v_a_1779_; lean_object* v_snd_1780_; lean_object* v_fst_1781_; lean_object* v_name_1782_; lean_object* v_names_1783_; lean_object* v_levels_1784_; lean_object* v_exprs_1785_; lean_object* v_constMap_1786_; lean_object* v_constOrder_1787_; lean_object* v_lineNo_1788_; lean_object* v___x_1790_; 
v_a_1779_ = lean_ctor_get(v___x_1778_, 0);
lean_inc(v_a_1779_);
lean_dec_ref_known(v___x_1778_, 1);
v_snd_1780_ = lean_ctor_get(v_a_1779_, 1);
lean_inc(v_snd_1780_);
v_fst_1781_ = lean_ctor_get(v_a_1779_, 0);
lean_inc(v_fst_1781_);
lean_dec(v_a_1779_);
v_name_1782_ = lean_ctor_get(v_fst_1773_, 0);
lean_inc(v_name_1782_);
v_names_1783_ = lean_ctor_get(v_snd_1780_, 0);
v_levels_1784_ = lean_ctor_get(v_snd_1780_, 1);
v_exprs_1785_ = lean_ctor_get(v_snd_1780_, 2);
v_constMap_1786_ = lean_ctor_get(v_snd_1780_, 3);
v_constOrder_1787_ = lean_ctor_get(v_snd_1780_, 4);
v_lineNo_1788_ = lean_ctor_get(v_snd_1780_, 5);
if (v_isShared_1770_ == 0)
{
lean_ctor_set_tag(v___x_1769_, 0);
lean_ctor_set(v___x_1769_, 2, v_fst_1781_);
lean_ctor_set(v___x_1769_, 1, v_fst_1776_);
lean_ctor_set(v___x_1769_, 0, v_fst_1773_);
v___x_1790_ = v___x_1769_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v_fst_1773_);
lean_ctor_set(v_reuseFailAlloc_1797_, 1, v_fst_1776_);
lean_ctor_set(v_reuseFailAlloc_1797_, 2, v_fst_1781_);
v___x_1790_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
lean_object* v___x_1791_; uint8_t v___x_1792_; 
v___x_1791_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
v___x_1792_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1786_, v_name_1782_);
if (v___x_1792_ == 0)
{
lean_inc(v_lineNo_1788_);
lean_inc_ref(v_constOrder_1787_);
lean_inc_ref(v_constMap_1786_);
lean_inc_ref(v_exprs_1785_);
lean_inc_ref(v_levels_1784_);
lean_inc_ref(v_names_1783_);
lean_dec(v_snd_1780_);
v___y_1567_ = v_name_1782_;
v___y_1568_ = v___x_1791_;
v_names_1569_ = v_names_1783_;
v_levels_1570_ = v_levels_1784_;
v_exprs_1571_ = v_exprs_1785_;
v_constMap_1572_ = v_constMap_1786_;
v_constOrder_1573_ = v_constOrder_1787_;
v_lineNo_1574_ = v_lineNo_1788_;
goto v___jp_1566_;
}
else
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
lean_dec_ref_known(v___x_1791_, 1);
v___x_1793_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1794_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1782_, v___x_1792_);
v___x_1795_ = lean_string_append(v___x_1793_, v___x_1794_);
lean_dec_ref(v___x_1794_);
v___x_1796_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1795_, v_snd_1780_);
lean_dec(v_snd_1780_);
lean_dec_ref(v___x_1795_);
return v___x_1796_;
}
}
}
else
{
lean_object* v_a_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1805_; 
lean_dec_ref(v_fst_1776_);
lean_dec(v_fst_1773_);
lean_del_object(v___x_1769_);
v_a_1798_ = lean_ctor_get(v___x_1778_, 0);
v_isSharedCheck_1805_ = !lean_is_exclusive(v___x_1778_);
if (v_isSharedCheck_1805_ == 0)
{
v___x_1800_ = v___x_1778_;
v_isShared_1801_ = v_isSharedCheck_1805_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_a_1798_);
lean_dec(v___x_1778_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1805_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1803_; 
if (v_isShared_1801_ == 0)
{
v___x_1803_ = v___x_1800_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v_a_1798_);
v___x_1803_ = v_reuseFailAlloc_1804_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
return v___x_1803_;
}
}
}
}
}
else
{
lean_object* v_a_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1829_; 
lean_del_object(v___x_1769_);
lean_dec(v_all_1767_);
lean_dec(v_value_1766_);
v_a_1822_ = lean_ctor_get(v___x_1771_, 0);
v_isSharedCheck_1829_ = !lean_is_exclusive(v___x_1771_);
if (v_isSharedCheck_1829_ == 0)
{
v___x_1824_ = v___x_1771_;
v_isShared_1825_ = v_isSharedCheck_1829_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_a_1822_);
lean_dec(v___x_1771_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1829_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v___x_1827_; 
if (v_isShared_1825_ == 0)
{
v___x_1827_ = v___x_1824_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v_a_1822_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
}
}
}
}
}
case 3:
{
lean_object* v_cv_1831_; lean_object* v_value_1832_; uint8_t v_isUnsafe_1833_; lean_object* v_all_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1897_; 
v_cv_1831_ = lean_ctor_get(v_x_1548_, 0);
v_value_1832_ = lean_ctor_get(v_x_1548_, 1);
v_isUnsafe_1833_ = lean_ctor_get_uint8(v_x_1548_, sizeof(void*)*3);
v_all_1834_ = lean_ctor_get(v_x_1548_, 2);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_x_1548_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1836_ = v_x_1548_;
v_isShared_1837_ = v_isSharedCheck_1897_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_all_1834_);
lean_inc(v_value_1832_);
lean_inc(v_cv_1831_);
lean_dec(v_x_1548_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1897_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; 
v___x_1838_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1831_, v_a_1549_);
if (lean_ptr_tag(v___x_1838_) == 0)
{
lean_object* v_a_1839_; lean_object* v_fst_1840_; lean_object* v_snd_1841_; lean_object* v_fst_1843_; lean_object* v_snd_1844_; lean_object* v_exprs_1873_; lean_object* v___x_1874_; uint8_t v___x_1875_; 
v_a_1839_ = lean_ctor_get(v___x_1838_, 0);
lean_inc(v_a_1839_);
lean_dec_ref_known(v___x_1838_, 1);
v_fst_1840_ = lean_ctor_get(v_a_1839_, 0);
lean_inc(v_fst_1840_);
v_snd_1841_ = lean_ctor_get(v_a_1839_, 1);
lean_inc(v_snd_1841_);
lean_dec(v_a_1839_);
v_exprs_1873_ = lean_ctor_get(v_snd_1841_, 2);
v___x_1874_ = lean_array_get_size(v_exprs_1873_);
v___x_1875_ = lean_nat_dec_lt(v_value_1832_, v___x_1874_);
if (v___x_1875_ == 0)
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v_a_1880_; lean_object* v___x_1882_; uint8_t v_isShared_1883_; uint8_t v_isSharedCheck_1887_; 
lean_dec(v_fst_1840_);
lean_del_object(v___x_1836_);
lean_dec(v_all_1834_);
v___x_1876_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1877_ = l_Nat_reprFast(v_value_1832_);
lean_dec(v_value_1832_);
v___x_1878_ = lean_string_append(v___x_1876_, v___x_1877_);
lean_dec_ref(v___x_1877_);
v___x_1879_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1878_, v_snd_1841_);
lean_dec(v_snd_1841_);
lean_dec_ref(v___x_1878_);
v_a_1880_ = lean_ctor_get(v___x_1879_, 0);
v_isSharedCheck_1887_ = !lean_is_exclusive(v___x_1879_);
if (v_isSharedCheck_1887_ == 0)
{
v___x_1882_ = v___x_1879_;
v_isShared_1883_ = v_isSharedCheck_1887_;
goto v_resetjp_1881_;
}
else
{
lean_inc(v_a_1880_);
lean_dec(v___x_1879_);
v___x_1882_ = lean_box(0);
v_isShared_1883_ = v_isSharedCheck_1887_;
goto v_resetjp_1881_;
}
v_resetjp_1881_:
{
lean_object* v___x_1885_; 
if (v_isShared_1883_ == 0)
{
v___x_1885_ = v___x_1882_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1886_; 
v_reuseFailAlloc_1886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1886_, 0, v_a_1880_);
v___x_1885_ = v_reuseFailAlloc_1886_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
return v___x_1885_;
}
}
}
else
{
lean_object* v___x_1888_; 
v___x_1888_ = lean_array_fget(v_exprs_1873_, v_value_1832_);
lean_dec(v_value_1832_);
v_fst_1843_ = v___x_1888_;
v_snd_1844_ = v_snd_1841_;
goto v___jp_1842_;
}
v___jp_1842_:
{
lean_object* v___x_1845_; 
v___x_1845_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1834_, v_snd_1844_);
if (lean_ptr_tag(v___x_1845_) == 0)
{
lean_object* v_a_1846_; lean_object* v_snd_1847_; lean_object* v_fst_1848_; lean_object* v_name_1849_; lean_object* v_names_1850_; lean_object* v_levels_1851_; lean_object* v_exprs_1852_; lean_object* v_constMap_1853_; lean_object* v_constOrder_1854_; lean_object* v_lineNo_1855_; lean_object* v___x_1857_; 
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
v_snd_1847_ = lean_ctor_get(v_a_1846_, 1);
lean_inc(v_snd_1847_);
v_fst_1848_ = lean_ctor_get(v_a_1846_, 0);
lean_inc(v_fst_1848_);
lean_dec(v_a_1846_);
v_name_1849_ = lean_ctor_get(v_fst_1840_, 0);
lean_inc(v_name_1849_);
v_names_1850_ = lean_ctor_get(v_snd_1847_, 0);
v_levels_1851_ = lean_ctor_get(v_snd_1847_, 1);
v_exprs_1852_ = lean_ctor_get(v_snd_1847_, 2);
v_constMap_1853_ = lean_ctor_get(v_snd_1847_, 3);
v_constOrder_1854_ = lean_ctor_get(v_snd_1847_, 4);
v_lineNo_1855_ = lean_ctor_get(v_snd_1847_, 5);
if (v_isShared_1837_ == 0)
{
lean_ctor_set_tag(v___x_1836_, 0);
lean_ctor_set(v___x_1836_, 2, v_fst_1848_);
lean_ctor_set(v___x_1836_, 1, v_fst_1843_);
lean_ctor_set(v___x_1836_, 0, v_fst_1840_);
v___x_1857_ = v___x_1836_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v_fst_1840_);
lean_ctor_set(v_reuseFailAlloc_1864_, 1, v_fst_1843_);
lean_ctor_set(v_reuseFailAlloc_1864_, 2, v_fst_1848_);
lean_ctor_set_uint8(v_reuseFailAlloc_1864_, sizeof(void*)*3, v_isUnsafe_1833_);
v___x_1857_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
lean_object* v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1857_);
v___x_1859_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1853_, v_name_1849_);
if (v___x_1859_ == 0)
{
lean_inc(v_lineNo_1855_);
lean_inc_ref(v_constOrder_1854_);
lean_inc_ref(v_constMap_1853_);
lean_inc_ref(v_exprs_1852_);
lean_inc_ref(v_levels_1851_);
lean_inc_ref(v_names_1850_);
lean_dec(v_snd_1847_);
v___y_1597_ = v___x_1858_;
v___y_1598_ = v_name_1849_;
v_names_1599_ = v_names_1850_;
v_levels_1600_ = v_levels_1851_;
v_exprs_1601_ = v_exprs_1852_;
v_constMap_1602_ = v_constMap_1853_;
v_constOrder_1603_ = v_constOrder_1854_;
v_lineNo_1604_ = v_lineNo_1855_;
goto v___jp_1596_;
}
else
{
lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; 
lean_dec_ref_known(v___x_1858_, 1);
v___x_1860_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1861_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1849_, v___x_1859_);
v___x_1862_ = lean_string_append(v___x_1860_, v___x_1861_);
lean_dec_ref(v___x_1861_);
v___x_1863_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1862_, v_snd_1847_);
lean_dec(v_snd_1847_);
lean_dec_ref(v___x_1862_);
return v___x_1863_;
}
}
}
else
{
lean_object* v_a_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1872_; 
lean_dec_ref(v_fst_1843_);
lean_dec(v_fst_1840_);
lean_del_object(v___x_1836_);
v_a_1865_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1872_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1867_ = v___x_1845_;
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_a_1865_);
lean_dec(v___x_1845_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1870_; 
if (v_isShared_1868_ == 0)
{
v___x_1870_ = v___x_1867_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_a_1865_);
v___x_1870_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
return v___x_1870_;
}
}
}
}
}
else
{
lean_object* v_a_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1896_; 
lean_del_object(v___x_1836_);
lean_dec(v_all_1834_);
lean_dec(v_value_1832_);
v_a_1889_ = lean_ctor_get(v___x_1838_, 0);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___x_1838_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1891_ = v___x_1838_;
v_isShared_1892_ = v_isSharedCheck_1896_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_a_1889_);
lean_dec(v___x_1838_);
v___x_1891_ = lean_box(0);
v_isShared_1892_ = v_isSharedCheck_1896_;
goto v_resetjp_1890_;
}
v_resetjp_1890_:
{
lean_object* v___x_1894_; 
if (v_isShared_1892_ == 0)
{
v___x_1894_ = v___x_1891_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v_a_1889_);
v___x_1894_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
return v___x_1894_;
}
}
}
}
}
case 4:
{
lean_object* v_cv_1898_; lean_object* v_kind_1899_; lean_object* v___x_1900_; 
v_cv_1898_ = lean_ctor_get(v_x_1548_, 0);
lean_inc_ref(v_cv_1898_);
v_kind_1899_ = lean_ctor_get(v_x_1548_, 1);
lean_inc_ref(v_kind_1899_);
lean_dec_ref_known(v_x_1548_, 2);
v___x_1900_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1898_, v_a_1549_);
if (lean_ptr_tag(v___x_1900_) == 0)
{
lean_object* v_a_1901_; lean_object* v_fst_1902_; lean_object* v_snd_1903_; uint8_t v_kind_1905_; lean_object* v___y_1906_; lean_object* v___x_1921_; uint8_t v___x_1922_; 
v_a_1901_ = lean_ctor_get(v___x_1900_, 0);
lean_inc(v_a_1901_);
lean_dec_ref_known(v___x_1900_, 1);
v_fst_1902_ = lean_ctor_get(v_a_1901_, 0);
lean_inc(v_fst_1902_);
v_snd_1903_ = lean_ctor_get(v_a_1901_, 1);
lean_inc(v_snd_1903_);
lean_dec(v_a_1901_);
v___x_1921_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__4));
v___x_1922_ = lean_string_dec_eq(v_kind_1899_, v___x_1921_);
if (v___x_1922_ == 0)
{
lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1923_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__5));
v___x_1924_ = lean_string_dec_eq(v_kind_1899_, v___x_1923_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; uint8_t v___x_1926_; 
v___x_1925_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__6));
v___x_1926_ = lean_string_dec_eq(v_kind_1899_, v___x_1925_);
if (v___x_1926_ == 0)
{
lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1927_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__7));
v___x_1928_ = lean_string_dec_eq(v_kind_1899_, v___x_1927_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
lean_dec(v_fst_1902_);
v___x_1929_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__8));
v___x_1930_ = lean_string_append(v___x_1929_, v_kind_1899_);
lean_dec_ref(v_kind_1899_);
v___x_1931_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1930_, v_snd_1903_);
lean_dec(v_snd_1903_);
lean_dec_ref(v___x_1930_);
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1934_ = v___x_1931_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_a_1932_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
}
else
{
uint8_t v___x_1940_; 
lean_dec_ref(v_kind_1899_);
v___x_1940_ = 3;
v_kind_1905_ = v___x_1940_;
v___y_1906_ = v_snd_1903_;
goto v___jp_1904_;
}
}
else
{
uint8_t v___x_1941_; 
lean_dec_ref(v_kind_1899_);
v___x_1941_ = 2;
v_kind_1905_ = v___x_1941_;
v___y_1906_ = v_snd_1903_;
goto v___jp_1904_;
}
}
else
{
uint8_t v___x_1942_; 
lean_dec_ref(v_kind_1899_);
v___x_1942_ = 1;
v_kind_1905_ = v___x_1942_;
v___y_1906_ = v_snd_1903_;
goto v___jp_1904_;
}
}
else
{
uint8_t v___x_1943_; 
lean_dec_ref(v_kind_1899_);
v___x_1943_ = 0;
v_kind_1905_ = v___x_1943_;
v___y_1906_ = v_snd_1903_;
goto v___jp_1904_;
}
v___jp_1904_:
{
lean_object* v_name_1907_; lean_object* v_names_1908_; lean_object* v_levels_1909_; lean_object* v_exprs_1910_; lean_object* v_constMap_1911_; lean_object* v_constOrder_1912_; lean_object* v_lineNo_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; uint8_t v___x_1916_; 
v_name_1907_ = lean_ctor_get(v_fst_1902_, 0);
lean_inc(v_name_1907_);
v_names_1908_ = lean_ctor_get(v___y_1906_, 0);
v_levels_1909_ = lean_ctor_get(v___y_1906_, 1);
v_exprs_1910_ = lean_ctor_get(v___y_1906_, 2);
v_constMap_1911_ = lean_ctor_get(v___y_1906_, 3);
v_constOrder_1912_ = lean_ctor_get(v___y_1906_, 4);
v_lineNo_1913_ = lean_ctor_get(v___y_1906_, 5);
v___x_1914_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1914_, 0, v_fst_1902_);
lean_ctor_set_uint8(v___x_1914_, sizeof(void*)*1, v_kind_1905_);
v___x_1915_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1914_);
v___x_1916_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1911_, v_name_1907_);
if (v___x_1916_ == 0)
{
lean_inc(v_lineNo_1913_);
lean_inc_ref(v_constOrder_1912_);
lean_inc_ref(v_constMap_1911_);
lean_inc_ref(v_exprs_1910_);
lean_inc_ref(v_levels_1909_);
lean_inc_ref(v_names_1908_);
lean_dec_ref(v___y_1906_);
v___y_1552_ = v_name_1907_;
v___y_1553_ = v___x_1915_;
v_names_1554_ = v_names_1908_;
v_levels_1555_ = v_levels_1909_;
v_exprs_1556_ = v_exprs_1910_;
v_constMap_1557_ = v_constMap_1911_;
v_constOrder_1558_ = v_constOrder_1912_;
v_lineNo_1559_ = v_lineNo_1913_;
goto v___jp_1551_;
}
else
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
lean_dec_ref_known(v___x_1915_, 1);
v___x_1917_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1918_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1907_, v___x_1916_);
v___x_1919_ = lean_string_append(v___x_1917_, v___x_1918_);
lean_dec_ref(v___x_1918_);
v___x_1920_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1919_, v___y_1906_);
lean_dec_ref(v___y_1906_);
lean_dec_ref(v___x_1919_);
return v___x_1920_;
}
}
}
else
{
lean_object* v_a_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1951_; 
lean_dec_ref(v_kind_1899_);
v_a_1944_ = lean_ctor_get(v___x_1900_, 0);
v_isSharedCheck_1951_ = !lean_is_exclusive(v___x_1900_);
if (v_isSharedCheck_1951_ == 0)
{
v___x_1946_ = v___x_1900_;
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_a_1944_);
lean_dec(v___x_1900_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v___x_1949_; 
if (v_isShared_1947_ == 0)
{
v___x_1949_ = v___x_1946_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_a_1944_);
v___x_1949_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
return v___x_1949_;
}
}
}
}
case 5:
{
lean_object* v_types_1952_; lean_object* v_ctors_1953_; lean_object* v_recs_1954_; lean_object* v___x_1955_; 
v_types_1952_ = lean_ctor_get(v_x_1548_, 0);
lean_inc(v_types_1952_);
v_ctors_1953_ = lean_ctor_get(v_x_1548_, 1);
lean_inc(v_ctors_1953_);
v_recs_1954_ = lean_ctor_get(v_x_1548_, 2);
lean_inc(v_recs_1954_);
lean_dec_ref_known(v_x_1548_, 3);
v___x_1955_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_types_1952_, v_a_1549_);
if (lean_ptr_tag(v___x_1955_) == 0)
{
lean_object* v_a_1956_; lean_object* v_snd_1957_; lean_object* v___x_1958_; 
v_a_1956_ = lean_ctor_get(v___x_1955_, 0);
lean_inc(v_a_1956_);
lean_dec_ref_known(v___x_1955_, 1);
v_snd_1957_ = lean_ctor_get(v_a_1956_, 1);
lean_inc(v_snd_1957_);
lean_dec(v_a_1956_);
v___x_1958_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_ctors_1953_, v_snd_1957_);
if (lean_ptr_tag(v___x_1958_) == 0)
{
lean_object* v_a_1959_; lean_object* v_snd_1960_; lean_object* v___x_1961_; 
v_a_1959_ = lean_ctor_get(v___x_1958_, 0);
lean_inc(v_a_1959_);
lean_dec_ref_known(v___x_1958_, 1);
v_snd_1960_ = lean_ctor_get(v_a_1959_, 1);
lean_inc(v_snd_1960_);
lean_dec(v_a_1959_);
v___x_1961_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_recs_1954_, v_snd_1960_);
return v___x_1961_;
}
else
{
lean_dec(v_recs_1954_);
return v___x_1958_;
}
}
else
{
lean_dec(v_recs_1954_);
lean_dec(v_ctors_1953_);
return v___x_1955_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1551_:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1560_ = lean_box(0);
lean_inc(v___y_1552_);
v___x_1561_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1557_, v___y_1552_, v___y_1553_);
v___x_1562_ = lean_array_push(v_constOrder_1558_, v___y_1552_);
v___x_1563_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1563_, 0, v_names_1554_);
lean_ctor_set(v___x_1563_, 1, v_levels_1555_);
lean_ctor_set(v___x_1563_, 2, v_exprs_1556_);
lean_ctor_set(v___x_1563_, 3, v___x_1561_);
lean_ctor_set(v___x_1563_, 4, v___x_1562_);
lean_ctor_set(v___x_1563_, 5, v_lineNo_1559_);
v___x_1564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1560_);
lean_ctor_set(v___x_1564_, 1, v___x_1563_);
v___x_1565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1564_);
return v___x_1565_;
}
v___jp_1566_:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1575_ = lean_box(0);
lean_inc(v___y_1567_);
v___x_1576_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1572_, v___y_1567_, v___y_1568_);
v___x_1577_ = lean_array_push(v_constOrder_1573_, v___y_1567_);
v___x_1578_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1578_, 0, v_names_1569_);
lean_ctor_set(v___x_1578_, 1, v_levels_1570_);
lean_ctor_set(v___x_1578_, 2, v_exprs_1571_);
lean_ctor_set(v___x_1578_, 3, v___x_1576_);
lean_ctor_set(v___x_1578_, 4, v___x_1577_);
lean_ctor_set(v___x_1578_, 5, v_lineNo_1574_);
v___x_1579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1575_);
lean_ctor_set(v___x_1579_, 1, v___x_1578_);
v___x_1580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1579_);
return v___x_1580_;
}
v___jp_1581_:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1590_ = lean_box(0);
lean_inc(v___y_1582_);
v___x_1591_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1587_, v___y_1582_, v___y_1583_);
v___x_1592_ = lean_array_push(v_constOrder_1588_, v___y_1582_);
v___x_1593_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1593_, 0, v_names_1584_);
lean_ctor_set(v___x_1593_, 1, v_levels_1585_);
lean_ctor_set(v___x_1593_, 2, v_exprs_1586_);
lean_ctor_set(v___x_1593_, 3, v___x_1591_);
lean_ctor_set(v___x_1593_, 4, v___x_1592_);
lean_ctor_set(v___x_1593_, 5, v_lineNo_1589_);
v___x_1594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1590_);
lean_ctor_set(v___x_1594_, 1, v___x_1593_);
v___x_1595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1594_);
return v___x_1595_;
}
v___jp_1596_:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1605_ = lean_box(0);
lean_inc(v___y_1598_);
v___x_1606_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1602_, v___y_1598_, v___y_1597_);
v___x_1607_ = lean_array_push(v_constOrder_1603_, v___y_1598_);
v___x_1608_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1608_, 0, v_names_1599_);
lean_ctor_set(v___x_1608_, 1, v_levels_1600_);
lean_ctor_set(v___x_1608_, 2, v_exprs_1601_);
lean_ctor_set(v___x_1608_, 3, v___x_1606_);
lean_ctor_set(v___x_1608_, 4, v___x_1607_);
lean_ctor_set(v___x_1608_, 5, v_lineNo_1604_);
v___x_1609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1605_);
lean_ctor_set(v___x_1609_, 1, v___x_1608_);
v___x_1610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1609_);
return v___x_1610_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___boxed(lean_object* v_x_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_){
_start:
{
lean_object* v_res_1965_; 
v_res_1965_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_x_1962_, v_a_1963_);
return v_res_1965_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(lean_object* v_r_1968_, lean_object* v_a_1969_){
_start:
{
lean_object* v___y_1972_; lean_object* v_names_1973_; lean_object* v_levels_1974_; lean_object* v_exprs_1975_; lean_object* v_constMap_1976_; lean_object* v_constOrder_1977_; lean_object* v_lineNo_1978_; lean_object* v___y_1985_; lean_object* v_names_1986_; lean_object* v_levels_1987_; lean_object* v_exprs_1988_; lean_object* v_constMap_1989_; lean_object* v_constOrder_1990_; lean_object* v_lineNo_1991_; lean_object* v___y_1998_; lean_object* v_names_1999_; lean_object* v_levels_2000_; lean_object* v_exprs_2001_; lean_object* v_constMap_2002_; lean_object* v_constOrder_2003_; lean_object* v_lineNo_2004_; lean_object* v___y_2011_; lean_object* v_names_2107_; lean_object* v_levels_2108_; lean_object* v_exprs_2109_; lean_object* v_constMap_2110_; lean_object* v_constOrder_2111_; lean_object* v_lineNo_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2129_; 
v_names_2107_ = lean_ctor_get(v_a_1969_, 0);
v_levels_2108_ = lean_ctor_get(v_a_1969_, 1);
v_exprs_2109_ = lean_ctor_get(v_a_1969_, 2);
v_constMap_2110_ = lean_ctor_get(v_a_1969_, 3);
v_constOrder_2111_ = lean_ctor_get(v_a_1969_, 4);
v_lineNo_2112_ = lean_ctor_get(v_a_1969_, 5);
v_isSharedCheck_2129_ = !lean_is_exclusive(v_a_1969_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_2114_ = v_a_1969_;
v_isShared_2115_ = v_isSharedCheck_2129_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_lineNo_2112_);
lean_inc(v_constOrder_2111_);
lean_inc(v_constMap_2110_);
lean_inc(v_exprs_2109_);
lean_inc(v_levels_2108_);
lean_inc(v_names_2107_);
lean_dec(v_a_1969_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2129_;
goto v_resetjp_2113_;
}
v___jp_1971_:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1979_ = lean_box(0);
v___x_1980_ = lean_array_push(v_names_1973_, v___y_1972_);
v___x_1981_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1980_);
lean_ctor_set(v___x_1981_, 1, v_levels_1974_);
lean_ctor_set(v___x_1981_, 2, v_exprs_1975_);
lean_ctor_set(v___x_1981_, 3, v_constMap_1976_);
lean_ctor_set(v___x_1981_, 4, v_constOrder_1977_);
lean_ctor_set(v___x_1981_, 5, v_lineNo_1978_);
v___x_1982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1979_);
lean_ctor_set(v___x_1982_, 1, v___x_1981_);
v___x_1983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
return v___x_1983_;
}
v___jp_1984_:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v___x_1992_ = lean_box(0);
v___x_1993_ = lean_array_push(v_levels_1987_, v___y_1985_);
v___x_1994_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1994_, 0, v_names_1986_);
lean_ctor_set(v___x_1994_, 1, v___x_1993_);
lean_ctor_set(v___x_1994_, 2, v_exprs_1988_);
lean_ctor_set(v___x_1994_, 3, v_constMap_1989_);
lean_ctor_set(v___x_1994_, 4, v_constOrder_1990_);
lean_ctor_set(v___x_1994_, 5, v_lineNo_1991_);
v___x_1995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1992_);
lean_ctor_set(v___x_1995_, 1, v___x_1994_);
v___x_1996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1996_, 0, v___x_1995_);
return v___x_1996_;
}
v___jp_1997_:
{
lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; 
v___x_2005_ = lean_box(0);
v___x_2006_ = lean_array_push(v_exprs_2001_, v___y_1998_);
v___x_2007_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2007_, 0, v_names_1999_);
lean_ctor_set(v___x_2007_, 1, v_levels_2000_);
lean_ctor_set(v___x_2007_, 2, v___x_2006_);
lean_ctor_set(v___x_2007_, 3, v_constMap_2002_);
lean_ctor_set(v___x_2007_, 4, v_constOrder_2003_);
lean_ctor_set(v___x_2007_, 5, v_lineNo_2004_);
v___x_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2008_, 0, v___x_2005_);
lean_ctor_set(v___x_2008_, 1, v___x_2007_);
v___x_2009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2009_, 0, v___x_2008_);
return v___x_2009_;
}
v___jp_2010_:
{
switch(lean_obj_tag(v_r_1968_))
{
case 0:
{
lean_object* v_i_2012_; lean_object* v_r_2013_; lean_object* v___x_2014_; 
v_i_2012_ = lean_ctor_get(v_r_1968_, 0);
lean_inc(v_i_2012_);
v_r_2013_ = lean_ctor_get(v_r_1968_, 1);
lean_inc_ref(v_r_2013_);
lean_dec_ref_known(v_r_1968_, 2);
v___x_2014_ = l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(v_r_2013_, v___y_2011_);
if (lean_ptr_tag(v___x_2014_) == 0)
{
lean_object* v_a_2015_; lean_object* v_snd_2016_; lean_object* v_fst_2017_; lean_object* v_names_2018_; lean_object* v_levels_2019_; lean_object* v_exprs_2020_; lean_object* v_constMap_2021_; lean_object* v_constOrder_2022_; lean_object* v_lineNo_2023_; lean_object* v___x_2024_; uint8_t v___x_2025_; 
v_a_2015_ = lean_ctor_get(v___x_2014_, 0);
lean_inc(v_a_2015_);
lean_dec_ref_known(v___x_2014_, 1);
v_snd_2016_ = lean_ctor_get(v_a_2015_, 1);
lean_inc(v_snd_2016_);
v_fst_2017_ = lean_ctor_get(v_a_2015_, 0);
lean_inc(v_fst_2017_);
lean_dec(v_a_2015_);
v_names_2018_ = lean_ctor_get(v_snd_2016_, 0);
v_levels_2019_ = lean_ctor_get(v_snd_2016_, 1);
v_exprs_2020_ = lean_ctor_get(v_snd_2016_, 2);
v_constMap_2021_ = lean_ctor_get(v_snd_2016_, 3);
v_constOrder_2022_ = lean_ctor_get(v_snd_2016_, 4);
v_lineNo_2023_ = lean_ctor_get(v_snd_2016_, 5);
v___x_2024_ = lean_array_get_size(v_names_2018_);
v___x_2025_ = lean_nat_dec_eq(v_i_2012_, v___x_2024_);
if (v___x_2025_ == 0)
{
lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
lean_dec(v_fst_2017_);
v___x_2026_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_2027_ = l_Nat_reprFast(v_i_2012_);
lean_dec(v_i_2012_);
v___x_2028_ = lean_string_append(v___x_2026_, v___x_2027_);
lean_dec_ref(v___x_2027_);
v___x_2029_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2030_ = lean_string_append(v___x_2028_, v___x_2029_);
v___x_2031_ = l_Nat_reprFast(v___x_2024_);
v___x_2032_ = lean_string_append(v___x_2030_, v___x_2031_);
lean_dec_ref(v___x_2031_);
v___x_2033_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2032_, v_snd_2016_);
lean_dec(v_snd_2016_);
lean_dec_ref(v___x_2032_);
return v___x_2033_;
}
else
{
lean_inc(v_lineNo_2023_);
lean_inc_ref(v_constOrder_2022_);
lean_inc_ref(v_constMap_2021_);
lean_inc_ref(v_exprs_2020_);
lean_inc_ref(v_levels_2019_);
lean_inc_ref(v_names_2018_);
lean_dec(v_snd_2016_);
lean_dec(v_i_2012_);
v___y_1972_ = v_fst_2017_;
v_names_1973_ = v_names_2018_;
v_levels_1974_ = v_levels_2019_;
v_exprs_1975_ = v_exprs_2020_;
v_constMap_1976_ = v_constMap_2021_;
v_constOrder_1977_ = v_constOrder_2022_;
v_lineNo_1978_ = v_lineNo_2023_;
goto v___jp_1971_;
}
}
else
{
lean_object* v_a_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2041_; 
lean_dec(v_i_2012_);
v_a_2034_ = lean_ctor_get(v___x_2014_, 0);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_2014_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2036_ = v___x_2014_;
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_a_2034_);
lean_dec(v___x_2014_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2039_; 
if (v_isShared_2037_ == 0)
{
v___x_2039_ = v___x_2036_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_a_2034_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
}
case 1:
{
lean_object* v_i_2042_; lean_object* v_r_2043_; lean_object* v___x_2044_; 
v_i_2042_ = lean_ctor_get(v_r_1968_, 0);
lean_inc(v_i_2042_);
v_r_2043_ = lean_ctor_get(v_r_1968_, 1);
lean_inc_ref(v_r_2043_);
lean_dec_ref_known(v_r_1968_, 2);
v___x_2044_ = l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(v_r_2043_, v___y_2011_);
lean_dec_ref(v_r_2043_);
if (lean_ptr_tag(v___x_2044_) == 0)
{
lean_object* v_a_2045_; lean_object* v_snd_2046_; lean_object* v_fst_2047_; lean_object* v_names_2048_; lean_object* v_levels_2049_; lean_object* v_exprs_2050_; lean_object* v_constMap_2051_; lean_object* v_constOrder_2052_; lean_object* v_lineNo_2053_; lean_object* v___x_2054_; uint8_t v___x_2055_; 
v_a_2045_ = lean_ctor_get(v___x_2044_, 0);
lean_inc(v_a_2045_);
lean_dec_ref_known(v___x_2044_, 1);
v_snd_2046_ = lean_ctor_get(v_a_2045_, 1);
lean_inc(v_snd_2046_);
v_fst_2047_ = lean_ctor_get(v_a_2045_, 0);
lean_inc(v_fst_2047_);
lean_dec(v_a_2045_);
v_names_2048_ = lean_ctor_get(v_snd_2046_, 0);
v_levels_2049_ = lean_ctor_get(v_snd_2046_, 1);
v_exprs_2050_ = lean_ctor_get(v_snd_2046_, 2);
v_constMap_2051_ = lean_ctor_get(v_snd_2046_, 3);
v_constOrder_2052_ = lean_ctor_get(v_snd_2046_, 4);
v_lineNo_2053_ = lean_ctor_get(v_snd_2046_, 5);
v___x_2054_ = lean_array_get_size(v_levels_2049_);
v___x_2055_ = lean_nat_dec_eq(v_i_2042_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
lean_dec(v_fst_2047_);
v___x_2056_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_2057_ = l_Nat_reprFast(v_i_2042_);
lean_dec(v_i_2042_);
v___x_2058_ = lean_string_append(v___x_2056_, v___x_2057_);
lean_dec_ref(v___x_2057_);
v___x_2059_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2060_ = lean_string_append(v___x_2058_, v___x_2059_);
v___x_2061_ = l_Nat_reprFast(v___x_2054_);
v___x_2062_ = lean_string_append(v___x_2060_, v___x_2061_);
lean_dec_ref(v___x_2061_);
v___x_2063_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2062_, v_snd_2046_);
lean_dec(v_snd_2046_);
lean_dec_ref(v___x_2062_);
return v___x_2063_;
}
else
{
lean_inc(v_lineNo_2053_);
lean_inc_ref(v_constOrder_2052_);
lean_inc_ref(v_constMap_2051_);
lean_inc_ref(v_exprs_2050_);
lean_inc_ref(v_levels_2049_);
lean_inc_ref(v_names_2048_);
lean_dec(v_snd_2046_);
lean_dec(v_i_2042_);
v___y_1985_ = v_fst_2047_;
v_names_1986_ = v_names_2048_;
v_levels_1987_ = v_levels_2049_;
v_exprs_1988_ = v_exprs_2050_;
v_constMap_1989_ = v_constMap_2051_;
v_constOrder_1990_ = v_constOrder_2052_;
v_lineNo_1991_ = v_lineNo_2053_;
goto v___jp_1984_;
}
}
else
{
lean_object* v_a_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2071_; 
lean_dec(v_i_2042_);
v_a_2064_ = lean_ctor_get(v___x_2044_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2044_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2066_ = v___x_2044_;
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_a_2064_);
lean_dec(v___x_2044_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2069_; 
if (v_isShared_2067_ == 0)
{
v___x_2069_ = v___x_2066_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_a_2064_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
case 2:
{
lean_object* v_i_2072_; lean_object* v_r_2073_; lean_object* v___x_2074_; 
v_i_2072_ = lean_ctor_get(v_r_1968_, 0);
lean_inc(v_i_2072_);
v_r_2073_ = lean_ctor_get(v_r_1968_, 1);
lean_inc_ref(v_r_2073_);
lean_dec_ref_known(v_r_1968_, 2);
v___x_2074_ = l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(v_r_2073_, v___y_2011_);
if (lean_ptr_tag(v___x_2074_) == 0)
{
lean_object* v_a_2075_; lean_object* v_snd_2076_; lean_object* v_fst_2077_; lean_object* v_names_2078_; lean_object* v_levels_2079_; lean_object* v_exprs_2080_; lean_object* v_constMap_2081_; lean_object* v_constOrder_2082_; lean_object* v_lineNo_2083_; lean_object* v___x_2084_; uint8_t v___x_2085_; 
v_a_2075_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_a_2075_);
lean_dec_ref_known(v___x_2074_, 1);
v_snd_2076_ = lean_ctor_get(v_a_2075_, 1);
lean_inc(v_snd_2076_);
v_fst_2077_ = lean_ctor_get(v_a_2075_, 0);
lean_inc(v_fst_2077_);
lean_dec(v_a_2075_);
v_names_2078_ = lean_ctor_get(v_snd_2076_, 0);
v_levels_2079_ = lean_ctor_get(v_snd_2076_, 1);
v_exprs_2080_ = lean_ctor_get(v_snd_2076_, 2);
v_constMap_2081_ = lean_ctor_get(v_snd_2076_, 3);
v_constOrder_2082_ = lean_ctor_get(v_snd_2076_, 4);
v_lineNo_2083_ = lean_ctor_get(v_snd_2076_, 5);
v___x_2084_ = lean_array_get_size(v_exprs_2080_);
v___x_2085_ = lean_nat_dec_eq(v_i_2072_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
lean_dec(v_fst_2077_);
v___x_2086_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_2087_ = l_Nat_reprFast(v_i_2072_);
lean_dec(v_i_2072_);
v___x_2088_ = lean_string_append(v___x_2086_, v___x_2087_);
lean_dec_ref(v___x_2087_);
v___x_2089_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2090_ = lean_string_append(v___x_2088_, v___x_2089_);
v___x_2091_ = l_Nat_reprFast(v___x_2084_);
v___x_2092_ = lean_string_append(v___x_2090_, v___x_2091_);
lean_dec_ref(v___x_2091_);
v___x_2093_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2092_, v_snd_2076_);
lean_dec(v_snd_2076_);
lean_dec_ref(v___x_2092_);
return v___x_2093_;
}
else
{
lean_inc(v_lineNo_2083_);
lean_inc_ref(v_constOrder_2082_);
lean_inc_ref(v_constMap_2081_);
lean_inc_ref(v_exprs_2080_);
lean_inc_ref(v_levels_2079_);
lean_inc_ref(v_names_2078_);
lean_dec(v_snd_2076_);
lean_dec(v_i_2072_);
v___y_1998_ = v_fst_2077_;
v_names_1999_ = v_names_2078_;
v_levels_2000_ = v_levels_2079_;
v_exprs_2001_ = v_exprs_2080_;
v_constMap_2002_ = v_constMap_2081_;
v_constOrder_2003_ = v_constOrder_2082_;
v_lineNo_2004_ = v_lineNo_2083_;
goto v___jp_1997_;
}
}
else
{
lean_object* v_a_2094_; lean_object* v___x_2096_; uint8_t v_isShared_2097_; uint8_t v_isSharedCheck_2101_; 
lean_dec(v_i_2072_);
v_a_2094_ = lean_ctor_get(v___x_2074_, 0);
v_isSharedCheck_2101_ = !lean_is_exclusive(v___x_2074_);
if (v_isSharedCheck_2101_ == 0)
{
v___x_2096_ = v___x_2074_;
v_isShared_2097_ = v_isSharedCheck_2101_;
goto v_resetjp_2095_;
}
else
{
lean_inc(v_a_2094_);
lean_dec(v___x_2074_);
v___x_2096_ = lean_box(0);
v_isShared_2097_ = v_isSharedCheck_2101_;
goto v_resetjp_2095_;
}
v_resetjp_2095_:
{
lean_object* v___x_2099_; 
if (v_isShared_2097_ == 0)
{
v___x_2099_ = v___x_2096_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v_a_2094_);
v___x_2099_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
return v___x_2099_;
}
}
}
}
case 3:
{
lean_object* v_d_2102_; lean_object* v___x_2103_; 
v_d_2102_ = lean_ctor_get(v_r_1968_, 0);
lean_inc_ref(v_d_2102_);
lean_dec_ref_known(v_r_1968_, 1);
v___x_2103_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_d_2102_, v___y_2011_);
return v___x_2103_;
}
case 4:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2104_ = lean_box(0);
v___x_2105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2105_, 0, v___x_2104_);
lean_ctor_set(v___x_2105_, 1, v___y_2011_);
v___x_2106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
return v___x_2106_;
}
default: LEAN_UNREACHABLE();
}
}
v_resetjp_2113_:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2119_; 
v___x_2116_ = lean_unsigned_to_nat(1u);
v___x_2117_ = lean_nat_add(v_lineNo_2112_, v___x_2116_);
lean_dec(v_lineNo_2112_);
lean_inc(v___x_2117_);
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 5, v___x_2117_);
v___x_2119_ = v___x_2114_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_names_2107_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v_levels_2108_);
lean_ctor_set(v_reuseFailAlloc_2128_, 2, v_exprs_2109_);
lean_ctor_set(v_reuseFailAlloc_2128_, 3, v_constMap_2110_);
lean_ctor_set(v_reuseFailAlloc_2128_, 4, v_constOrder_2111_);
lean_ctor_set(v_reuseFailAlloc_2128_, 5, v___x_2117_);
v___x_2119_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
uint8_t v___x_2120_; 
v___x_2120_ = lean_nat_dec_eq(v___x_2117_, v___x_2116_);
lean_dec(v___x_2117_);
if (lean_obj_tag(v_r_1968_) == 4)
{
if (v___x_2120_ == 0)
{
lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2121_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0));
v___x_2122_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2121_, v___x_2119_);
lean_dec_ref(v___x_2119_);
return v___x_2122_;
}
else
{
lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; 
v___x_2123_ = lean_box(0);
v___x_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2124_, 0, v___x_2123_);
lean_ctor_set(v___x_2124_, 1, v___x_2119_);
v___x_2125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2124_);
return v___x_2125_;
}
}
else
{
if (v___x_2120_ == 0)
{
v___y_2011_ = v___x_2119_;
goto v___jp_2010_;
}
else
{
lean_object* v___x_2126_; lean_object* v___x_2127_; 
lean_dec(v_r_1968_);
v___x_2126_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1));
v___x_2127_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2126_, v___x_2119_);
lean_dec_ref(v___x_2119_);
return v___x_2127_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___boxed(lean_object* v_r_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_r_2130_, v_a_2131_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(lean_object* v_e_2134_, size_t v_lineStart_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v_names_2138_; lean_object* v_levels_2139_; lean_object* v_exprs_2140_; lean_object* v_constMap_2141_; lean_object* v_constOrder_2142_; lean_object* v_lineNo_2143_; lean_object* v___x_2145_; uint8_t v_isShared_2146_; uint8_t v_isSharedCheck_2165_; 
v_names_2138_ = lean_ctor_get(v_a_2136_, 0);
v_levels_2139_ = lean_ctor_get(v_a_2136_, 1);
v_exprs_2140_ = lean_ctor_get(v_a_2136_, 2);
v_constMap_2141_ = lean_ctor_get(v_a_2136_, 3);
v_constOrder_2142_ = lean_ctor_get(v_a_2136_, 4);
v_lineNo_2143_ = lean_ctor_get(v_a_2136_, 5);
v_isSharedCheck_2165_ = !lean_is_exclusive(v_a_2136_);
if (v_isSharedCheck_2165_ == 0)
{
v___x_2145_ = v_a_2136_;
v_isShared_2146_ = v_isSharedCheck_2165_;
goto v_resetjp_2144_;
}
else
{
lean_inc(v_lineNo_2143_);
lean_inc(v_constOrder_2142_);
lean_inc(v_constMap_2141_);
lean_inc(v_exprs_2140_);
lean_inc(v_levels_2139_);
lean_inc(v_names_2138_);
lean_dec(v_a_2136_);
v___x_2145_ = lean_box(0);
v_isShared_2146_ = v_isSharedCheck_2165_;
goto v_resetjp_2144_;
}
v_resetjp_2144_:
{
lean_object* v_offset_2147_; uint8_t v_what_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2164_; 
v_offset_2147_ = lean_ctor_get(v_e_2134_, 0);
v_what_2148_ = lean_ctor_get_uint8(v_e_2134_, sizeof(void*)*1);
v_isSharedCheck_2164_ = !lean_is_exclusive(v_e_2134_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2150_ = v_e_2134_;
v_isShared_2151_ = v_isSharedCheck_2164_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_offset_2147_);
lean_dec(v_e_2134_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2164_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2155_; 
v___x_2152_ = lean_unsigned_to_nat(1u);
v___x_2153_ = lean_nat_add(v_lineNo_2143_, v___x_2152_);
lean_dec(v_lineNo_2143_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 5, v___x_2153_);
v___x_2155_ = v___x_2145_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v_names_2138_);
lean_ctor_set(v_reuseFailAlloc_2163_, 1, v_levels_2139_);
lean_ctor_set(v_reuseFailAlloc_2163_, 2, v_exprs_2140_);
lean_ctor_set(v_reuseFailAlloc_2163_, 3, v_constMap_2141_);
lean_ctor_set(v_reuseFailAlloc_2163_, 4, v_constOrder_2142_);
lean_ctor_set(v_reuseFailAlloc_2163_, 5, v___x_2153_);
v___x_2155_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2159_; 
v___x_2156_ = lean_usize_to_nat(v_lineStart_2135_);
v___x_2157_ = lean_nat_sub(v_offset_2147_, v___x_2156_);
lean_dec(v___x_2156_);
lean_dec(v_offset_2147_);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 0, v___x_2157_);
v___x_2159_ = v___x_2150_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v___x_2157_);
lean_ctor_set_uint8(v_reuseFailAlloc_2162_, sizeof(void*)*1, v_what_2148_);
v___x_2159_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = l_LeanExport_Scan_ScanErr_render(v___x_2159_);
lean_dec_ref(v___x_2159_);
v___x_2161_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2160_, v___x_2155_);
lean_dec_ref(v___x_2155_);
lean_dec_ref(v___x_2160_);
return v___x_2161_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg___boxed(lean_object* v_e_2166_, lean_object* v_lineStart_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_){
_start:
{
size_t v_lineStart_boxed_2170_; lean_object* v_res_2171_; 
v_lineStart_boxed_2170_ = lean_unbox_usize(v_lineStart_2167_);
lean_dec(v_lineStart_2167_);
v_res_2171_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2166_, v_lineStart_boxed_2170_, v_a_2168_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(lean_object* v_00_u03b1_2172_, lean_object* v_e_2173_, size_t v_lineStart_2174_, lean_object* v_a_2175_){
_start:
{
lean_object* v___x_2177_; 
v___x_2177_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2173_, v_lineStart_2174_, v_a_2175_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___boxed(lean_object* v_00_u03b1_2178_, lean_object* v_e_2179_, lean_object* v_lineStart_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_){
_start:
{
size_t v_lineStart_boxed_2183_; lean_object* v_res_2184_; 
v_lineStart_boxed_2183_ = lean_unbox_usize(v_lineStart_2180_);
lean_dec(v_lineStart_2180_);
v_res_2184_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(v_00_u03b1_2178_, v_e_2179_, v_lineStart_boxed_2183_, v_a_2181_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed(lean_object* v_b_2185_, size_t v_i_2186_, lean_object* v_a_2187_){
_start:
{
size_t v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = lean_sarray_size(v_b_2185_);
v___x_2190_ = lean_usize_dec_lt(v_i_2186_, v___x_2189_);
if (v___x_2190_ == 0)
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2191_ = lean_box_usize(v_i_2186_);
v___x_2192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2192_, 0, v___x_2191_);
lean_ctor_set(v___x_2192_, 1, v_a_2187_);
v___x_2193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2192_);
return v___x_2193_;
}
else
{
lean_object* v___x_2194_; 
v___x_2194_ = l_LeanExport_Scan_scanLineFwd(v_b_2185_, v_i_2186_);
if (lean_ptr_tag(v___x_2194_) == 0)
{
lean_object* v_val_2195_; size_t v_pos_2196_; size_t v___x_2197_; uint8_t v___x_2198_; 
v_val_2195_ = lean_ctor_get(v___x_2194_, 0);
lean_inc(v_val_2195_);
v_pos_2196_ = lean_ctor_get_usize(v___x_2194_, 1);
lean_dec_ref_known(v___x_2194_, 1);
v___x_2197_ = ((size_t)0ULL);
v___x_2198_ = lean_usize_dec_eq(v_pos_2196_, v___x_2197_);
if (v___x_2198_ == 0)
{
lean_object* v___x_2199_; 
v___x_2199_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_2195_, v_a_2187_);
if (lean_ptr_tag(v___x_2199_) == 0)
{
lean_object* v_a_2200_; lean_object* v_snd_2201_; 
v_a_2200_ = lean_ctor_get(v___x_2199_, 0);
lean_inc(v_a_2200_);
lean_dec_ref_known(v___x_2199_, 1);
v_snd_2201_ = lean_ctor_get(v_a_2200_, 1);
lean_inc(v_snd_2201_);
lean_dec(v_a_2200_);
v_i_2186_ = v_pos_2196_;
v_a_2187_ = v_snd_2201_;
goto _start;
}
else
{
lean_object* v_a_2203_; lean_object* v___x_2205_; uint8_t v_isShared_2206_; uint8_t v_isSharedCheck_2210_; 
v_a_2203_ = lean_ctor_get(v___x_2199_, 0);
v_isSharedCheck_2210_ = !lean_is_exclusive(v___x_2199_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2205_ = v___x_2199_;
v_isShared_2206_ = v_isSharedCheck_2210_;
goto v_resetjp_2204_;
}
else
{
lean_inc(v_a_2203_);
lean_dec(v___x_2199_);
v___x_2205_ = lean_box(0);
v_isShared_2206_ = v_isSharedCheck_2210_;
goto v_resetjp_2204_;
}
v_resetjp_2204_:
{
lean_object* v___x_2208_; 
if (v_isShared_2206_ == 0)
{
v___x_2208_ = v___x_2205_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_a_2203_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
}
else
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
lean_dec(v_val_2195_);
v___x_2211_ = lean_box_usize(v_i_2186_);
v___x_2212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2211_);
lean_ctor_set(v___x_2212_, 1, v_a_2187_);
v___x_2213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
return v___x_2213_;
}
}
else
{
lean_object* v_e_2214_; lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2225_; 
v_e_2214_ = lean_ctor_get(v___x_2194_, 0);
v_isSharedCheck_2225_ = !lean_is_exclusive(v___x_2194_);
if (v_isSharedCheck_2225_ == 0)
{
v___x_2216_ = v___x_2194_;
v_isShared_2217_ = v_isSharedCheck_2225_;
goto v_resetjp_2215_;
}
else
{
lean_inc(v_e_2214_);
lean_dec(v___x_2194_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2225_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
uint8_t v___x_2218_; 
v___x_2218_ = l_LeanExport_Scan_newlineFrom(v_b_2185_, v_i_2186_);
if (v___x_2218_ == 0)
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2222_; 
lean_dec_ref(v_e_2214_);
v___x_2219_ = lean_box_usize(v_i_2186_);
v___x_2220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2220_, 0, v___x_2219_);
lean_ctor_set(v___x_2220_, 1, v_a_2187_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set_tag(v___x_2216_, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2220_);
v___x_2222_ = v___x_2216_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v___x_2220_);
v___x_2222_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
return v___x_2222_;
}
}
else
{
lean_object* v___x_2224_; 
lean_del_object(v___x_2216_);
v___x_2224_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2214_, v_i_2186_, v_a_2187_);
return v___x_2224_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed___boxed(lean_object* v_b_2226_, lean_object* v_i_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_){
_start:
{
size_t v_i_boxed_2230_; lean_object* v_res_2231_; 
v_i_boxed_2230_ = lean_unbox_usize(v_i_2227_);
lean_dec(v_i_2227_);
v_res_2231_ = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v_b_2226_, v_i_boxed_2230_, v_a_2228_);
lean_dec_ref(v_b_2226_);
return v_res_2231_;
}
}
static size_t _init_l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize(void){
_start:
{
size_t v___x_2232_; 
v___x_2232_ = ((size_t)1048576ULL);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(lean_object* v_stream_2235_, lean_object* v_carry_2236_, lean_object* v_a_2237_){
_start:
{
lean_object* v_read_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v_read_2239_ = lean_ctor_get(v_stream_2235_, 1);
v___x_2240_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1));
lean_inc_ref(v_read_2239_);
v___x_2241_ = lean_apply_2(v_read_2239_, v___x_2240_, lean_box(0));
if (lean_ptr_tag(v___x_2241_) == 0)
{
lean_object* v_a_2242_; lean_object* v___x_2244_; uint8_t v_isShared_2245_; uint8_t v_isSharedCheck_2284_; 
v_a_2242_ = lean_ctor_get(v___x_2241_, 0);
v_isSharedCheck_2284_ = !lean_is_exclusive(v___x_2241_);
if (v_isSharedCheck_2284_ == 0)
{
v___x_2244_ = v___x_2241_;
v_isShared_2245_ = v_isSharedCheck_2284_;
goto v_resetjp_2243_;
}
else
{
lean_inc(v_a_2242_);
lean_dec(v___x_2241_);
v___x_2244_ = lean_box(0);
v_isShared_2245_ = v_isSharedCheck_2284_;
goto v_resetjp_2243_;
}
v_resetjp_2243_:
{
lean_object* v___y_2247_; uint8_t v___x_2266_; 
v___x_2266_ = l_ByteArray_isEmpty(v_a_2242_);
if (v___x_2266_ == 0)
{
uint8_t v___x_2267_; 
lean_del_object(v___x_2244_);
v___x_2267_ = l_ByteArray_isEmpty(v_carry_2236_);
if (v___x_2267_ == 0)
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2268_ = lean_unsigned_to_nat(0u);
v___x_2269_ = lean_byte_array_size(v_carry_2236_);
v___x_2270_ = lean_byte_array_size(v_a_2242_);
v___x_2271_ = lean_byte_array_copy_slice(v_a_2242_, v___x_2268_, v_carry_2236_, v___x_2269_, v___x_2270_, v___x_2267_);
lean_dec(v_a_2242_);
v___y_2247_ = v___x_2271_;
goto v___jp_2246_;
}
else
{
lean_dec_ref(v_carry_2236_);
v___y_2247_ = v_a_2242_;
goto v___jp_2246_;
}
}
else
{
uint8_t v___x_2272_; 
lean_dec(v_a_2242_);
lean_dec_ref(v_stream_2235_);
v___x_2272_ = l_ByteArray_isEmpty(v_carry_2236_);
if (v___x_2272_ == 0)
{
size_t v___x_2273_; lean_object* v___x_2274_; 
lean_del_object(v___x_2244_);
v___x_2273_ = ((size_t)0ULL);
v___x_2274_ = l_LeanExport_Scan_scanLineFwd(v_carry_2236_, v___x_2273_);
lean_dec_ref(v_carry_2236_);
if (lean_ptr_tag(v___x_2274_) == 0)
{
lean_object* v_val_2275_; lean_object* v___x_2276_; 
v_val_2275_ = lean_ctor_get(v___x_2274_, 0);
lean_inc(v_val_2275_);
lean_dec_ref_known(v___x_2274_, 1);
v___x_2276_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_2275_, v_a_2237_);
return v___x_2276_;
}
else
{
lean_object* v_e_2277_; lean_object* v___x_2278_; 
v_e_2277_ = lean_ctor_get(v___x_2274_, 0);
lean_inc_ref(v_e_2277_);
lean_dec_ref_known(v___x_2274_, 1);
v___x_2278_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2277_, v___x_2273_, v_a_2237_);
return v___x_2278_;
}
}
else
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2282_; 
lean_dec_ref(v_carry_2236_);
v___x_2279_ = lean_box(0);
v___x_2280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2279_);
lean_ctor_set(v___x_2280_, 1, v_a_2237_);
if (v_isShared_2245_ == 0)
{
lean_ctor_set(v___x_2244_, 0, v___x_2280_);
v___x_2282_ = v___x_2244_;
goto v_reusejp_2281_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v___x_2280_);
v___x_2282_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2281_;
}
v_reusejp_2281_:
{
return v___x_2282_;
}
}
}
v___jp_2246_:
{
size_t v___x_2248_; lean_object* v___x_2249_; 
v___x_2248_ = ((size_t)0ULL);
v___x_2249_ = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v___y_2247_, v___x_2248_, v_a_2237_);
if (lean_ptr_tag(v___x_2249_) == 0)
{
lean_object* v_a_2250_; lean_object* v_fst_2251_; lean_object* v_snd_2252_; size_t v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v_a_2250_ = lean_ctor_get(v___x_2249_, 0);
lean_inc(v_a_2250_);
lean_dec_ref_known(v___x_2249_, 1);
v_fst_2251_ = lean_ctor_get(v_a_2250_, 0);
lean_inc(v_fst_2251_);
v_snd_2252_ = lean_ctor_get(v_a_2250_, 1);
lean_inc(v_snd_2252_);
lean_dec(v_a_2250_);
v___x_2253_ = lean_unbox_usize(v_fst_2251_);
lean_dec(v_fst_2251_);
v___x_2254_ = lean_usize_to_nat(v___x_2253_);
v___x_2255_ = lean_byte_array_size(v___y_2247_);
v___x_2256_ = l_ByteArray_extract(v___y_2247_, v___x_2254_, v___x_2255_);
lean_dec(v___x_2254_);
lean_dec_ref(v___y_2247_);
v_carry_2236_ = v___x_2256_;
v_a_2237_ = v_snd_2252_;
goto _start;
}
else
{
lean_object* v_a_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2265_; 
lean_dec_ref(v___y_2247_);
lean_dec_ref(v_stream_2235_);
v_a_2258_ = lean_ctor_get(v___x_2249_, 0);
v_isSharedCheck_2265_ = !lean_is_exclusive(v___x_2249_);
if (v_isSharedCheck_2265_ == 0)
{
v___x_2260_ = v___x_2249_;
v_isShared_2261_ = v_isSharedCheck_2265_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_a_2258_);
lean_dec(v___x_2249_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2265_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v___x_2263_; 
if (v_isShared_2261_ == 0)
{
v___x_2263_ = v___x_2260_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v_a_2258_);
v___x_2263_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
return v___x_2263_;
}
}
}
}
}
}
else
{
lean_object* v_a_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2292_; 
lean_dec_ref(v_a_2237_);
lean_dec_ref(v_carry_2236_);
lean_dec_ref(v_stream_2235_);
v_a_2285_ = lean_ctor_get(v___x_2241_, 0);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___x_2241_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2287_ = v___x_2241_;
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_a_2285_);
lean_dec(v___x_2241_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v___x_2290_; 
if (v_isShared_2288_ == 0)
{
v___x_2290_ = v___x_2287_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_a_2285_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed(lean_object* v_stream_2293_, lean_object* v_carry_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_){
_start:
{
lean_object* v_res_2297_; 
v_res_2297_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2293_, v_carry_2294_, v_a_2295_);
return v_res_2297_;
}
}
static lean_object* _init_l_LeanExport_parseStream___closed__3(void){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; 
v___x_2308_ = lean_unsigned_to_nat(0u);
v___x_2309_ = lean_obj_once(&l_LeanExport_instInhabitedExportedEnv_default___closed__1, &l_LeanExport_instInhabitedExportedEnv_default___closed__1_once, _init_l_LeanExport_instInhabitedExportedEnv_default___closed__1);
v___x_2310_ = ((lean_object*)(l_LeanExport_parseStream___closed__2));
v___x_2311_ = ((lean_object*)(l_LeanExport_parseStream___closed__1));
v___x_2312_ = ((lean_object*)(l_LeanExport_parseStream___closed__0));
v___x_2313_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2313_, 0, v___x_2312_);
lean_ctor_set(v___x_2313_, 1, v___x_2311_);
lean_ctor_set(v___x_2313_, 2, v___x_2310_);
lean_ctor_set(v___x_2313_, 3, v___x_2309_);
lean_ctor_set(v___x_2313_, 4, v___x_2310_);
lean_ctor_set(v___x_2313_, 5, v___x_2308_);
return v___x_2313_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream(lean_object* v_stream_2314_){
_start:
{
lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2316_ = l_ByteArray_empty;
v___x_2317_ = lean_obj_once(&l_LeanExport_parseStream___closed__3, &l_LeanExport_parseStream___closed__3_once, _init_l_LeanExport_parseStream___closed__3);
v___x_2318_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2314_, v___x_2316_, v___x_2317_);
if (lean_ptr_tag(v___x_2318_) == 0)
{
lean_object* v_a_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2337_; 
v_a_2319_ = lean_ctor_get(v___x_2318_, 0);
v_isSharedCheck_2337_ = !lean_is_exclusive(v___x_2318_);
if (v_isSharedCheck_2337_ == 0)
{
v___x_2321_ = v___x_2318_;
v_isShared_2322_ = v_isSharedCheck_2337_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_a_2319_);
lean_dec(v___x_2318_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2337_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v_snd_2323_; lean_object* v___x_2325_; uint8_t v_isShared_2326_; uint8_t v_isSharedCheck_2335_; 
v_snd_2323_ = lean_ctor_get(v_a_2319_, 1);
v_isSharedCheck_2335_ = !lean_is_exclusive(v_a_2319_);
if (v_isSharedCheck_2335_ == 0)
{
lean_object* v_unused_2336_; 
v_unused_2336_ = lean_ctor_get(v_a_2319_, 0);
lean_dec(v_unused_2336_);
v___x_2325_ = v_a_2319_;
v_isShared_2326_ = v_isSharedCheck_2335_;
goto v_resetjp_2324_;
}
else
{
lean_inc(v_snd_2323_);
lean_dec(v_a_2319_);
v___x_2325_ = lean_box(0);
v_isShared_2326_ = v_isSharedCheck_2335_;
goto v_resetjp_2324_;
}
v_resetjp_2324_:
{
lean_object* v_constMap_2327_; lean_object* v_constOrder_2328_; lean_object* v___x_2330_; 
v_constMap_2327_ = lean_ctor_get(v_snd_2323_, 3);
lean_inc_ref(v_constMap_2327_);
v_constOrder_2328_ = lean_ctor_get(v_snd_2323_, 4);
lean_inc_ref(v_constOrder_2328_);
lean_dec(v_snd_2323_);
if (v_isShared_2326_ == 0)
{
lean_ctor_set(v___x_2325_, 1, v_constOrder_2328_);
lean_ctor_set(v___x_2325_, 0, v_constMap_2327_);
v___x_2330_ = v___x_2325_;
goto v_reusejp_2329_;
}
else
{
lean_object* v_reuseFailAlloc_2334_; 
v_reuseFailAlloc_2334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2334_, 0, v_constMap_2327_);
lean_ctor_set(v_reuseFailAlloc_2334_, 1, v_constOrder_2328_);
v___x_2330_ = v_reuseFailAlloc_2334_;
goto v_reusejp_2329_;
}
v_reusejp_2329_:
{
lean_object* v___x_2332_; 
if (v_isShared_2322_ == 0)
{
lean_ctor_set(v___x_2321_, 0, v___x_2330_);
v___x_2332_ = v___x_2321_;
goto v_reusejp_2331_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v___x_2330_);
v___x_2332_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2331_;
}
v_reusejp_2331_:
{
return v___x_2332_;
}
}
}
}
}
else
{
lean_object* v_a_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2345_; 
v_a_2338_ = lean_ctor_get(v___x_2318_, 0);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2318_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2340_ = v___x_2318_;
v_isShared_2341_ = v_isSharedCheck_2345_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_a_2338_);
lean_dec(v___x_2318_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2345_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
lean_object* v___x_2343_; 
if (v_isShared_2341_ == 0)
{
v___x_2343_ = v___x_2340_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_a_2338_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream___boxed(lean_object* v_stream_2346_, lean_object* v_a_2347_){
_start:
{
lean_object* v_res_2348_; 
v_res_2348_ = l_LeanExport_parseStream(v_stream_2346_);
return v_res_2348_;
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
