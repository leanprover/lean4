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
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_249_) == 0)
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
else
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
default: 
{
uint8_t v___x_303_; 
v___x_303_ = 3;
return v___x_303_;
}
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
if (lean_obj_tag(v_x_308_) == 0)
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
switch(lean_obj_tag(v_x_359_))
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
default: 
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
if (lean_obj_tag(v_x_460_) == 0)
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
else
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
switch(lean_obj_tag(v_x_501_))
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
if (lean_obj_tag(v___x_557_) == 0)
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
v___x_738_ = l_Lean_Expr_letE___override(v___y_735_, v___y_734_, v___y_733_, v_fst_736_, v_nondep_731_);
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
v___y_733_ = v_fst_744_;
v___y_734_ = v___y_742_;
v___y_735_ = v___y_743_;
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
default: 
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
if (lean_obj_tag(v___x_895_) == 0)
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
if (lean_obj_tag(v_x_944_) == 0)
{
uint8_t v___x_945_; 
v___x_945_ = 0;
return v___x_945_;
}
else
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
if (lean_obj_tag(v_x_981_) == 0)
{
lean_dec(v_b_980_);
lean_dec(v_a_979_);
return v_x_981_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_997_, lean_object* v_x_998_){
_start:
{
if (lean_obj_tag(v_x_998_) == 0)
{
return v_x_997_;
}
else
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
lean_object* v_es_1033_; lean_object* v___x_1034_; lean_object* v_source_1035_; lean_object* v_target_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v_es_1033_ = lean_array_fget(v_source_1029_, v_i_1028_);
v___x_1034_ = lean_box(0);
v_source_1035_ = lean_array_fset(v_source_1029_, v_i_1028_, v___x_1034_);
v_target_1036_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_target_1030_, v_es_1033_);
v___x_1037_ = lean_unsigned_to_nat(1u);
v___x_1038_ = lean_nat_add(v_i_1028_, v___x_1037_);
lean_dec(v_i_1028_);
v_i_1028_ = v___x_1038_;
v_source_1029_ = v_source_1035_;
v_target_1030_ = v_target_1036_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(lean_object* v_data_1040_){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v_nbuckets_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1041_ = lean_array_get_size(v_data_1040_);
v___x_1042_ = lean_unsigned_to_nat(2u);
v_nbuckets_1043_ = lean_nat_mul(v___x_1041_, v___x_1042_);
v___x_1044_ = lean_unsigned_to_nat(0u);
v___x_1045_ = lean_box(0);
v___x_1046_ = lean_mk_array(v_nbuckets_1043_, v___x_1045_);
v___x_1047_ = lean_array_propagate_mark(v_data_1040_, v___x_1046_);
v___x_1048_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v___x_1044_, v_data_1040_, v___x_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(lean_object* v_m_1049_, lean_object* v_a_1050_, lean_object* v_b_1051_){
_start:
{
lean_object* v_size_1052_; lean_object* v_buckets_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1099_; 
v_size_1052_ = lean_ctor_get(v_m_1049_, 0);
v_buckets_1053_ = lean_ctor_get(v_m_1049_, 1);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_m_1049_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1055_ = v_m_1049_;
v_isShared_1056_ = v_isSharedCheck_1099_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_buckets_1053_);
lean_inc(v_size_1052_);
lean_dec(v_m_1049_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1099_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v___x_1057_; uint64_t v___y_1059_; 
v___x_1057_ = lean_array_get_size(v_buckets_1053_);
if (lean_obj_tag(v_a_1050_) == 0)
{
uint64_t v___x_1097_; 
v___x_1097_ = 1723ULL;
v___y_1059_ = v___x_1097_;
goto v___jp_1058_;
}
else
{
uint64_t v_hash_1098_; 
v_hash_1098_ = lean_ctor_get_uint64(v_a_1050_, sizeof(void*)*2);
v___y_1059_ = v_hash_1098_;
goto v___jp_1058_;
}
v___jp_1058_:
{
uint64_t v___x_1060_; uint64_t v___x_1061_; uint64_t v_fold_1062_; uint64_t v___x_1063_; uint64_t v___x_1064_; uint64_t v___x_1065_; size_t v___x_1066_; size_t v___x_1067_; size_t v___x_1068_; size_t v___x_1069_; size_t v___x_1070_; lean_object* v_bkt_1071_; uint8_t v___x_1072_; 
v___x_1060_ = 32ULL;
v___x_1061_ = lean_uint64_shift_right(v___y_1059_, v___x_1060_);
v_fold_1062_ = lean_uint64_xor(v___y_1059_, v___x_1061_);
v___x_1063_ = 16ULL;
v___x_1064_ = lean_uint64_shift_right(v_fold_1062_, v___x_1063_);
v___x_1065_ = lean_uint64_xor(v_fold_1062_, v___x_1064_);
v___x_1066_ = lean_uint64_to_usize(v___x_1065_);
v___x_1067_ = lean_usize_of_nat(v___x_1057_);
v___x_1068_ = ((size_t)1ULL);
v___x_1069_ = lean_usize_sub(v___x_1067_, v___x_1068_);
v___x_1070_ = lean_usize_land(v___x_1066_, v___x_1069_);
v_bkt_1071_ = lean_array_uget_borrowed(v_buckets_1053_, v___x_1070_);
v___x_1072_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_1050_, v_bkt_1071_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; lean_object* v_size_x27_1074_; lean_object* v___x_1075_; lean_object* v_buckets_x27_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1073_ = lean_unsigned_to_nat(1u);
v_size_x27_1074_ = lean_nat_add(v_size_1052_, v___x_1073_);
lean_dec(v_size_1052_);
lean_inc(v_bkt_1071_);
v___x_1075_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1075_, 0, v_a_1050_);
lean_ctor_set(v___x_1075_, 1, v_b_1051_);
lean_ctor_set(v___x_1075_, 2, v_bkt_1071_);
v_buckets_x27_1076_ = lean_array_uset(v_buckets_1053_, v___x_1070_, v___x_1075_);
v___x_1077_ = lean_unsigned_to_nat(4u);
v___x_1078_ = lean_nat_mul(v_size_x27_1074_, v___x_1077_);
v___x_1079_ = lean_unsigned_to_nat(3u);
v___x_1080_ = lean_nat_div(v___x_1078_, v___x_1079_);
lean_dec(v___x_1078_);
v___x_1081_ = lean_array_get_size(v_buckets_x27_1076_);
v___x_1082_ = lean_nat_dec_le(v___x_1080_, v___x_1081_);
lean_dec(v___x_1080_);
if (v___x_1082_ == 0)
{
lean_object* v_val_1083_; lean_object* v___x_1085_; 
v_val_1083_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_buckets_x27_1076_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 1, v_val_1083_);
lean_ctor_set(v___x_1055_, 0, v_size_x27_1074_);
v___x_1085_ = v___x_1055_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v_size_x27_1074_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v_val_1083_);
v___x_1085_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
return v___x_1085_;
}
}
else
{
lean_object* v___x_1088_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 1, v_buckets_x27_1076_);
lean_ctor_set(v___x_1055_, 0, v_size_x27_1074_);
v___x_1088_ = v___x_1055_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v_size_x27_1074_);
lean_ctor_set(v_reuseFailAlloc_1089_, 1, v_buckets_x27_1076_);
v___x_1088_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
return v___x_1088_;
}
}
}
else
{
lean_object* v___x_1090_; lean_object* v_buckets_x27_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1095_; 
lean_inc(v_bkt_1071_);
v___x_1090_ = lean_box(0);
v_buckets_x27_1091_ = lean_array_uset(v_buckets_1053_, v___x_1070_, v___x_1090_);
v___x_1092_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_1050_, v_b_1051_, v_bkt_1071_);
v___x_1093_ = lean_array_uset(v_buckets_x27_1091_, v___x_1070_, v___x_1092_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 1, v___x_1093_);
v___x_1095_ = v___x_1055_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v_size_1052_);
lean_ctor_set(v_reuseFailAlloc_1096_, 1, v___x_1093_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(lean_object* v_r_1100_, lean_object* v_a_1101_){
_start:
{
lean_object* v_cv_1103_; lean_object* v_ctors_1104_; uint8_t v_isRec_1105_; uint8_t v_isUnsafe_1106_; lean_object* v_numIndices_1107_; lean_object* v_numNested_1108_; lean_object* v_numParams_1109_; lean_object* v_all_1110_; uint8_t v_isImpredicative_1111_; uint8_t v_isK_1112_; uint8_t v_hasProjections_1113_; uint8_t v_hasEta_1114_; uint8_t v_hasLargeElim_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1196_; 
v_cv_1103_ = lean_ctor_get(v_r_1100_, 0);
v_ctors_1104_ = lean_ctor_get(v_r_1100_, 1);
v_isRec_1105_ = lean_ctor_get_uint8(v_r_1100_, sizeof(void*)*6);
v_isUnsafe_1106_ = lean_ctor_get_uint8(v_r_1100_, sizeof(void*)*6 + 1);
v_numIndices_1107_ = lean_ctor_get(v_r_1100_, 2);
v_numNested_1108_ = lean_ctor_get(v_r_1100_, 3);
v_numParams_1109_ = lean_ctor_get(v_r_1100_, 4);
v_all_1110_ = lean_ctor_get(v_r_1100_, 5);
v_isImpredicative_1111_ = lean_ctor_get_uint8(v_r_1100_, sizeof(void*)*6 + 2);
v_isK_1112_ = lean_ctor_get_uint8(v_r_1100_, sizeof(void*)*6 + 3);
v_hasProjections_1113_ = lean_ctor_get_uint8(v_r_1100_, sizeof(void*)*6 + 4);
v_hasEta_1114_ = lean_ctor_get_uint8(v_r_1100_, sizeof(void*)*6 + 5);
v_hasLargeElim_1115_ = lean_ctor_get_uint8(v_r_1100_, sizeof(void*)*6 + 6);
v_isSharedCheck_1196_ = !lean_is_exclusive(v_r_1100_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1117_ = v_r_1100_;
v_isShared_1118_ = v_isSharedCheck_1196_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_all_1110_);
lean_inc(v_numParams_1109_);
lean_inc(v_numNested_1108_);
lean_inc(v_numIndices_1107_);
lean_inc(v_ctors_1104_);
lean_inc(v_cv_1103_);
lean_dec(v_r_1100_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1196_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v___x_1119_; 
v___x_1119_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1103_, v_a_1101_);
if (lean_obj_tag(v___x_1119_) == 0)
{
lean_object* v_a_1120_; lean_object* v_fst_1121_; lean_object* v_snd_1122_; lean_object* v___x_1123_; 
v_a_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1119_, 1);
v_fst_1121_ = lean_ctor_get(v_a_1120_, 0);
lean_inc(v_fst_1121_);
v_snd_1122_ = lean_ctor_get(v_a_1120_, 1);
lean_inc(v_snd_1122_);
lean_dec(v_a_1120_);
v___x_1123_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1110_, v_snd_1122_);
if (lean_obj_tag(v___x_1123_) == 0)
{
lean_object* v_a_1124_; lean_object* v_fst_1125_; lean_object* v_snd_1126_; lean_object* v___x_1127_; 
v_a_1124_ = lean_ctor_get(v___x_1123_, 0);
lean_inc(v_a_1124_);
lean_dec_ref_known(v___x_1123_, 1);
v_fst_1125_ = lean_ctor_get(v_a_1124_, 0);
lean_inc(v_fst_1125_);
v_snd_1126_ = lean_ctor_get(v_a_1124_, 1);
lean_inc(v_snd_1126_);
lean_dec(v_a_1124_);
v___x_1127_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_ctors_1104_, v_snd_1126_);
if (lean_obj_tag(v___x_1127_) == 0)
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1171_; 
v_a_1128_ = lean_ctor_get(v___x_1127_, 0);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___x_1127_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1130_ = v___x_1127_;
v_isShared_1131_ = v_isSharedCheck_1171_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v___x_1127_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1171_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v_snd_1132_; lean_object* v_fst_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1170_; 
v_snd_1132_ = lean_ctor_get(v_a_1128_, 1);
v_fst_1133_ = lean_ctor_get(v_a_1128_, 0);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_a_1128_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1135_ = v_a_1128_;
v_isShared_1136_ = v_isSharedCheck_1170_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_snd_1132_);
lean_inc(v_fst_1133_);
lean_dec(v_a_1128_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1170_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v_name_1137_; lean_object* v_names_1138_; lean_object* v_levels_1139_; lean_object* v_exprs_1140_; lean_object* v_constMap_1141_; lean_object* v_constOrder_1142_; lean_object* v_lineNo_1143_; lean_object* v___x_1145_; 
v_name_1137_ = lean_ctor_get(v_fst_1121_, 0);
lean_inc(v_name_1137_);
v_names_1138_ = lean_ctor_get(v_snd_1132_, 0);
v_levels_1139_ = lean_ctor_get(v_snd_1132_, 1);
v_exprs_1140_ = lean_ctor_get(v_snd_1132_, 2);
v_constMap_1141_ = lean_ctor_get(v_snd_1132_, 3);
v_constOrder_1142_ = lean_ctor_get(v_snd_1132_, 4);
v_lineNo_1143_ = lean_ctor_get(v_snd_1132_, 5);
if (v_isShared_1118_ == 0)
{
lean_ctor_set(v___x_1117_, 5, v_numNested_1108_);
lean_ctor_set(v___x_1117_, 4, v_fst_1133_);
lean_ctor_set(v___x_1117_, 3, v_fst_1125_);
lean_ctor_set(v___x_1117_, 1, v_numParams_1109_);
lean_ctor_set(v___x_1117_, 0, v_fst_1121_);
v___x_1145_ = v___x_1117_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_fst_1121_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_numParams_1109_);
lean_ctor_set(v_reuseFailAlloc_1169_, 2, v_numIndices_1107_);
lean_ctor_set(v_reuseFailAlloc_1169_, 3, v_fst_1125_);
lean_ctor_set(v_reuseFailAlloc_1169_, 4, v_fst_1133_);
lean_ctor_set(v_reuseFailAlloc_1169_, 5, v_numNested_1108_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6, v_isRec_1105_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6 + 1, v_isUnsafe_1106_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6 + 2, v_isImpredicative_1111_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6 + 3, v_isK_1112_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6 + 4, v_hasProjections_1113_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6 + 5, v_hasEta_1114_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6 + 6, v_hasLargeElim_1115_);
v___x_1145_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
lean_object* v___x_1146_; lean_object* v_names_1148_; lean_object* v_levels_1149_; lean_object* v_exprs_1150_; lean_object* v_constMap_1151_; lean_object* v_constOrder_1152_; lean_object* v_lineNo_1153_; uint8_t v___x_1164_; 
v___x_1146_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
v___x_1164_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1141_, v_name_1137_);
if (v___x_1164_ == 0)
{
lean_inc(v_lineNo_1143_);
lean_inc_ref(v_constOrder_1142_);
lean_inc_ref(v_constMap_1141_);
lean_inc_ref(v_exprs_1140_);
lean_inc_ref(v_levels_1139_);
lean_inc_ref(v_names_1138_);
lean_dec(v_snd_1132_);
v_names_1148_ = v_names_1138_;
v_levels_1149_ = v_levels_1139_;
v_exprs_1150_ = v_exprs_1140_;
v_constMap_1151_ = v_constMap_1141_;
v_constOrder_1152_ = v_constOrder_1142_;
v_lineNo_1153_ = v_lineNo_1143_;
goto v___jp_1147_;
}
else
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
lean_dec_ref_known(v___x_1146_, 1);
lean_del_object(v___x_1135_);
lean_del_object(v___x_1130_);
v___x_1165_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1166_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1137_, v___x_1164_);
v___x_1167_ = lean_string_append(v___x_1165_, v___x_1166_);
lean_dec_ref(v___x_1166_);
v___x_1168_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1167_, v_snd_1132_);
lean_dec(v_snd_1132_);
lean_dec_ref(v___x_1167_);
return v___x_1168_;
}
v___jp_1147_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1159_; 
v___x_1154_ = lean_box(0);
lean_inc(v_name_1137_);
v___x_1155_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1151_, v_name_1137_, v___x_1146_);
v___x_1156_ = lean_array_push(v_constOrder_1152_, v_name_1137_);
v___x_1157_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1157_, 0, v_names_1148_);
lean_ctor_set(v___x_1157_, 1, v_levels_1149_);
lean_ctor_set(v___x_1157_, 2, v_exprs_1150_);
lean_ctor_set(v___x_1157_, 3, v___x_1155_);
lean_ctor_set(v___x_1157_, 4, v___x_1156_);
lean_ctor_set(v___x_1157_, 5, v_lineNo_1153_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v___x_1157_);
lean_ctor_set(v___x_1135_, 0, v___x_1154_);
v___x_1159_ = v___x_1135_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v___x_1154_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v___x_1157_);
v___x_1159_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
lean_object* v___x_1161_; 
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 0, v___x_1159_);
v___x_1161_ = v___x_1130_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v___x_1159_);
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
}
}
else
{
lean_object* v_a_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1179_; 
lean_dec(v_fst_1125_);
lean_dec(v_fst_1121_);
lean_del_object(v___x_1117_);
lean_dec(v_numParams_1109_);
lean_dec(v_numNested_1108_);
lean_dec(v_numIndices_1107_);
v_a_1172_ = lean_ctor_get(v___x_1127_, 0);
v_isSharedCheck_1179_ = !lean_is_exclusive(v___x_1127_);
if (v_isSharedCheck_1179_ == 0)
{
v___x_1174_ = v___x_1127_;
v_isShared_1175_ = v_isSharedCheck_1179_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_a_1172_);
lean_dec(v___x_1127_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1179_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1177_; 
if (v_isShared_1175_ == 0)
{
v___x_1177_ = v___x_1174_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v_a_1172_);
v___x_1177_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
return v___x_1177_;
}
}
}
}
else
{
lean_object* v_a_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1187_; 
lean_dec(v_fst_1121_);
lean_del_object(v___x_1117_);
lean_dec(v_numParams_1109_);
lean_dec(v_numNested_1108_);
lean_dec(v_numIndices_1107_);
lean_dec(v_ctors_1104_);
v_a_1180_ = lean_ctor_get(v___x_1123_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1182_ = v___x_1123_;
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_a_1180_);
lean_dec(v___x_1123_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1185_; 
if (v_isShared_1183_ == 0)
{
v___x_1185_ = v___x_1182_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_a_1180_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
}
}
else
{
lean_object* v_a_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1195_; 
lean_del_object(v___x_1117_);
lean_dec(v_all_1110_);
lean_dec(v_numParams_1109_);
lean_dec(v_numNested_1108_);
lean_dec(v_numIndices_1107_);
lean_dec(v_ctors_1104_);
v_a_1188_ = lean_ctor_get(v___x_1119_, 0);
v_isSharedCheck_1195_ = !lean_is_exclusive(v___x_1119_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1190_ = v___x_1119_;
v_isShared_1191_ = v_isSharedCheck_1195_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_a_1188_);
lean_dec(v___x_1119_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1195_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
lean_object* v___x_1193_; 
if (v_isShared_1191_ == 0)
{
v___x_1193_ = v___x_1190_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v_a_1188_);
v___x_1193_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
return v___x_1193_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType___boxed(lean_object* v_r_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v_res_1200_; 
v_res_1200_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_r_1197_, v_a_1198_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0(lean_object* v_00_u03b2_1201_, lean_object* v_m_1202_, lean_object* v_a_1203_, lean_object* v_b_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_m_1202_, v_a_1203_, v_b_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(lean_object* v_00_u03b2_1206_, lean_object* v_m_1207_, lean_object* v_a_1208_){
_start:
{
uint8_t v___x_1209_; 
v___x_1209_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_m_1207_, v_a_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___boxed(lean_object* v_00_u03b2_1210_, lean_object* v_m_1211_, lean_object* v_a_1212_){
_start:
{
uint8_t v_res_1213_; lean_object* v_r_1214_; 
v_res_1213_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(v_00_u03b2_1210_, v_m_1211_, v_a_1212_);
lean_dec(v_a_1212_);
lean_dec_ref(v_m_1211_);
v_r_1214_ = lean_box(v_res_1213_);
return v_r_1214_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(lean_object* v_00_u03b2_1215_, lean_object* v_a_1216_, lean_object* v_x_1217_){
_start:
{
uint8_t v___x_1218_; 
v___x_1218_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_1216_, v_x_1217_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1219_, lean_object* v_a_1220_, lean_object* v_x_1221_){
_start:
{
uint8_t v_res_1222_; lean_object* v_r_1223_; 
v_res_1222_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(v_00_u03b2_1219_, v_a_1220_, v_x_1221_);
lean_dec(v_x_1221_);
lean_dec(v_a_1220_);
v_r_1223_ = lean_box(v_res_1222_);
return v_r_1223_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1(lean_object* v_00_u03b2_1224_, lean_object* v_data_1225_){
_start:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_data_1225_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2(lean_object* v_00_u03b2_1227_, lean_object* v_a_1228_, lean_object* v_b_1229_, lean_object* v_x_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_1228_, v_b_1229_, v_x_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1232_, lean_object* v_i_1233_, lean_object* v_source_1234_, lean_object* v_target_1235_){
_start:
{
lean_object* v___x_1236_; 
v___x_1236_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v_i_1233_, v_source_1234_, v_target_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1237_, lean_object* v_x_1238_, lean_object* v_x_1239_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1238_, v_x_1239_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(lean_object* v_r_1241_, lean_object* v_a_1242_){
_start:
{
lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v_names_1247_; lean_object* v_levels_1248_; lean_object* v_exprs_1249_; lean_object* v_constMap_1250_; lean_object* v_constOrder_1251_; lean_object* v_lineNo_1252_; lean_object* v_cv_1259_; uint8_t v_isUnsafe_1260_; lean_object* v_numFields_1261_; lean_object* v_numParams_1262_; lean_object* v_cidx_1263_; lean_object* v_induct_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1315_; 
v_cv_1259_ = lean_ctor_get(v_r_1241_, 0);
v_isUnsafe_1260_ = lean_ctor_get_uint8(v_r_1241_, sizeof(void*)*5);
v_numFields_1261_ = lean_ctor_get(v_r_1241_, 1);
v_numParams_1262_ = lean_ctor_get(v_r_1241_, 2);
v_cidx_1263_ = lean_ctor_get(v_r_1241_, 3);
v_induct_1264_ = lean_ctor_get(v_r_1241_, 4);
v_isSharedCheck_1315_ = !lean_is_exclusive(v_r_1241_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1266_ = v_r_1241_;
v_isShared_1267_ = v_isSharedCheck_1315_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_induct_1264_);
lean_inc(v_cidx_1263_);
lean_inc(v_numParams_1262_);
lean_inc(v_numFields_1261_);
lean_inc(v_cv_1259_);
lean_dec(v_r_1241_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1315_;
goto v_resetjp_1265_;
}
v___jp_1244_:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1253_ = lean_box(0);
lean_inc(v___y_1245_);
v___x_1254_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1250_, v___y_1245_, v___y_1246_);
v___x_1255_ = lean_array_push(v_constOrder_1251_, v___y_1245_);
v___x_1256_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1256_, 0, v_names_1247_);
lean_ctor_set(v___x_1256_, 1, v_levels_1248_);
lean_ctor_set(v___x_1256_, 2, v_exprs_1249_);
lean_ctor_set(v___x_1256_, 3, v___x_1254_);
lean_ctor_set(v___x_1256_, 4, v___x_1255_);
lean_ctor_set(v___x_1256_, 5, v_lineNo_1252_);
v___x_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1253_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
v___x_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1257_);
return v___x_1258_;
}
v_resetjp_1265_:
{
lean_object* v___x_1268_; 
v___x_1268_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1259_, v_a_1242_);
if (lean_obj_tag(v___x_1268_) == 0)
{
lean_object* v_a_1269_; lean_object* v_fst_1270_; lean_object* v_snd_1271_; lean_object* v_fst_1273_; lean_object* v_snd_1274_; lean_object* v_names_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; 
v_a_1269_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_a_1269_);
lean_dec_ref_known(v___x_1268_, 1);
v_fst_1270_ = lean_ctor_get(v_a_1269_, 0);
lean_inc(v_fst_1270_);
v_snd_1271_ = lean_ctor_get(v_a_1269_, 1);
lean_inc(v_snd_1271_);
lean_dec(v_a_1269_);
v_names_1291_ = lean_ctor_get(v_snd_1271_, 0);
v___x_1292_ = lean_array_get_size(v_names_1291_);
v___x_1293_ = lean_nat_dec_lt(v_induct_1264_, v___x_1292_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v_a_1298_; lean_object* v___x_1300_; uint8_t v_isShared_1301_; uint8_t v_isSharedCheck_1305_; 
lean_dec(v_fst_1270_);
lean_del_object(v___x_1266_);
lean_dec(v_cidx_1263_);
lean_dec(v_numParams_1262_);
lean_dec(v_numFields_1261_);
v___x_1294_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1295_ = l_Nat_reprFast(v_induct_1264_);
lean_dec(v_induct_1264_);
v___x_1296_ = lean_string_append(v___x_1294_, v___x_1295_);
lean_dec_ref(v___x_1295_);
v___x_1297_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1296_, v_snd_1271_);
lean_dec(v_snd_1271_);
lean_dec_ref(v___x_1296_);
v_a_1298_ = lean_ctor_get(v___x_1297_, 0);
v_isSharedCheck_1305_ = !lean_is_exclusive(v___x_1297_);
if (v_isSharedCheck_1305_ == 0)
{
v___x_1300_ = v___x_1297_;
v_isShared_1301_ = v_isSharedCheck_1305_;
goto v_resetjp_1299_;
}
else
{
lean_inc(v_a_1298_);
lean_dec(v___x_1297_);
v___x_1300_ = lean_box(0);
v_isShared_1301_ = v_isSharedCheck_1305_;
goto v_resetjp_1299_;
}
v_resetjp_1299_:
{
lean_object* v___x_1303_; 
if (v_isShared_1301_ == 0)
{
v___x_1303_ = v___x_1300_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v_a_1298_);
v___x_1303_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
return v___x_1303_;
}
}
}
else
{
lean_object* v___x_1306_; 
v___x_1306_ = lean_array_fget(v_names_1291_, v_induct_1264_);
lean_dec(v_induct_1264_);
v_fst_1273_ = v___x_1306_;
v_snd_1274_ = v_snd_1271_;
goto v___jp_1272_;
}
v___jp_1272_:
{
lean_object* v_name_1275_; lean_object* v_names_1276_; lean_object* v_levels_1277_; lean_object* v_exprs_1278_; lean_object* v_constMap_1279_; lean_object* v_constOrder_1280_; lean_object* v_lineNo_1281_; lean_object* v___x_1283_; 
v_name_1275_ = lean_ctor_get(v_fst_1270_, 0);
lean_inc(v_name_1275_);
v_names_1276_ = lean_ctor_get(v_snd_1274_, 0);
v_levels_1277_ = lean_ctor_get(v_snd_1274_, 1);
v_exprs_1278_ = lean_ctor_get(v_snd_1274_, 2);
v_constMap_1279_ = lean_ctor_get(v_snd_1274_, 3);
v_constOrder_1280_ = lean_ctor_get(v_snd_1274_, 4);
v_lineNo_1281_ = lean_ctor_get(v_snd_1274_, 5);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 4, v_numFields_1261_);
lean_ctor_set(v___x_1266_, 3, v_numParams_1262_);
lean_ctor_set(v___x_1266_, 2, v_cidx_1263_);
lean_ctor_set(v___x_1266_, 1, v_fst_1273_);
lean_ctor_set(v___x_1266_, 0, v_fst_1270_);
v___x_1283_ = v___x_1266_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v_fst_1270_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v_fst_1273_);
lean_ctor_set(v_reuseFailAlloc_1290_, 2, v_cidx_1263_);
lean_ctor_set(v_reuseFailAlloc_1290_, 3, v_numParams_1262_);
lean_ctor_set(v_reuseFailAlloc_1290_, 4, v_numFields_1261_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, sizeof(void*)*5, v_isUnsafe_1260_);
v___x_1283_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_object* v___x_1284_; uint8_t v___x_1285_; 
v___x_1284_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
v___x_1285_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1279_, v_name_1275_);
if (v___x_1285_ == 0)
{
lean_inc(v_lineNo_1281_);
lean_inc_ref(v_constOrder_1280_);
lean_inc_ref(v_constMap_1279_);
lean_inc_ref(v_exprs_1278_);
lean_inc_ref(v_levels_1277_);
lean_inc_ref(v_names_1276_);
lean_dec_ref(v_snd_1274_);
v___y_1245_ = v_name_1275_;
v___y_1246_ = v___x_1284_;
v_names_1247_ = v_names_1276_;
v_levels_1248_ = v_levels_1277_;
v_exprs_1249_ = v_exprs_1278_;
v_constMap_1250_ = v_constMap_1279_;
v_constOrder_1251_ = v_constOrder_1280_;
v_lineNo_1252_ = v_lineNo_1281_;
goto v___jp_1244_;
}
else
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
lean_dec_ref_known(v___x_1284_, 1);
v___x_1286_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1287_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1275_, v___x_1285_);
v___x_1288_ = lean_string_append(v___x_1286_, v___x_1287_);
lean_dec_ref(v___x_1287_);
v___x_1289_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1288_, v_snd_1274_);
lean_dec_ref(v_snd_1274_);
lean_dec_ref(v___x_1288_);
return v___x_1289_;
}
}
}
}
else
{
lean_object* v_a_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1314_; 
lean_del_object(v___x_1266_);
lean_dec(v_induct_1264_);
lean_dec(v_cidx_1263_);
lean_dec(v_numParams_1262_);
lean_dec(v_numFields_1261_);
v_a_1307_ = lean_ctor_get(v___x_1268_, 0);
v_isSharedCheck_1314_ = !lean_is_exclusive(v___x_1268_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1309_ = v___x_1268_;
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_a_1307_);
lean_dec(v___x_1268_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1312_; 
if (v_isShared_1310_ == 0)
{
v___x_1312_ = v___x_1309_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_a_1307_);
v___x_1312_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
return v___x_1312_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor___boxed(lean_object* v_r_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_){
_start:
{
lean_object* v_res_1319_; 
v_res_1319_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_r_1316_, v_a_1317_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(lean_object* v_x_1320_, lean_object* v_x_1321_, lean_object* v___y_1322_){
_start:
{
if (lean_obj_tag(v_x_1320_) == 0)
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1324_ = l_List_reverse___redArg(v_x_1321_);
v___x_1325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
lean_ctor_set(v___x_1325_, 1, v___y_1322_);
v___x_1326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1325_);
return v___x_1326_;
}
else
{
lean_object* v_head_1327_; lean_object* v_tail_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1386_; 
v_head_1327_ = lean_ctor_get(v_x_1320_, 0);
v_tail_1328_ = lean_ctor_get(v_x_1320_, 1);
v_isSharedCheck_1386_ = !lean_is_exclusive(v_x_1320_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1330_ = v_x_1320_;
v_isShared_1331_ = v_isSharedCheck_1386_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_tail_1328_);
lean_inc(v_head_1327_);
lean_dec(v_x_1320_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1386_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v_ctor_1332_; lean_object* v_nfields_1333_; lean_object* v_rhs_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1385_; 
v_ctor_1332_ = lean_ctor_get(v_head_1327_, 0);
v_nfields_1333_ = lean_ctor_get(v_head_1327_, 1);
v_rhs_1334_ = lean_ctor_get(v_head_1327_, 2);
v_isSharedCheck_1385_ = !lean_is_exclusive(v_head_1327_);
if (v_isSharedCheck_1385_ == 0)
{
v___x_1336_ = v_head_1327_;
v_isShared_1337_ = v_isSharedCheck_1385_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_rhs_1334_);
lean_inc(v_nfields_1333_);
lean_inc(v_ctor_1332_);
lean_dec(v_head_1327_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1385_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___y_1339_; lean_object* v_fst_1340_; lean_object* v_snd_1341_; lean_object* v_fst_1350_; lean_object* v_snd_1351_; lean_object* v_exprs_1352_; lean_object* v_names_1368_; lean_object* v_exprs_1369_; lean_object* v___x_1370_; uint8_t v___x_1371_; 
v_names_1368_ = lean_ctor_get(v___y_1322_, 0);
v_exprs_1369_ = lean_ctor_get(v___y_1322_, 2);
v___x_1370_ = lean_array_get_size(v_names_1368_);
v___x_1371_ = lean_nat_dec_lt(v_ctor_1332_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v_a_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1383_; 
lean_del_object(v___x_1336_);
lean_dec(v_rhs_1334_);
lean_dec(v_nfields_1333_);
lean_del_object(v___x_1330_);
lean_dec(v_tail_1328_);
lean_dec(v_x_1321_);
v___x_1372_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1373_ = l_Nat_reprFast(v_ctor_1332_);
lean_dec(v_ctor_1332_);
v___x_1374_ = lean_string_append(v___x_1372_, v___x_1373_);
lean_dec_ref(v___x_1373_);
v___x_1375_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1374_, v___y_1322_);
lean_dec_ref(v___y_1322_);
lean_dec_ref(v___x_1374_);
v_a_1376_ = lean_ctor_get(v___x_1375_, 0);
v_isSharedCheck_1383_ = !lean_is_exclusive(v___x_1375_);
if (v_isSharedCheck_1383_ == 0)
{
v___x_1378_ = v___x_1375_;
v_isShared_1379_ = v_isSharedCheck_1383_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_a_1376_);
lean_dec(v___x_1375_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1383_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1381_; 
if (v_isShared_1379_ == 0)
{
v___x_1381_ = v___x_1378_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v_a_1376_);
v___x_1381_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
return v___x_1381_;
}
}
}
else
{
lean_object* v___x_1384_; 
lean_inc_ref(v_exprs_1369_);
v___x_1384_ = lean_array_fget(v_names_1368_, v_ctor_1332_);
lean_dec(v_ctor_1332_);
v_fst_1350_ = v___x_1384_;
v_snd_1351_ = v___y_1322_;
v_exprs_1352_ = v_exprs_1369_;
goto v___jp_1349_;
}
v___jp_1338_:
{
lean_object* v___x_1343_; 
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 2, v_fst_1340_);
lean_ctor_set(v___x_1336_, 0, v___y_1339_);
v___x_1343_ = v___x_1336_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v___y_1339_);
lean_ctor_set(v_reuseFailAlloc_1348_, 1, v_nfields_1333_);
lean_ctor_set(v_reuseFailAlloc_1348_, 2, v_fst_1340_);
v___x_1343_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1345_; 
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 1, v_x_1321_);
lean_ctor_set(v___x_1330_, 0, v___x_1343_);
v___x_1345_ = v___x_1330_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1343_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_x_1321_);
v___x_1345_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
v_x_1320_ = v_tail_1328_;
v_x_1321_ = v___x_1345_;
v___y_1322_ = v_snd_1341_;
goto _start;
}
}
}
v___jp_1349_:
{
lean_object* v___x_1353_; uint8_t v___x_1354_; 
v___x_1353_ = lean_array_get_size(v_exprs_1352_);
v___x_1354_ = lean_nat_dec_lt(v_rhs_1334_, v___x_1353_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v_a_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1366_; 
lean_dec_ref(v_exprs_1352_);
lean_dec(v_fst_1350_);
lean_del_object(v___x_1336_);
lean_dec(v_nfields_1333_);
lean_del_object(v___x_1330_);
lean_dec(v_tail_1328_);
lean_dec(v_x_1321_);
v___x_1355_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1356_ = l_Nat_reprFast(v_rhs_1334_);
lean_dec(v_rhs_1334_);
v___x_1357_ = lean_string_append(v___x_1355_, v___x_1356_);
lean_dec_ref(v___x_1356_);
v___x_1358_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1357_, v_snd_1351_);
lean_dec_ref(v_snd_1351_);
lean_dec_ref(v___x_1357_);
v_a_1359_ = lean_ctor_get(v___x_1358_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v___x_1358_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1361_ = v___x_1358_;
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_a_1359_);
lean_dec(v___x_1358_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1364_; 
if (v_isShared_1362_ == 0)
{
v___x_1364_ = v___x_1361_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_a_1359_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
}
else
{
lean_object* v___x_1367_; 
v___x_1367_ = lean_array_fget(v_exprs_1352_, v_rhs_1334_);
lean_dec(v_rhs_1334_);
lean_dec_ref(v_exprs_1352_);
v___y_1339_ = v_fst_1350_;
v_fst_1340_ = v___x_1367_;
v_snd_1341_ = v_snd_1351_;
goto v___jp_1338_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0___boxed(lean_object* v_x_1387_, lean_object* v_x_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_x_1387_, v_x_1388_, v___y_1389_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(lean_object* v_r_1392_, lean_object* v_a_1393_){
_start:
{
lean_object* v_cv_1395_; uint8_t v_isUnsafe_1396_; uint8_t v_k_1397_; lean_object* v_numIndices_1398_; lean_object* v_numMinors_1399_; lean_object* v_numMotives_1400_; lean_object* v_numParams_1401_; lean_object* v_rules_1402_; lean_object* v_all_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1485_; 
v_cv_1395_ = lean_ctor_get(v_r_1392_, 0);
v_isUnsafe_1396_ = lean_ctor_get_uint8(v_r_1392_, sizeof(void*)*7);
v_k_1397_ = lean_ctor_get_uint8(v_r_1392_, sizeof(void*)*7 + 1);
v_numIndices_1398_ = lean_ctor_get(v_r_1392_, 1);
v_numMinors_1399_ = lean_ctor_get(v_r_1392_, 2);
v_numMotives_1400_ = lean_ctor_get(v_r_1392_, 3);
v_numParams_1401_ = lean_ctor_get(v_r_1392_, 4);
v_rules_1402_ = lean_ctor_get(v_r_1392_, 5);
v_all_1403_ = lean_ctor_get(v_r_1392_, 6);
v_isSharedCheck_1485_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1405_ = v_r_1392_;
v_isShared_1406_ = v_isSharedCheck_1485_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_all_1403_);
lean_inc(v_rules_1402_);
lean_inc(v_numParams_1401_);
lean_inc(v_numMotives_1400_);
lean_inc(v_numMinors_1399_);
lean_inc(v_numIndices_1398_);
lean_inc(v_cv_1395_);
lean_dec(v_r_1392_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1485_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1407_; 
v___x_1407_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1395_, v_a_1393_);
if (lean_obj_tag(v___x_1407_) == 0)
{
lean_object* v_a_1408_; lean_object* v_fst_1409_; lean_object* v_snd_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v_a_1408_ = lean_ctor_get(v___x_1407_, 0);
lean_inc(v_a_1408_);
lean_dec_ref_known(v___x_1407_, 1);
v_fst_1409_ = lean_ctor_get(v_a_1408_, 0);
lean_inc(v_fst_1409_);
v_snd_1410_ = lean_ctor_get(v_a_1408_, 1);
lean_inc(v_snd_1410_);
lean_dec(v_a_1408_);
v___x_1411_ = lean_box(0);
v___x_1412_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_rules_1402_, v___x_1411_, v_snd_1410_);
if (lean_obj_tag(v___x_1412_) == 0)
{
lean_object* v_a_1413_; lean_object* v_fst_1414_; lean_object* v_snd_1415_; lean_object* v___x_1416_; 
v_a_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_a_1413_);
lean_dec_ref_known(v___x_1412_, 1);
v_fst_1414_ = lean_ctor_get(v_a_1413_, 0);
lean_inc(v_fst_1414_);
v_snd_1415_ = lean_ctor_get(v_a_1413_, 1);
lean_inc(v_snd_1415_);
lean_dec(v_a_1413_);
v___x_1416_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1403_, v_snd_1415_);
if (lean_obj_tag(v___x_1416_) == 0)
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1460_; 
v_a_1417_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1419_ = v___x_1416_;
v_isShared_1420_ = v_isSharedCheck_1460_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1416_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1460_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v_snd_1421_; lean_object* v_fst_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1459_; 
v_snd_1421_ = lean_ctor_get(v_a_1417_, 1);
v_fst_1422_ = lean_ctor_get(v_a_1417_, 0);
v_isSharedCheck_1459_ = !lean_is_exclusive(v_a_1417_);
if (v_isSharedCheck_1459_ == 0)
{
v___x_1424_ = v_a_1417_;
v_isShared_1425_ = v_isSharedCheck_1459_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_snd_1421_);
lean_inc(v_fst_1422_);
lean_dec(v_a_1417_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1459_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v_name_1426_; lean_object* v_names_1427_; lean_object* v_levels_1428_; lean_object* v_exprs_1429_; lean_object* v_constMap_1430_; lean_object* v_constOrder_1431_; lean_object* v_lineNo_1432_; lean_object* v___x_1434_; 
v_name_1426_ = lean_ctor_get(v_fst_1409_, 0);
lean_inc(v_name_1426_);
v_names_1427_ = lean_ctor_get(v_snd_1421_, 0);
v_levels_1428_ = lean_ctor_get(v_snd_1421_, 1);
v_exprs_1429_ = lean_ctor_get(v_snd_1421_, 2);
v_constMap_1430_ = lean_ctor_get(v_snd_1421_, 3);
v_constOrder_1431_ = lean_ctor_get(v_snd_1421_, 4);
v_lineNo_1432_ = lean_ctor_get(v_snd_1421_, 5);
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 6, v_fst_1414_);
lean_ctor_set(v___x_1405_, 5, v_numMinors_1399_);
lean_ctor_set(v___x_1405_, 4, v_numMotives_1400_);
lean_ctor_set(v___x_1405_, 3, v_numIndices_1398_);
lean_ctor_set(v___x_1405_, 2, v_numParams_1401_);
lean_ctor_set(v___x_1405_, 1, v_fst_1422_);
lean_ctor_set(v___x_1405_, 0, v_fst_1409_);
v___x_1434_ = v___x_1405_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1458_; 
v_reuseFailAlloc_1458_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1458_, 0, v_fst_1409_);
lean_ctor_set(v_reuseFailAlloc_1458_, 1, v_fst_1422_);
lean_ctor_set(v_reuseFailAlloc_1458_, 2, v_numParams_1401_);
lean_ctor_set(v_reuseFailAlloc_1458_, 3, v_numIndices_1398_);
lean_ctor_set(v_reuseFailAlloc_1458_, 4, v_numMotives_1400_);
lean_ctor_set(v_reuseFailAlloc_1458_, 5, v_numMinors_1399_);
lean_ctor_set(v_reuseFailAlloc_1458_, 6, v_fst_1414_);
v___x_1434_ = v_reuseFailAlloc_1458_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1435_; lean_object* v_names_1437_; lean_object* v_levels_1438_; lean_object* v_exprs_1439_; lean_object* v_constMap_1440_; lean_object* v_constOrder_1441_; lean_object* v_lineNo_1442_; uint8_t v___x_1453_; 
lean_ctor_set_uint8(v___x_1434_, sizeof(void*)*7, v_k_1397_);
lean_ctor_set_uint8(v___x_1434_, sizeof(void*)*7 + 1, v_isUnsafe_1396_);
v___x_1435_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1435_, 0, v___x_1434_);
v___x_1453_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1430_, v_name_1426_);
if (v___x_1453_ == 0)
{
lean_inc(v_lineNo_1432_);
lean_inc_ref(v_constOrder_1431_);
lean_inc_ref(v_constMap_1430_);
lean_inc_ref(v_exprs_1429_);
lean_inc_ref(v_levels_1428_);
lean_inc_ref(v_names_1427_);
lean_dec(v_snd_1421_);
v_names_1437_ = v_names_1427_;
v_levels_1438_ = v_levels_1428_;
v_exprs_1439_ = v_exprs_1429_;
v_constMap_1440_ = v_constMap_1430_;
v_constOrder_1441_ = v_constOrder_1431_;
v_lineNo_1442_ = v_lineNo_1432_;
goto v___jp_1436_;
}
else
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; 
lean_dec_ref_known(v___x_1435_, 1);
lean_del_object(v___x_1424_);
lean_del_object(v___x_1419_);
v___x_1454_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1455_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1426_, v___x_1453_);
v___x_1456_ = lean_string_append(v___x_1454_, v___x_1455_);
lean_dec_ref(v___x_1455_);
v___x_1457_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1456_, v_snd_1421_);
lean_dec(v_snd_1421_);
lean_dec_ref(v___x_1456_);
return v___x_1457_;
}
v___jp_1436_:
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1448_; 
v___x_1443_ = lean_box(0);
lean_inc(v_name_1426_);
v___x_1444_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1440_, v_name_1426_, v___x_1435_);
v___x_1445_ = lean_array_push(v_constOrder_1441_, v_name_1426_);
v___x_1446_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1446_, 0, v_names_1437_);
lean_ctor_set(v___x_1446_, 1, v_levels_1438_);
lean_ctor_set(v___x_1446_, 2, v_exprs_1439_);
lean_ctor_set(v___x_1446_, 3, v___x_1444_);
lean_ctor_set(v___x_1446_, 4, v___x_1445_);
lean_ctor_set(v___x_1446_, 5, v_lineNo_1442_);
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 1, v___x_1446_);
lean_ctor_set(v___x_1424_, 0, v___x_1443_);
v___x_1448_ = v___x_1424_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v___x_1443_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v___x_1446_);
v___x_1448_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
lean_object* v___x_1450_; 
if (v_isShared_1420_ == 0)
{
lean_ctor_set(v___x_1419_, 0, v___x_1448_);
v___x_1450_ = v___x_1419_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v___x_1448_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1461_; lean_object* v___x_1463_; uint8_t v_isShared_1464_; uint8_t v_isSharedCheck_1468_; 
lean_dec(v_fst_1414_);
lean_dec(v_fst_1409_);
lean_del_object(v___x_1405_);
lean_dec(v_numParams_1401_);
lean_dec(v_numMotives_1400_);
lean_dec(v_numMinors_1399_);
lean_dec(v_numIndices_1398_);
v_a_1461_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1468_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1463_ = v___x_1416_;
v_isShared_1464_ = v_isSharedCheck_1468_;
goto v_resetjp_1462_;
}
else
{
lean_inc(v_a_1461_);
lean_dec(v___x_1416_);
v___x_1463_ = lean_box(0);
v_isShared_1464_ = v_isSharedCheck_1468_;
goto v_resetjp_1462_;
}
v_resetjp_1462_:
{
lean_object* v___x_1466_; 
if (v_isShared_1464_ == 0)
{
v___x_1466_ = v___x_1463_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v_a_1461_);
v___x_1466_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
return v___x_1466_;
}
}
}
}
else
{
lean_object* v_a_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1476_; 
lean_dec(v_fst_1409_);
lean_del_object(v___x_1405_);
lean_dec(v_all_1403_);
lean_dec(v_numParams_1401_);
lean_dec(v_numMotives_1400_);
lean_dec(v_numMinors_1399_);
lean_dec(v_numIndices_1398_);
v_a_1469_ = lean_ctor_get(v___x_1412_, 0);
v_isSharedCheck_1476_ = !lean_is_exclusive(v___x_1412_);
if (v_isSharedCheck_1476_ == 0)
{
v___x_1471_ = v___x_1412_;
v_isShared_1472_ = v_isSharedCheck_1476_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_a_1469_);
lean_dec(v___x_1412_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1476_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1474_; 
if (v_isShared_1472_ == 0)
{
v___x_1474_ = v___x_1471_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v_a_1469_);
v___x_1474_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
return v___x_1474_;
}
}
}
}
else
{
lean_object* v_a_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1484_; 
lean_del_object(v___x_1405_);
lean_dec(v_all_1403_);
lean_dec(v_rules_1402_);
lean_dec(v_numParams_1401_);
lean_dec(v_numMotives_1400_);
lean_dec(v_numMinors_1399_);
lean_dec(v_numIndices_1398_);
v_a_1477_ = lean_ctor_get(v___x_1407_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v___x_1407_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1479_ = v___x_1407_;
v_isShared_1480_ = v_isSharedCheck_1484_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_a_1477_);
lean_dec(v___x_1407_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1484_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v___x_1482_; 
if (v_isShared_1480_ == 0)
{
v___x_1482_ = v___x_1479_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_a_1477_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec___boxed(lean_object* v_r_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_){
_start:
{
lean_object* v_res_1489_; 
v_res_1489_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_r_1486_, v_a_1487_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(lean_object* v_as_1490_, lean_object* v___y_1491_){
_start:
{
if (lean_obj_tag(v_as_1490_) == 0)
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1493_ = lean_box(0);
v___x_1494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1493_);
lean_ctor_set(v___x_1494_, 1, v___y_1491_);
v___x_1495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1495_, 0, v___x_1494_);
return v___x_1495_;
}
else
{
lean_object* v_head_1496_; lean_object* v_tail_1497_; lean_object* v___x_1498_; 
v_head_1496_ = lean_ctor_get(v_as_1490_, 0);
lean_inc(v_head_1496_);
v_tail_1497_ = lean_ctor_get(v_as_1490_, 1);
lean_inc(v_tail_1497_);
lean_dec_ref_known(v_as_1490_, 2);
v___x_1498_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_head_1496_, v___y_1491_);
if (lean_obj_tag(v___x_1498_) == 0)
{
lean_object* v_a_1499_; lean_object* v_snd_1500_; 
v_a_1499_ = lean_ctor_get(v___x_1498_, 0);
lean_inc(v_a_1499_);
lean_dec_ref_known(v___x_1498_, 1);
v_snd_1500_ = lean_ctor_get(v_a_1499_, 1);
lean_inc(v_snd_1500_);
lean_dec(v_a_1499_);
v_as_1490_ = v_tail_1497_;
v___y_1491_ = v_snd_1500_;
goto _start;
}
else
{
lean_dec(v_tail_1497_);
return v___x_1498_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1___boxed(lean_object* v_as_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_){
_start:
{
lean_object* v_res_1505_; 
v_res_1505_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_as_1502_, v___y_1503_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(lean_object* v_as_1506_, lean_object* v___y_1507_){
_start:
{
if (lean_obj_tag(v_as_1506_) == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1509_ = lean_box(0);
v___x_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1509_);
lean_ctor_set(v___x_1510_, 1, v___y_1507_);
v___x_1511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1510_);
return v___x_1511_;
}
else
{
lean_object* v_head_1512_; lean_object* v_tail_1513_; lean_object* v___x_1514_; 
v_head_1512_ = lean_ctor_get(v_as_1506_, 0);
lean_inc(v_head_1512_);
v_tail_1513_ = lean_ctor_get(v_as_1506_, 1);
lean_inc(v_tail_1513_);
lean_dec_ref_known(v_as_1506_, 2);
v___x_1514_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_head_1512_, v___y_1507_);
if (lean_obj_tag(v___x_1514_) == 0)
{
lean_object* v_a_1515_; lean_object* v_snd_1516_; 
v_a_1515_ = lean_ctor_get(v___x_1514_, 0);
lean_inc(v_a_1515_);
lean_dec_ref_known(v___x_1514_, 1);
v_snd_1516_ = lean_ctor_get(v_a_1515_, 1);
lean_inc(v_snd_1516_);
lean_dec(v_a_1515_);
v_as_1506_ = v_tail_1513_;
v___y_1507_ = v_snd_1516_;
goto _start;
}
else
{
lean_dec(v_tail_1513_);
return v___x_1514_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0___boxed(lean_object* v_as_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_){
_start:
{
lean_object* v_res_1521_; 
v_res_1521_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_as_1518_, v___y_1519_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(lean_object* v_as_1522_, lean_object* v___y_1523_){
_start:
{
if (lean_obj_tag(v_as_1522_) == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1525_ = lean_box(0);
v___x_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1525_);
lean_ctor_set(v___x_1526_, 1, v___y_1523_);
v___x_1527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
return v___x_1527_;
}
else
{
lean_object* v_head_1528_; lean_object* v_tail_1529_; lean_object* v___x_1530_; 
v_head_1528_ = lean_ctor_get(v_as_1522_, 0);
lean_inc(v_head_1528_);
v_tail_1529_ = lean_ctor_get(v_as_1522_, 1);
lean_inc(v_tail_1529_);
lean_dec_ref_known(v_as_1522_, 2);
v___x_1530_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_head_1528_, v___y_1523_);
if (lean_obj_tag(v___x_1530_) == 0)
{
lean_object* v_a_1531_; lean_object* v_snd_1532_; 
v_a_1531_ = lean_ctor_get(v___x_1530_, 0);
lean_inc(v_a_1531_);
lean_dec_ref_known(v___x_1530_, 1);
v_snd_1532_ = lean_ctor_get(v_a_1531_, 1);
lean_inc(v_snd_1532_);
lean_dec(v_a_1531_);
v_as_1522_ = v_tail_1529_;
v___y_1523_ = v_snd_1532_;
goto _start;
}
else
{
lean_dec(v_tail_1529_);
return v___x_1530_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2___boxed(lean_object* v_as_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v_res_1537_; 
v_res_1537_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_as_1534_, v___y_1535_);
return v_res_1537_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(lean_object* v_x_1547_, lean_object* v_a_1548_){
_start:
{
lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v_names_1553_; lean_object* v_levels_1554_; lean_object* v_exprs_1555_; lean_object* v_constMap_1556_; lean_object* v_constOrder_1557_; lean_object* v_lineNo_1558_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v_names_1568_; lean_object* v_levels_1569_; lean_object* v_exprs_1570_; lean_object* v_constMap_1571_; lean_object* v_constOrder_1572_; lean_object* v_lineNo_1573_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v_names_1583_; lean_object* v_levels_1584_; lean_object* v_exprs_1585_; lean_object* v_constMap_1586_; lean_object* v_constOrder_1587_; lean_object* v_lineNo_1588_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v_names_1598_; lean_object* v_levels_1599_; lean_object* v_exprs_1600_; lean_object* v_constMap_1601_; lean_object* v_constOrder_1602_; lean_object* v_lineNo_1603_; 
switch(lean_obj_tag(v_x_1547_))
{
case 0:
{
lean_object* v_cv_1610_; uint8_t v_isUnsafe_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1668_; 
v_cv_1610_ = lean_ctor_get(v_x_1547_, 0);
v_isUnsafe_1611_ = lean_ctor_get_uint8(v_x_1547_, sizeof(void*)*1);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_x_1547_);
if (v_isSharedCheck_1668_ == 0)
{
v___x_1613_ = v_x_1547_;
v_isShared_1614_ = v_isSharedCheck_1668_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_cv_1610_);
lean_dec(v_x_1547_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1668_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
lean_object* v___x_1615_; 
v___x_1615_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1610_, v_a_1548_);
if (lean_obj_tag(v___x_1615_) == 0)
{
lean_object* v_a_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1659_; 
v_a_1616_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1659_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1659_ == 0)
{
v___x_1618_ = v___x_1615_;
v_isShared_1619_ = v_isSharedCheck_1659_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_a_1616_);
lean_dec(v___x_1615_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1659_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v_fst_1620_; lean_object* v_snd_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1658_; 
v_fst_1620_ = lean_ctor_get(v_a_1616_, 0);
v_snd_1621_ = lean_ctor_get(v_a_1616_, 1);
v_isSharedCheck_1658_ = !lean_is_exclusive(v_a_1616_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1623_ = v_a_1616_;
v_isShared_1624_ = v_isSharedCheck_1658_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_snd_1621_);
lean_inc(v_fst_1620_);
lean_dec(v_a_1616_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1658_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v_name_1625_; lean_object* v_names_1626_; lean_object* v_levels_1627_; lean_object* v_exprs_1628_; lean_object* v_constMap_1629_; lean_object* v_constOrder_1630_; lean_object* v_lineNo_1631_; lean_object* v___x_1633_; 
v_name_1625_ = lean_ctor_get(v_fst_1620_, 0);
lean_inc(v_name_1625_);
v_names_1626_ = lean_ctor_get(v_snd_1621_, 0);
v_levels_1627_ = lean_ctor_get(v_snd_1621_, 1);
v_exprs_1628_ = lean_ctor_get(v_snd_1621_, 2);
v_constMap_1629_ = lean_ctor_get(v_snd_1621_, 3);
v_constOrder_1630_ = lean_ctor_get(v_snd_1621_, 4);
v_lineNo_1631_ = lean_ctor_get(v_snd_1621_, 5);
if (v_isShared_1614_ == 0)
{
lean_ctor_set(v___x_1613_, 0, v_fst_1620_);
v___x_1633_ = v___x_1613_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_fst_1620_);
lean_ctor_set_uint8(v_reuseFailAlloc_1657_, sizeof(void*)*1, v_isUnsafe_1611_);
v___x_1633_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
lean_object* v___x_1634_; lean_object* v_names_1636_; lean_object* v_levels_1637_; lean_object* v_exprs_1638_; lean_object* v_constMap_1639_; lean_object* v_constOrder_1640_; lean_object* v_lineNo_1641_; uint8_t v___x_1652_; 
v___x_1634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1634_, 0, v___x_1633_);
v___x_1652_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1629_, v_name_1625_);
if (v___x_1652_ == 0)
{
lean_inc(v_lineNo_1631_);
lean_inc_ref(v_constOrder_1630_);
lean_inc_ref(v_constMap_1629_);
lean_inc_ref(v_exprs_1628_);
lean_inc_ref(v_levels_1627_);
lean_inc_ref(v_names_1626_);
lean_dec(v_snd_1621_);
v_names_1636_ = v_names_1626_;
v_levels_1637_ = v_levels_1627_;
v_exprs_1638_ = v_exprs_1628_;
v_constMap_1639_ = v_constMap_1629_;
v_constOrder_1640_ = v_constOrder_1630_;
v_lineNo_1641_ = v_lineNo_1631_;
goto v___jp_1635_;
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
lean_dec_ref_known(v___x_1634_, 1);
lean_del_object(v___x_1623_);
lean_del_object(v___x_1618_);
v___x_1653_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1654_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1625_, v___x_1652_);
v___x_1655_ = lean_string_append(v___x_1653_, v___x_1654_);
lean_dec_ref(v___x_1654_);
v___x_1656_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1655_, v_snd_1621_);
lean_dec(v_snd_1621_);
lean_dec_ref(v___x_1655_);
return v___x_1656_;
}
v___jp_1635_:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1647_; 
v___x_1642_ = lean_box(0);
lean_inc(v_name_1625_);
v___x_1643_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1639_, v_name_1625_, v___x_1634_);
v___x_1644_ = lean_array_push(v_constOrder_1640_, v_name_1625_);
v___x_1645_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1645_, 0, v_names_1636_);
lean_ctor_set(v___x_1645_, 1, v_levels_1637_);
lean_ctor_set(v___x_1645_, 2, v_exprs_1638_);
lean_ctor_set(v___x_1645_, 3, v___x_1643_);
lean_ctor_set(v___x_1645_, 4, v___x_1644_);
lean_ctor_set(v___x_1645_, 5, v_lineNo_1641_);
if (v_isShared_1624_ == 0)
{
lean_ctor_set(v___x_1623_, 1, v___x_1645_);
lean_ctor_set(v___x_1623_, 0, v___x_1642_);
v___x_1647_ = v___x_1623_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1651_, 1, v___x_1645_);
v___x_1647_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
lean_object* v___x_1649_; 
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 0, v___x_1647_);
v___x_1649_ = v___x_1618_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v___x_1647_);
v___x_1649_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
return v___x_1649_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1667_; 
lean_del_object(v___x_1613_);
v_a_1660_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1667_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1667_ == 0)
{
v___x_1662_ = v___x_1615_;
v_isShared_1663_ = v_isSharedCheck_1667_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_a_1660_);
lean_dec(v___x_1615_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1667_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1665_; 
if (v_isShared_1663_ == 0)
{
v___x_1665_ = v___x_1662_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_a_1660_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
}
}
}
case 1:
{
lean_object* v_cv_1669_; lean_object* v_value_1670_; lean_object* v_hints_1671_; lean_object* v_safety_1672_; lean_object* v_all_1673_; lean_object* v___x_1674_; 
v_cv_1669_ = lean_ctor_get(v_x_1547_, 0);
lean_inc_ref(v_cv_1669_);
v_value_1670_ = lean_ctor_get(v_x_1547_, 1);
lean_inc(v_value_1670_);
v_hints_1671_ = lean_ctor_get(v_x_1547_, 2);
lean_inc(v_hints_1671_);
v_safety_1672_ = lean_ctor_get(v_x_1547_, 3);
lean_inc_ref(v_safety_1672_);
v_all_1673_ = lean_ctor_get(v_x_1547_, 4);
lean_inc(v_all_1673_);
lean_dec_ref_known(v_x_1547_, 5);
v___x_1674_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1669_, v_a_1548_);
if (lean_obj_tag(v___x_1674_) == 0)
{
lean_object* v_a_1675_; lean_object* v_fst_1676_; lean_object* v_snd_1677_; lean_object* v___y_1679_; uint8_t v___y_1680_; lean_object* v_fst_1681_; lean_object* v_snd_1682_; lean_object* v___y_1710_; uint8_t v_safety_1711_; lean_object* v___y_1712_; lean_object* v___y_1730_; 
v_a_1675_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_a_1675_);
lean_dec_ref_known(v___x_1674_, 1);
v_fst_1676_ = lean_ctor_get(v_a_1675_, 0);
lean_inc(v_fst_1676_);
v_snd_1677_ = lean_ctor_get(v_a_1675_, 1);
lean_inc(v_snd_1677_);
lean_dec(v_a_1675_);
switch(lean_obj_tag(v_hints_1671_))
{
case 0:
{
lean_object* v___x_1751_; 
v___x_1751_ = lean_box(1);
v___y_1730_ = v___x_1751_;
goto v___jp_1729_;
}
case 1:
{
lean_object* v___x_1752_; 
v___x_1752_ = lean_box(0);
v___y_1730_ = v___x_1752_;
goto v___jp_1729_;
}
default: 
{
lean_object* v_n_1753_; uint32_t v___x_1754_; lean_object* v___x_1755_; 
v_n_1753_ = lean_ctor_get(v_hints_1671_, 0);
lean_inc(v_n_1753_);
lean_dec_ref_known(v_hints_1671_, 1);
v___x_1754_ = lean_uint32_of_nat(v_n_1753_);
lean_dec(v_n_1753_);
v___x_1755_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_1755_, 0, v___x_1754_);
v___y_1730_ = v___x_1755_;
goto v___jp_1729_;
}
}
v___jp_1678_:
{
lean_object* v___x_1683_; 
v___x_1683_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1673_, v_snd_1682_);
if (lean_obj_tag(v___x_1683_) == 0)
{
lean_object* v_a_1684_; lean_object* v_snd_1685_; lean_object* v_fst_1686_; lean_object* v_name_1687_; lean_object* v_names_1688_; lean_object* v_levels_1689_; lean_object* v_exprs_1690_; lean_object* v_constMap_1691_; lean_object* v_constOrder_1692_; lean_object* v_lineNo_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; 
v_a_1684_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_a_1684_);
lean_dec_ref_known(v___x_1683_, 1);
v_snd_1685_ = lean_ctor_get(v_a_1684_, 1);
lean_inc(v_snd_1685_);
v_fst_1686_ = lean_ctor_get(v_a_1684_, 0);
lean_inc(v_fst_1686_);
lean_dec(v_a_1684_);
v_name_1687_ = lean_ctor_get(v_fst_1676_, 0);
lean_inc(v_name_1687_);
v_names_1688_ = lean_ctor_get(v_snd_1685_, 0);
v_levels_1689_ = lean_ctor_get(v_snd_1685_, 1);
v_exprs_1690_ = lean_ctor_get(v_snd_1685_, 2);
v_constMap_1691_ = lean_ctor_get(v_snd_1685_, 3);
v_constOrder_1692_ = lean_ctor_get(v_snd_1685_, 4);
v_lineNo_1693_ = lean_ctor_get(v_snd_1685_, 5);
v___x_1694_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1694_, 0, v_fst_1676_);
lean_ctor_set(v___x_1694_, 1, v_fst_1681_);
lean_ctor_set(v___x_1694_, 2, v___y_1679_);
lean_ctor_set(v___x_1694_, 3, v_fst_1686_);
lean_ctor_set_uint8(v___x_1694_, sizeof(void*)*4, v___y_1680_);
v___x_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1694_);
v___x_1696_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1691_, v_name_1687_);
if (v___x_1696_ == 0)
{
lean_inc(v_lineNo_1693_);
lean_inc_ref(v_constOrder_1692_);
lean_inc_ref(v_constMap_1691_);
lean_inc_ref(v_exprs_1690_);
lean_inc_ref(v_levels_1689_);
lean_inc_ref(v_names_1688_);
lean_dec(v_snd_1685_);
v___y_1581_ = v_name_1687_;
v___y_1582_ = v___x_1695_;
v_names_1583_ = v_names_1688_;
v_levels_1584_ = v_levels_1689_;
v_exprs_1585_ = v_exprs_1690_;
v_constMap_1586_ = v_constMap_1691_;
v_constOrder_1587_ = v_constOrder_1692_;
v_lineNo_1588_ = v_lineNo_1693_;
goto v___jp_1580_;
}
else
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_dec_ref_known(v___x_1695_, 1);
v___x_1697_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1698_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1687_, v___x_1696_);
v___x_1699_ = lean_string_append(v___x_1697_, v___x_1698_);
lean_dec_ref(v___x_1698_);
v___x_1700_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1699_, v_snd_1685_);
lean_dec(v_snd_1685_);
lean_dec_ref(v___x_1699_);
return v___x_1700_;
}
}
else
{
lean_object* v_a_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1708_; 
lean_dec_ref(v_fst_1681_);
lean_dec(v___y_1679_);
lean_dec(v_fst_1676_);
v_a_1701_ = lean_ctor_get(v___x_1683_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1683_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1703_ = v___x_1683_;
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_a_1701_);
lean_dec(v___x_1683_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1706_; 
if (v_isShared_1704_ == 0)
{
v___x_1706_ = v___x_1703_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_a_1701_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
}
}
v___jp_1709_:
{
lean_object* v_exprs_1713_; lean_object* v___x_1714_; uint8_t v___x_1715_; 
v_exprs_1713_ = lean_ctor_get(v___y_1712_, 2);
v___x_1714_ = lean_array_get_size(v_exprs_1713_);
v___x_1715_ = lean_nat_dec_lt(v_value_1670_, v___x_1714_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v_a_1720_; lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1727_; 
lean_dec(v___y_1710_);
lean_dec(v_fst_1676_);
lean_dec(v_all_1673_);
v___x_1716_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1717_ = l_Nat_reprFast(v_value_1670_);
lean_dec(v_value_1670_);
v___x_1718_ = lean_string_append(v___x_1716_, v___x_1717_);
lean_dec_ref(v___x_1717_);
v___x_1719_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1718_, v___y_1712_);
lean_dec_ref(v___y_1712_);
lean_dec_ref(v___x_1718_);
v_a_1720_ = lean_ctor_get(v___x_1719_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v___x_1719_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1722_ = v___x_1719_;
v_isShared_1723_ = v_isSharedCheck_1727_;
goto v_resetjp_1721_;
}
else
{
lean_inc(v_a_1720_);
lean_dec(v___x_1719_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1727_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v___x_1725_; 
if (v_isShared_1723_ == 0)
{
v___x_1725_ = v___x_1722_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v_a_1720_);
v___x_1725_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
return v___x_1725_;
}
}
}
else
{
lean_object* v___x_1728_; 
v___x_1728_ = lean_array_fget(v_exprs_1713_, v_value_1670_);
lean_dec(v_value_1670_);
v___y_1679_ = v___y_1710_;
v___y_1680_ = v_safety_1711_;
v_fst_1681_ = v___x_1728_;
v_snd_1682_ = v___y_1712_;
goto v___jp_1678_;
}
}
v___jp_1729_:
{
lean_object* v___x_1731_; uint8_t v___x_1732_; 
v___x_1731_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__0));
v___x_1732_ = lean_string_dec_eq(v_safety_1672_, v___x_1731_);
if (v___x_1732_ == 0)
{
lean_object* v___x_1733_; uint8_t v___x_1734_; 
v___x_1733_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__1));
v___x_1734_ = lean_string_dec_eq(v_safety_1672_, v___x_1733_);
if (v___x_1734_ == 0)
{
lean_object* v___x_1735_; uint8_t v___x_1736_; 
v___x_1735_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__2));
v___x_1736_ = lean_string_dec_eq(v_safety_1672_, v___x_1735_);
if (v___x_1736_ == 0)
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v_a_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1747_; 
lean_dec(v___y_1730_);
lean_dec(v_fst_1676_);
lean_dec(v_all_1673_);
lean_dec(v_value_1670_);
v___x_1737_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__3));
v___x_1738_ = lean_string_append(v___x_1737_, v_safety_1672_);
lean_dec_ref(v_safety_1672_);
v___x_1739_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1738_, v_snd_1677_);
lean_dec(v_snd_1677_);
lean_dec_ref(v___x_1738_);
v_a_1740_ = lean_ctor_get(v___x_1739_, 0);
v_isSharedCheck_1747_ = !lean_is_exclusive(v___x_1739_);
if (v_isSharedCheck_1747_ == 0)
{
v___x_1742_ = v___x_1739_;
v_isShared_1743_ = v_isSharedCheck_1747_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_a_1740_);
lean_dec(v___x_1739_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1747_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v___x_1745_; 
if (v_isShared_1743_ == 0)
{
v___x_1745_ = v___x_1742_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v_a_1740_);
v___x_1745_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
return v___x_1745_;
}
}
}
else
{
uint8_t v___x_1748_; 
lean_dec_ref(v_safety_1672_);
v___x_1748_ = 2;
v___y_1710_ = v___y_1730_;
v_safety_1711_ = v___x_1748_;
v___y_1712_ = v_snd_1677_;
goto v___jp_1709_;
}
}
else
{
uint8_t v___x_1749_; 
lean_dec_ref(v_safety_1672_);
v___x_1749_ = 1;
v___y_1710_ = v___y_1730_;
v_safety_1711_ = v___x_1749_;
v___y_1712_ = v_snd_1677_;
goto v___jp_1709_;
}
}
else
{
uint8_t v___x_1750_; 
lean_dec_ref(v_safety_1672_);
v___x_1750_ = 0;
v___y_1710_ = v___y_1730_;
v_safety_1711_ = v___x_1750_;
v___y_1712_ = v_snd_1677_;
goto v___jp_1709_;
}
}
}
else
{
lean_object* v_a_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1763_; 
lean_dec(v_all_1673_);
lean_dec_ref(v_safety_1672_);
lean_dec(v_hints_1671_);
lean_dec(v_value_1670_);
v_a_1756_ = lean_ctor_get(v___x_1674_, 0);
v_isSharedCheck_1763_ = !lean_is_exclusive(v___x_1674_);
if (v_isSharedCheck_1763_ == 0)
{
v___x_1758_ = v___x_1674_;
v_isShared_1759_ = v_isSharedCheck_1763_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_a_1756_);
lean_dec(v___x_1674_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1763_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
lean_object* v___x_1761_; 
if (v_isShared_1759_ == 0)
{
v___x_1761_ = v___x_1758_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v_a_1756_);
v___x_1761_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
return v___x_1761_;
}
}
}
}
case 2:
{
lean_object* v_cv_1764_; lean_object* v_value_1765_; lean_object* v_all_1766_; lean_object* v___x_1768_; uint8_t v_isShared_1769_; uint8_t v_isSharedCheck_1829_; 
v_cv_1764_ = lean_ctor_get(v_x_1547_, 0);
v_value_1765_ = lean_ctor_get(v_x_1547_, 1);
v_all_1766_ = lean_ctor_get(v_x_1547_, 2);
v_isSharedCheck_1829_ = !lean_is_exclusive(v_x_1547_);
if (v_isSharedCheck_1829_ == 0)
{
v___x_1768_ = v_x_1547_;
v_isShared_1769_ = v_isSharedCheck_1829_;
goto v_resetjp_1767_;
}
else
{
lean_inc(v_all_1766_);
lean_inc(v_value_1765_);
lean_inc(v_cv_1764_);
lean_dec(v_x_1547_);
v___x_1768_ = lean_box(0);
v_isShared_1769_ = v_isSharedCheck_1829_;
goto v_resetjp_1767_;
}
v_resetjp_1767_:
{
lean_object* v___x_1770_; 
v___x_1770_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1764_, v_a_1548_);
if (lean_obj_tag(v___x_1770_) == 0)
{
lean_object* v_a_1771_; lean_object* v_fst_1772_; lean_object* v_snd_1773_; lean_object* v_fst_1775_; lean_object* v_snd_1776_; lean_object* v_exprs_1805_; lean_object* v___x_1806_; uint8_t v___x_1807_; 
v_a_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_a_1771_);
lean_dec_ref_known(v___x_1770_, 1);
v_fst_1772_ = lean_ctor_get(v_a_1771_, 0);
lean_inc(v_fst_1772_);
v_snd_1773_ = lean_ctor_get(v_a_1771_, 1);
lean_inc(v_snd_1773_);
lean_dec(v_a_1771_);
v_exprs_1805_ = lean_ctor_get(v_snd_1773_, 2);
v___x_1806_ = lean_array_get_size(v_exprs_1805_);
v___x_1807_ = lean_nat_dec_lt(v_value_1765_, v___x_1806_);
if (v___x_1807_ == 0)
{
lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v_a_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1819_; 
lean_dec(v_fst_1772_);
lean_del_object(v___x_1768_);
lean_dec(v_all_1766_);
v___x_1808_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1809_ = l_Nat_reprFast(v_value_1765_);
lean_dec(v_value_1765_);
v___x_1810_ = lean_string_append(v___x_1808_, v___x_1809_);
lean_dec_ref(v___x_1809_);
v___x_1811_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1810_, v_snd_1773_);
lean_dec(v_snd_1773_);
lean_dec_ref(v___x_1810_);
v_a_1812_ = lean_ctor_get(v___x_1811_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1811_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1814_ = v___x_1811_;
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_a_1812_);
lean_dec(v___x_1811_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1817_; 
if (v_isShared_1815_ == 0)
{
v___x_1817_ = v___x_1814_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1812_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
else
{
lean_object* v___x_1820_; 
v___x_1820_ = lean_array_fget(v_exprs_1805_, v_value_1765_);
lean_dec(v_value_1765_);
v_fst_1775_ = v___x_1820_;
v_snd_1776_ = v_snd_1773_;
goto v___jp_1774_;
}
v___jp_1774_:
{
lean_object* v___x_1777_; 
v___x_1777_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1766_, v_snd_1776_);
if (lean_obj_tag(v___x_1777_) == 0)
{
lean_object* v_a_1778_; lean_object* v_snd_1779_; lean_object* v_fst_1780_; lean_object* v_name_1781_; lean_object* v_names_1782_; lean_object* v_levels_1783_; lean_object* v_exprs_1784_; lean_object* v_constMap_1785_; lean_object* v_constOrder_1786_; lean_object* v_lineNo_1787_; lean_object* v___x_1789_; 
v_a_1778_ = lean_ctor_get(v___x_1777_, 0);
lean_inc(v_a_1778_);
lean_dec_ref_known(v___x_1777_, 1);
v_snd_1779_ = lean_ctor_get(v_a_1778_, 1);
lean_inc(v_snd_1779_);
v_fst_1780_ = lean_ctor_get(v_a_1778_, 0);
lean_inc(v_fst_1780_);
lean_dec(v_a_1778_);
v_name_1781_ = lean_ctor_get(v_fst_1772_, 0);
lean_inc(v_name_1781_);
v_names_1782_ = lean_ctor_get(v_snd_1779_, 0);
v_levels_1783_ = lean_ctor_get(v_snd_1779_, 1);
v_exprs_1784_ = lean_ctor_get(v_snd_1779_, 2);
v_constMap_1785_ = lean_ctor_get(v_snd_1779_, 3);
v_constOrder_1786_ = lean_ctor_get(v_snd_1779_, 4);
v_lineNo_1787_ = lean_ctor_get(v_snd_1779_, 5);
if (v_isShared_1769_ == 0)
{
lean_ctor_set_tag(v___x_1768_, 0);
lean_ctor_set(v___x_1768_, 2, v_fst_1780_);
lean_ctor_set(v___x_1768_, 1, v_fst_1775_);
lean_ctor_set(v___x_1768_, 0, v_fst_1772_);
v___x_1789_ = v___x_1768_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v_fst_1772_);
lean_ctor_set(v_reuseFailAlloc_1796_, 1, v_fst_1775_);
lean_ctor_set(v_reuseFailAlloc_1796_, 2, v_fst_1780_);
v___x_1789_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
lean_object* v___x_1790_; uint8_t v___x_1791_; 
v___x_1790_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1789_);
v___x_1791_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1785_, v_name_1781_);
if (v___x_1791_ == 0)
{
lean_inc(v_lineNo_1787_);
lean_inc_ref(v_constOrder_1786_);
lean_inc_ref(v_constMap_1785_);
lean_inc_ref(v_exprs_1784_);
lean_inc_ref(v_levels_1783_);
lean_inc_ref(v_names_1782_);
lean_dec(v_snd_1779_);
v___y_1566_ = v_name_1781_;
v___y_1567_ = v___x_1790_;
v_names_1568_ = v_names_1782_;
v_levels_1569_ = v_levels_1783_;
v_exprs_1570_ = v_exprs_1784_;
v_constMap_1571_ = v_constMap_1785_;
v_constOrder_1572_ = v_constOrder_1786_;
v_lineNo_1573_ = v_lineNo_1787_;
goto v___jp_1565_;
}
else
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
lean_dec_ref_known(v___x_1790_, 1);
v___x_1792_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1793_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1781_, v___x_1791_);
v___x_1794_ = lean_string_append(v___x_1792_, v___x_1793_);
lean_dec_ref(v___x_1793_);
v___x_1795_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1794_, v_snd_1779_);
lean_dec(v_snd_1779_);
lean_dec_ref(v___x_1794_);
return v___x_1795_;
}
}
}
else
{
lean_object* v_a_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1804_; 
lean_dec_ref(v_fst_1775_);
lean_dec(v_fst_1772_);
lean_del_object(v___x_1768_);
v_a_1797_ = lean_ctor_get(v___x_1777_, 0);
v_isSharedCheck_1804_ = !lean_is_exclusive(v___x_1777_);
if (v_isSharedCheck_1804_ == 0)
{
v___x_1799_ = v___x_1777_;
v_isShared_1800_ = v_isSharedCheck_1804_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_a_1797_);
lean_dec(v___x_1777_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1804_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v___x_1802_; 
if (v_isShared_1800_ == 0)
{
v___x_1802_ = v___x_1799_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v_a_1797_);
v___x_1802_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
return v___x_1802_;
}
}
}
}
}
else
{
lean_object* v_a_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1828_; 
lean_del_object(v___x_1768_);
lean_dec(v_all_1766_);
lean_dec(v_value_1765_);
v_a_1821_ = lean_ctor_get(v___x_1770_, 0);
v_isSharedCheck_1828_ = !lean_is_exclusive(v___x_1770_);
if (v_isSharedCheck_1828_ == 0)
{
v___x_1823_ = v___x_1770_;
v_isShared_1824_ = v_isSharedCheck_1828_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_a_1821_);
lean_dec(v___x_1770_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1828_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v___x_1826_; 
if (v_isShared_1824_ == 0)
{
v___x_1826_ = v___x_1823_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v_a_1821_);
v___x_1826_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
return v___x_1826_;
}
}
}
}
}
case 3:
{
lean_object* v_cv_1830_; lean_object* v_value_1831_; uint8_t v_isUnsafe_1832_; lean_object* v_all_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1896_; 
v_cv_1830_ = lean_ctor_get(v_x_1547_, 0);
v_value_1831_ = lean_ctor_get(v_x_1547_, 1);
v_isUnsafe_1832_ = lean_ctor_get_uint8(v_x_1547_, sizeof(void*)*3);
v_all_1833_ = lean_ctor_get(v_x_1547_, 2);
v_isSharedCheck_1896_ = !lean_is_exclusive(v_x_1547_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1835_ = v_x_1547_;
v_isShared_1836_ = v_isSharedCheck_1896_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_all_1833_);
lean_inc(v_value_1831_);
lean_inc(v_cv_1830_);
lean_dec(v_x_1547_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1896_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v___x_1837_; 
v___x_1837_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1830_, v_a_1548_);
if (lean_obj_tag(v___x_1837_) == 0)
{
lean_object* v_a_1838_; lean_object* v_fst_1839_; lean_object* v_snd_1840_; lean_object* v_fst_1842_; lean_object* v_snd_1843_; lean_object* v_exprs_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; 
v_a_1838_ = lean_ctor_get(v___x_1837_, 0);
lean_inc(v_a_1838_);
lean_dec_ref_known(v___x_1837_, 1);
v_fst_1839_ = lean_ctor_get(v_a_1838_, 0);
lean_inc(v_fst_1839_);
v_snd_1840_ = lean_ctor_get(v_a_1838_, 1);
lean_inc(v_snd_1840_);
lean_dec(v_a_1838_);
v_exprs_1872_ = lean_ctor_get(v_snd_1840_, 2);
v___x_1873_ = lean_array_get_size(v_exprs_1872_);
v___x_1874_ = lean_nat_dec_lt(v_value_1831_, v___x_1873_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v_a_1879_; lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1886_; 
lean_dec(v_fst_1839_);
lean_del_object(v___x_1835_);
lean_dec(v_all_1833_);
v___x_1875_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1876_ = l_Nat_reprFast(v_value_1831_);
lean_dec(v_value_1831_);
v___x_1877_ = lean_string_append(v___x_1875_, v___x_1876_);
lean_dec_ref(v___x_1876_);
v___x_1878_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1877_, v_snd_1840_);
lean_dec(v_snd_1840_);
lean_dec_ref(v___x_1877_);
v_a_1879_ = lean_ctor_get(v___x_1878_, 0);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1878_);
if (v_isSharedCheck_1886_ == 0)
{
v___x_1881_ = v___x_1878_;
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
else
{
lean_inc(v_a_1879_);
lean_dec(v___x_1878_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v___x_1884_; 
if (v_isShared_1882_ == 0)
{
v___x_1884_ = v___x_1881_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v_a_1879_);
v___x_1884_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
return v___x_1884_;
}
}
}
else
{
lean_object* v___x_1887_; 
v___x_1887_ = lean_array_fget(v_exprs_1872_, v_value_1831_);
lean_dec(v_value_1831_);
v_fst_1842_ = v___x_1887_;
v_snd_1843_ = v_snd_1840_;
goto v___jp_1841_;
}
v___jp_1841_:
{
lean_object* v___x_1844_; 
v___x_1844_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1833_, v_snd_1843_);
if (lean_obj_tag(v___x_1844_) == 0)
{
lean_object* v_a_1845_; lean_object* v_snd_1846_; lean_object* v_fst_1847_; lean_object* v_name_1848_; lean_object* v_names_1849_; lean_object* v_levels_1850_; lean_object* v_exprs_1851_; lean_object* v_constMap_1852_; lean_object* v_constOrder_1853_; lean_object* v_lineNo_1854_; lean_object* v___x_1856_; 
v_a_1845_ = lean_ctor_get(v___x_1844_, 0);
lean_inc(v_a_1845_);
lean_dec_ref_known(v___x_1844_, 1);
v_snd_1846_ = lean_ctor_get(v_a_1845_, 1);
lean_inc(v_snd_1846_);
v_fst_1847_ = lean_ctor_get(v_a_1845_, 0);
lean_inc(v_fst_1847_);
lean_dec(v_a_1845_);
v_name_1848_ = lean_ctor_get(v_fst_1839_, 0);
lean_inc(v_name_1848_);
v_names_1849_ = lean_ctor_get(v_snd_1846_, 0);
v_levels_1850_ = lean_ctor_get(v_snd_1846_, 1);
v_exprs_1851_ = lean_ctor_get(v_snd_1846_, 2);
v_constMap_1852_ = lean_ctor_get(v_snd_1846_, 3);
v_constOrder_1853_ = lean_ctor_get(v_snd_1846_, 4);
v_lineNo_1854_ = lean_ctor_get(v_snd_1846_, 5);
if (v_isShared_1836_ == 0)
{
lean_ctor_set_tag(v___x_1835_, 0);
lean_ctor_set(v___x_1835_, 2, v_fst_1847_);
lean_ctor_set(v___x_1835_, 1, v_fst_1842_);
lean_ctor_set(v___x_1835_, 0, v_fst_1839_);
v___x_1856_ = v___x_1835_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v_fst_1839_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v_fst_1842_);
lean_ctor_set(v_reuseFailAlloc_1863_, 2, v_fst_1847_);
lean_ctor_set_uint8(v_reuseFailAlloc_1863_, sizeof(void*)*3, v_isUnsafe_1832_);
v___x_1856_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
lean_object* v___x_1857_; uint8_t v___x_1858_; 
v___x_1857_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1856_);
v___x_1858_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1852_, v_name_1848_);
if (v___x_1858_ == 0)
{
lean_inc(v_lineNo_1854_);
lean_inc_ref(v_constOrder_1853_);
lean_inc_ref(v_constMap_1852_);
lean_inc_ref(v_exprs_1851_);
lean_inc_ref(v_levels_1850_);
lean_inc_ref(v_names_1849_);
lean_dec(v_snd_1846_);
v___y_1596_ = v___x_1857_;
v___y_1597_ = v_name_1848_;
v_names_1598_ = v_names_1849_;
v_levels_1599_ = v_levels_1850_;
v_exprs_1600_ = v_exprs_1851_;
v_constMap_1601_ = v_constMap_1852_;
v_constOrder_1602_ = v_constOrder_1853_;
v_lineNo_1603_ = v_lineNo_1854_;
goto v___jp_1595_;
}
else
{
lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
lean_dec_ref_known(v___x_1857_, 1);
v___x_1859_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1860_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1848_, v___x_1858_);
v___x_1861_ = lean_string_append(v___x_1859_, v___x_1860_);
lean_dec_ref(v___x_1860_);
v___x_1862_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1861_, v_snd_1846_);
lean_dec(v_snd_1846_);
lean_dec_ref(v___x_1861_);
return v___x_1862_;
}
}
}
else
{
lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1871_; 
lean_dec_ref(v_fst_1842_);
lean_dec(v_fst_1839_);
lean_del_object(v___x_1835_);
v_a_1864_ = lean_ctor_get(v___x_1844_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v___x_1844_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1866_ = v___x_1844_;
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_dec(v___x_1844_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1869_; 
if (v_isShared_1867_ == 0)
{
v___x_1869_ = v___x_1866_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_a_1864_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
}
}
}
else
{
lean_object* v_a_1888_; lean_object* v___x_1890_; uint8_t v_isShared_1891_; uint8_t v_isSharedCheck_1895_; 
lean_del_object(v___x_1835_);
lean_dec(v_all_1833_);
lean_dec(v_value_1831_);
v_a_1888_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1895_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1895_ == 0)
{
v___x_1890_ = v___x_1837_;
v_isShared_1891_ = v_isSharedCheck_1895_;
goto v_resetjp_1889_;
}
else
{
lean_inc(v_a_1888_);
lean_dec(v___x_1837_);
v___x_1890_ = lean_box(0);
v_isShared_1891_ = v_isSharedCheck_1895_;
goto v_resetjp_1889_;
}
v_resetjp_1889_:
{
lean_object* v___x_1893_; 
if (v_isShared_1891_ == 0)
{
v___x_1893_ = v___x_1890_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v_a_1888_);
v___x_1893_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
return v___x_1893_;
}
}
}
}
}
case 4:
{
lean_object* v_cv_1897_; lean_object* v_kind_1898_; lean_object* v___x_1899_; 
v_cv_1897_ = lean_ctor_get(v_x_1547_, 0);
lean_inc_ref(v_cv_1897_);
v_kind_1898_ = lean_ctor_get(v_x_1547_, 1);
lean_inc_ref(v_kind_1898_);
lean_dec_ref_known(v_x_1547_, 2);
v___x_1899_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1897_, v_a_1548_);
if (lean_obj_tag(v___x_1899_) == 0)
{
lean_object* v_a_1900_; lean_object* v_fst_1901_; lean_object* v_snd_1902_; uint8_t v_kind_1904_; lean_object* v___y_1905_; lean_object* v___x_1920_; uint8_t v___x_1921_; 
v_a_1900_ = lean_ctor_get(v___x_1899_, 0);
lean_inc(v_a_1900_);
lean_dec_ref_known(v___x_1899_, 1);
v_fst_1901_ = lean_ctor_get(v_a_1900_, 0);
lean_inc(v_fst_1901_);
v_snd_1902_ = lean_ctor_get(v_a_1900_, 1);
lean_inc(v_snd_1902_);
lean_dec(v_a_1900_);
v___x_1920_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__4));
v___x_1921_ = lean_string_dec_eq(v_kind_1898_, v___x_1920_);
if (v___x_1921_ == 0)
{
lean_object* v___x_1922_; uint8_t v___x_1923_; 
v___x_1922_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__5));
v___x_1923_ = lean_string_dec_eq(v_kind_1898_, v___x_1922_);
if (v___x_1923_ == 0)
{
lean_object* v___x_1924_; uint8_t v___x_1925_; 
v___x_1924_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__6));
v___x_1925_ = lean_string_dec_eq(v_kind_1898_, v___x_1924_);
if (v___x_1925_ == 0)
{
lean_object* v___x_1926_; uint8_t v___x_1927_; 
v___x_1926_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__7));
v___x_1927_ = lean_string_dec_eq(v_kind_1898_, v___x_1926_);
if (v___x_1927_ == 0)
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v_a_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1938_; 
lean_dec(v_fst_1901_);
v___x_1928_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__8));
v___x_1929_ = lean_string_append(v___x_1928_, v_kind_1898_);
lean_dec_ref(v_kind_1898_);
v___x_1930_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1929_, v_snd_1902_);
lean_dec(v_snd_1902_);
lean_dec_ref(v___x_1929_);
v_a_1931_ = lean_ctor_get(v___x_1930_, 0);
v_isSharedCheck_1938_ = !lean_is_exclusive(v___x_1930_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1933_ = v___x_1930_;
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_a_1931_);
lean_dec(v___x_1930_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v___x_1936_; 
if (v_isShared_1934_ == 0)
{
v___x_1936_ = v___x_1933_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v_a_1931_);
v___x_1936_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
return v___x_1936_;
}
}
}
else
{
uint8_t v___x_1939_; 
lean_dec_ref(v_kind_1898_);
v___x_1939_ = 3;
v_kind_1904_ = v___x_1939_;
v___y_1905_ = v_snd_1902_;
goto v___jp_1903_;
}
}
else
{
uint8_t v___x_1940_; 
lean_dec_ref(v_kind_1898_);
v___x_1940_ = 2;
v_kind_1904_ = v___x_1940_;
v___y_1905_ = v_snd_1902_;
goto v___jp_1903_;
}
}
else
{
uint8_t v___x_1941_; 
lean_dec_ref(v_kind_1898_);
v___x_1941_ = 1;
v_kind_1904_ = v___x_1941_;
v___y_1905_ = v_snd_1902_;
goto v___jp_1903_;
}
}
else
{
uint8_t v___x_1942_; 
lean_dec_ref(v_kind_1898_);
v___x_1942_ = 0;
v_kind_1904_ = v___x_1942_;
v___y_1905_ = v_snd_1902_;
goto v___jp_1903_;
}
v___jp_1903_:
{
lean_object* v_name_1906_; lean_object* v_names_1907_; lean_object* v_levels_1908_; lean_object* v_exprs_1909_; lean_object* v_constMap_1910_; lean_object* v_constOrder_1911_; lean_object* v_lineNo_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; uint8_t v___x_1915_; 
v_name_1906_ = lean_ctor_get(v_fst_1901_, 0);
lean_inc(v_name_1906_);
v_names_1907_ = lean_ctor_get(v___y_1905_, 0);
v_levels_1908_ = lean_ctor_get(v___y_1905_, 1);
v_exprs_1909_ = lean_ctor_get(v___y_1905_, 2);
v_constMap_1910_ = lean_ctor_get(v___y_1905_, 3);
v_constOrder_1911_ = lean_ctor_get(v___y_1905_, 4);
v_lineNo_1912_ = lean_ctor_get(v___y_1905_, 5);
v___x_1913_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1913_, 0, v_fst_1901_);
lean_ctor_set_uint8(v___x_1913_, sizeof(void*)*1, v_kind_1904_);
v___x_1914_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1913_);
v___x_1915_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1910_, v_name_1906_);
if (v___x_1915_ == 0)
{
lean_inc(v_lineNo_1912_);
lean_inc_ref(v_constOrder_1911_);
lean_inc_ref(v_constMap_1910_);
lean_inc_ref(v_exprs_1909_);
lean_inc_ref(v_levels_1908_);
lean_inc_ref(v_names_1907_);
lean_dec_ref(v___y_1905_);
v___y_1551_ = v_name_1906_;
v___y_1552_ = v___x_1914_;
v_names_1553_ = v_names_1907_;
v_levels_1554_ = v_levels_1908_;
v_exprs_1555_ = v_exprs_1909_;
v_constMap_1556_ = v_constMap_1910_;
v_constOrder_1557_ = v_constOrder_1911_;
v_lineNo_1558_ = v_lineNo_1912_;
goto v___jp_1550_;
}
else
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
lean_dec_ref_known(v___x_1914_, 1);
v___x_1916_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1917_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1906_, v___x_1915_);
v___x_1918_ = lean_string_append(v___x_1916_, v___x_1917_);
lean_dec_ref(v___x_1917_);
v___x_1919_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1918_, v___y_1905_);
lean_dec_ref(v___y_1905_);
lean_dec_ref(v___x_1918_);
return v___x_1919_;
}
}
}
else
{
lean_object* v_a_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1950_; 
lean_dec_ref(v_kind_1898_);
v_a_1943_ = lean_ctor_get(v___x_1899_, 0);
v_isSharedCheck_1950_ = !lean_is_exclusive(v___x_1899_);
if (v_isSharedCheck_1950_ == 0)
{
v___x_1945_ = v___x_1899_;
v_isShared_1946_ = v_isSharedCheck_1950_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_a_1943_);
lean_dec(v___x_1899_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1950_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v___x_1948_; 
if (v_isShared_1946_ == 0)
{
v___x_1948_ = v___x_1945_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v_a_1943_);
v___x_1948_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
return v___x_1948_;
}
}
}
}
default: 
{
lean_object* v_types_1951_; lean_object* v_ctors_1952_; lean_object* v_recs_1953_; lean_object* v___x_1954_; 
v_types_1951_ = lean_ctor_get(v_x_1547_, 0);
lean_inc(v_types_1951_);
v_ctors_1952_ = lean_ctor_get(v_x_1547_, 1);
lean_inc(v_ctors_1952_);
v_recs_1953_ = lean_ctor_get(v_x_1547_, 2);
lean_inc(v_recs_1953_);
lean_dec_ref_known(v_x_1547_, 3);
v___x_1954_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_types_1951_, v_a_1548_);
if (lean_obj_tag(v___x_1954_) == 0)
{
lean_object* v_a_1955_; lean_object* v_snd_1956_; lean_object* v___x_1957_; 
v_a_1955_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_a_1955_);
lean_dec_ref_known(v___x_1954_, 1);
v_snd_1956_ = lean_ctor_get(v_a_1955_, 1);
lean_inc(v_snd_1956_);
lean_dec(v_a_1955_);
v___x_1957_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_ctors_1952_, v_snd_1956_);
if (lean_obj_tag(v___x_1957_) == 0)
{
lean_object* v_a_1958_; lean_object* v_snd_1959_; lean_object* v___x_1960_; 
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v___x_1957_, 1);
v_snd_1959_ = lean_ctor_get(v_a_1958_, 1);
lean_inc(v_snd_1959_);
lean_dec(v_a_1958_);
v___x_1960_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_recs_1953_, v_snd_1959_);
return v___x_1960_;
}
else
{
lean_dec(v_recs_1953_);
return v___x_1957_;
}
}
else
{
lean_dec(v_recs_1953_);
lean_dec(v_ctors_1952_);
return v___x_1954_;
}
}
}
v___jp_1550_:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1559_ = lean_box(0);
lean_inc(v___y_1551_);
v___x_1560_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1556_, v___y_1551_, v___y_1552_);
v___x_1561_ = lean_array_push(v_constOrder_1557_, v___y_1551_);
v___x_1562_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1562_, 0, v_names_1553_);
lean_ctor_set(v___x_1562_, 1, v_levels_1554_);
lean_ctor_set(v___x_1562_, 2, v_exprs_1555_);
lean_ctor_set(v___x_1562_, 3, v___x_1560_);
lean_ctor_set(v___x_1562_, 4, v___x_1561_);
lean_ctor_set(v___x_1562_, 5, v_lineNo_1558_);
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1559_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
return v___x_1564_;
}
v___jp_1565_:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
v___x_1574_ = lean_box(0);
lean_inc(v___y_1566_);
v___x_1575_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1571_, v___y_1566_, v___y_1567_);
v___x_1576_ = lean_array_push(v_constOrder_1572_, v___y_1566_);
v___x_1577_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1577_, 0, v_names_1568_);
lean_ctor_set(v___x_1577_, 1, v_levels_1569_);
lean_ctor_set(v___x_1577_, 2, v_exprs_1570_);
lean_ctor_set(v___x_1577_, 3, v___x_1575_);
lean_ctor_set(v___x_1577_, 4, v___x_1576_);
lean_ctor_set(v___x_1577_, 5, v_lineNo_1573_);
v___x_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1574_);
lean_ctor_set(v___x_1578_, 1, v___x_1577_);
v___x_1579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1578_);
return v___x_1579_;
}
v___jp_1580_:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1589_ = lean_box(0);
lean_inc(v___y_1581_);
v___x_1590_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1586_, v___y_1581_, v___y_1582_);
v___x_1591_ = lean_array_push(v_constOrder_1587_, v___y_1581_);
v___x_1592_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1592_, 0, v_names_1583_);
lean_ctor_set(v___x_1592_, 1, v_levels_1584_);
lean_ctor_set(v___x_1592_, 2, v_exprs_1585_);
lean_ctor_set(v___x_1592_, 3, v___x_1590_);
lean_ctor_set(v___x_1592_, 4, v___x_1591_);
lean_ctor_set(v___x_1592_, 5, v_lineNo_1588_);
v___x_1593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1589_);
lean_ctor_set(v___x_1593_, 1, v___x_1592_);
v___x_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1593_);
return v___x_1594_;
}
v___jp_1595_:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1604_ = lean_box(0);
lean_inc(v___y_1597_);
v___x_1605_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1601_, v___y_1597_, v___y_1596_);
v___x_1606_ = lean_array_push(v_constOrder_1602_, v___y_1597_);
v___x_1607_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1607_, 0, v_names_1598_);
lean_ctor_set(v___x_1607_, 1, v_levels_1599_);
lean_ctor_set(v___x_1607_, 2, v_exprs_1600_);
lean_ctor_set(v___x_1607_, 3, v___x_1605_);
lean_ctor_set(v___x_1607_, 4, v___x_1606_);
lean_ctor_set(v___x_1607_, 5, v_lineNo_1603_);
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1604_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
v___x_1609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1608_);
return v___x_1609_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___boxed(lean_object* v_x_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_x_1961_, v_a_1962_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(lean_object* v_r_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v___y_1971_; lean_object* v_names_1972_; lean_object* v_levels_1973_; lean_object* v_exprs_1974_; lean_object* v_constMap_1975_; lean_object* v_constOrder_1976_; lean_object* v_lineNo_1977_; lean_object* v___y_1984_; lean_object* v_names_1985_; lean_object* v_levels_1986_; lean_object* v_exprs_1987_; lean_object* v_constMap_1988_; lean_object* v_constOrder_1989_; lean_object* v_lineNo_1990_; lean_object* v___y_1997_; lean_object* v_names_1998_; lean_object* v_levels_1999_; lean_object* v_exprs_2000_; lean_object* v_constMap_2001_; lean_object* v_constOrder_2002_; lean_object* v_lineNo_2003_; lean_object* v___y_2010_; lean_object* v_names_2106_; lean_object* v_levels_2107_; lean_object* v_exprs_2108_; lean_object* v_constMap_2109_; lean_object* v_constOrder_2110_; lean_object* v_lineNo_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2128_; 
v_names_2106_ = lean_ctor_get(v_a_1968_, 0);
v_levels_2107_ = lean_ctor_get(v_a_1968_, 1);
v_exprs_2108_ = lean_ctor_get(v_a_1968_, 2);
v_constMap_2109_ = lean_ctor_get(v_a_1968_, 3);
v_constOrder_2110_ = lean_ctor_get(v_a_1968_, 4);
v_lineNo_2111_ = lean_ctor_get(v_a_1968_, 5);
v_isSharedCheck_2128_ = !lean_is_exclusive(v_a_1968_);
if (v_isSharedCheck_2128_ == 0)
{
v___x_2113_ = v_a_1968_;
v_isShared_2114_ = v_isSharedCheck_2128_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_lineNo_2111_);
lean_inc(v_constOrder_2110_);
lean_inc(v_constMap_2109_);
lean_inc(v_exprs_2108_);
lean_inc(v_levels_2107_);
lean_inc(v_names_2106_);
lean_dec(v_a_1968_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2128_;
goto v_resetjp_2112_;
}
v___jp_1970_:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; 
v___x_1978_ = lean_box(0);
v___x_1979_ = lean_array_push(v_names_1972_, v___y_1971_);
v___x_1980_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1980_, 0, v___x_1979_);
lean_ctor_set(v___x_1980_, 1, v_levels_1973_);
lean_ctor_set(v___x_1980_, 2, v_exprs_1974_);
lean_ctor_set(v___x_1980_, 3, v_constMap_1975_);
lean_ctor_set(v___x_1980_, 4, v_constOrder_1976_);
lean_ctor_set(v___x_1980_, 5, v_lineNo_1977_);
v___x_1981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1978_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
v___x_1982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1981_);
return v___x_1982_;
}
v___jp_1983_:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1991_ = lean_box(0);
v___x_1992_ = lean_array_push(v_levels_1986_, v___y_1984_);
v___x_1993_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1993_, 0, v_names_1985_);
lean_ctor_set(v___x_1993_, 1, v___x_1992_);
lean_ctor_set(v___x_1993_, 2, v_exprs_1987_);
lean_ctor_set(v___x_1993_, 3, v_constMap_1988_);
lean_ctor_set(v___x_1993_, 4, v_constOrder_1989_);
lean_ctor_set(v___x_1993_, 5, v_lineNo_1990_);
v___x_1994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1991_);
lean_ctor_set(v___x_1994_, 1, v___x_1993_);
v___x_1995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1994_);
return v___x_1995_;
}
v___jp_1996_:
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2004_ = lean_box(0);
v___x_2005_ = lean_array_push(v_exprs_2000_, v___y_1997_);
v___x_2006_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2006_, 0, v_names_1998_);
lean_ctor_set(v___x_2006_, 1, v_levels_1999_);
lean_ctor_set(v___x_2006_, 2, v___x_2005_);
lean_ctor_set(v___x_2006_, 3, v_constMap_2001_);
lean_ctor_set(v___x_2006_, 4, v_constOrder_2002_);
lean_ctor_set(v___x_2006_, 5, v_lineNo_2003_);
v___x_2007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2007_, 0, v___x_2004_);
lean_ctor_set(v___x_2007_, 1, v___x_2006_);
v___x_2008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2008_, 0, v___x_2007_);
return v___x_2008_;
}
v___jp_2009_:
{
switch(lean_obj_tag(v_r_1967_))
{
case 0:
{
lean_object* v_i_2011_; lean_object* v_r_2012_; lean_object* v___x_2013_; 
v_i_2011_ = lean_ctor_get(v_r_1967_, 0);
lean_inc(v_i_2011_);
v_r_2012_ = lean_ctor_get(v_r_1967_, 1);
lean_inc_ref(v_r_2012_);
lean_dec_ref_known(v_r_1967_, 2);
v___x_2013_ = l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(v_r_2012_, v___y_2010_);
if (lean_obj_tag(v___x_2013_) == 0)
{
lean_object* v_a_2014_; lean_object* v_snd_2015_; lean_object* v_fst_2016_; lean_object* v_names_2017_; lean_object* v_levels_2018_; lean_object* v_exprs_2019_; lean_object* v_constMap_2020_; lean_object* v_constOrder_2021_; lean_object* v_lineNo_2022_; lean_object* v___x_2023_; uint8_t v___x_2024_; 
v_a_2014_ = lean_ctor_get(v___x_2013_, 0);
lean_inc(v_a_2014_);
lean_dec_ref_known(v___x_2013_, 1);
v_snd_2015_ = lean_ctor_get(v_a_2014_, 1);
lean_inc(v_snd_2015_);
v_fst_2016_ = lean_ctor_get(v_a_2014_, 0);
lean_inc(v_fst_2016_);
lean_dec(v_a_2014_);
v_names_2017_ = lean_ctor_get(v_snd_2015_, 0);
v_levels_2018_ = lean_ctor_get(v_snd_2015_, 1);
v_exprs_2019_ = lean_ctor_get(v_snd_2015_, 2);
v_constMap_2020_ = lean_ctor_get(v_snd_2015_, 3);
v_constOrder_2021_ = lean_ctor_get(v_snd_2015_, 4);
v_lineNo_2022_ = lean_ctor_get(v_snd_2015_, 5);
v___x_2023_ = lean_array_get_size(v_names_2017_);
v___x_2024_ = lean_nat_dec_eq(v_i_2011_, v___x_2023_);
if (v___x_2024_ == 0)
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
lean_dec(v_fst_2016_);
v___x_2025_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_2026_ = l_Nat_reprFast(v_i_2011_);
lean_dec(v_i_2011_);
v___x_2027_ = lean_string_append(v___x_2025_, v___x_2026_);
lean_dec_ref(v___x_2026_);
v___x_2028_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2029_ = lean_string_append(v___x_2027_, v___x_2028_);
v___x_2030_ = l_Nat_reprFast(v___x_2023_);
v___x_2031_ = lean_string_append(v___x_2029_, v___x_2030_);
lean_dec_ref(v___x_2030_);
v___x_2032_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2031_, v_snd_2015_);
lean_dec(v_snd_2015_);
lean_dec_ref(v___x_2031_);
return v___x_2032_;
}
else
{
lean_inc(v_lineNo_2022_);
lean_inc_ref(v_constOrder_2021_);
lean_inc_ref(v_constMap_2020_);
lean_inc_ref(v_exprs_2019_);
lean_inc_ref(v_levels_2018_);
lean_inc_ref(v_names_2017_);
lean_dec(v_snd_2015_);
lean_dec(v_i_2011_);
v___y_1971_ = v_fst_2016_;
v_names_1972_ = v_names_2017_;
v_levels_1973_ = v_levels_2018_;
v_exprs_1974_ = v_exprs_2019_;
v_constMap_1975_ = v_constMap_2020_;
v_constOrder_1976_ = v_constOrder_2021_;
v_lineNo_1977_ = v_lineNo_2022_;
goto v___jp_1970_;
}
}
else
{
lean_object* v_a_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2040_; 
lean_dec(v_i_2011_);
v_a_2033_ = lean_ctor_get(v___x_2013_, 0);
v_isSharedCheck_2040_ = !lean_is_exclusive(v___x_2013_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2035_ = v___x_2013_;
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_a_2033_);
lean_dec(v___x_2013_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2038_; 
if (v_isShared_2036_ == 0)
{
v___x_2038_ = v___x_2035_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v_a_2033_);
v___x_2038_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
return v___x_2038_;
}
}
}
}
case 1:
{
lean_object* v_i_2041_; lean_object* v_r_2042_; lean_object* v___x_2043_; 
v_i_2041_ = lean_ctor_get(v_r_1967_, 0);
lean_inc(v_i_2041_);
v_r_2042_ = lean_ctor_get(v_r_1967_, 1);
lean_inc_ref(v_r_2042_);
lean_dec_ref_known(v_r_1967_, 2);
v___x_2043_ = l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(v_r_2042_, v___y_2010_);
lean_dec_ref(v_r_2042_);
if (lean_obj_tag(v___x_2043_) == 0)
{
lean_object* v_a_2044_; lean_object* v_snd_2045_; lean_object* v_fst_2046_; lean_object* v_names_2047_; lean_object* v_levels_2048_; lean_object* v_exprs_2049_; lean_object* v_constMap_2050_; lean_object* v_constOrder_2051_; lean_object* v_lineNo_2052_; lean_object* v___x_2053_; uint8_t v___x_2054_; 
v_a_2044_ = lean_ctor_get(v___x_2043_, 0);
lean_inc(v_a_2044_);
lean_dec_ref_known(v___x_2043_, 1);
v_snd_2045_ = lean_ctor_get(v_a_2044_, 1);
lean_inc(v_snd_2045_);
v_fst_2046_ = lean_ctor_get(v_a_2044_, 0);
lean_inc(v_fst_2046_);
lean_dec(v_a_2044_);
v_names_2047_ = lean_ctor_get(v_snd_2045_, 0);
v_levels_2048_ = lean_ctor_get(v_snd_2045_, 1);
v_exprs_2049_ = lean_ctor_get(v_snd_2045_, 2);
v_constMap_2050_ = lean_ctor_get(v_snd_2045_, 3);
v_constOrder_2051_ = lean_ctor_get(v_snd_2045_, 4);
v_lineNo_2052_ = lean_ctor_get(v_snd_2045_, 5);
v___x_2053_ = lean_array_get_size(v_levels_2048_);
v___x_2054_ = lean_nat_dec_eq(v_i_2041_, v___x_2053_);
if (v___x_2054_ == 0)
{
lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; 
lean_dec(v_fst_2046_);
v___x_2055_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_2056_ = l_Nat_reprFast(v_i_2041_);
lean_dec(v_i_2041_);
v___x_2057_ = lean_string_append(v___x_2055_, v___x_2056_);
lean_dec_ref(v___x_2056_);
v___x_2058_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2059_ = lean_string_append(v___x_2057_, v___x_2058_);
v___x_2060_ = l_Nat_reprFast(v___x_2053_);
v___x_2061_ = lean_string_append(v___x_2059_, v___x_2060_);
lean_dec_ref(v___x_2060_);
v___x_2062_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2061_, v_snd_2045_);
lean_dec(v_snd_2045_);
lean_dec_ref(v___x_2061_);
return v___x_2062_;
}
else
{
lean_inc(v_lineNo_2052_);
lean_inc_ref(v_constOrder_2051_);
lean_inc_ref(v_constMap_2050_);
lean_inc_ref(v_exprs_2049_);
lean_inc_ref(v_levels_2048_);
lean_inc_ref(v_names_2047_);
lean_dec(v_snd_2045_);
lean_dec(v_i_2041_);
v___y_1984_ = v_fst_2046_;
v_names_1985_ = v_names_2047_;
v_levels_1986_ = v_levels_2048_;
v_exprs_1987_ = v_exprs_2049_;
v_constMap_1988_ = v_constMap_2050_;
v_constOrder_1989_ = v_constOrder_2051_;
v_lineNo_1990_ = v_lineNo_2052_;
goto v___jp_1983_;
}
}
else
{
lean_object* v_a_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2070_; 
lean_dec(v_i_2041_);
v_a_2063_ = lean_ctor_get(v___x_2043_, 0);
v_isSharedCheck_2070_ = !lean_is_exclusive(v___x_2043_);
if (v_isSharedCheck_2070_ == 0)
{
v___x_2065_ = v___x_2043_;
v_isShared_2066_ = v_isSharedCheck_2070_;
goto v_resetjp_2064_;
}
else
{
lean_inc(v_a_2063_);
lean_dec(v___x_2043_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2070_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v___x_2068_; 
if (v_isShared_2066_ == 0)
{
v___x_2068_ = v___x_2065_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v_a_2063_);
v___x_2068_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
return v___x_2068_;
}
}
}
}
case 2:
{
lean_object* v_i_2071_; lean_object* v_r_2072_; lean_object* v___x_2073_; 
v_i_2071_ = lean_ctor_get(v_r_1967_, 0);
lean_inc(v_i_2071_);
v_r_2072_ = lean_ctor_get(v_r_1967_, 1);
lean_inc_ref(v_r_2072_);
lean_dec_ref_known(v_r_1967_, 2);
v___x_2073_ = l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(v_r_2072_, v___y_2010_);
if (lean_obj_tag(v___x_2073_) == 0)
{
lean_object* v_a_2074_; lean_object* v_snd_2075_; lean_object* v_fst_2076_; lean_object* v_names_2077_; lean_object* v_levels_2078_; lean_object* v_exprs_2079_; lean_object* v_constMap_2080_; lean_object* v_constOrder_2081_; lean_object* v_lineNo_2082_; lean_object* v___x_2083_; uint8_t v___x_2084_; 
v_a_2074_ = lean_ctor_get(v___x_2073_, 0);
lean_inc(v_a_2074_);
lean_dec_ref_known(v___x_2073_, 1);
v_snd_2075_ = lean_ctor_get(v_a_2074_, 1);
lean_inc(v_snd_2075_);
v_fst_2076_ = lean_ctor_get(v_a_2074_, 0);
lean_inc(v_fst_2076_);
lean_dec(v_a_2074_);
v_names_2077_ = lean_ctor_get(v_snd_2075_, 0);
v_levels_2078_ = lean_ctor_get(v_snd_2075_, 1);
v_exprs_2079_ = lean_ctor_get(v_snd_2075_, 2);
v_constMap_2080_ = lean_ctor_get(v_snd_2075_, 3);
v_constOrder_2081_ = lean_ctor_get(v_snd_2075_, 4);
v_lineNo_2082_ = lean_ctor_get(v_snd_2075_, 5);
v___x_2083_ = lean_array_get_size(v_exprs_2079_);
v___x_2084_ = lean_nat_dec_eq(v_i_2071_, v___x_2083_);
if (v___x_2084_ == 0)
{
lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
lean_dec(v_fst_2076_);
v___x_2085_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_2086_ = l_Nat_reprFast(v_i_2071_);
lean_dec(v_i_2071_);
v___x_2087_ = lean_string_append(v___x_2085_, v___x_2086_);
lean_dec_ref(v___x_2086_);
v___x_2088_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2089_ = lean_string_append(v___x_2087_, v___x_2088_);
v___x_2090_ = l_Nat_reprFast(v___x_2083_);
v___x_2091_ = lean_string_append(v___x_2089_, v___x_2090_);
lean_dec_ref(v___x_2090_);
v___x_2092_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2091_, v_snd_2075_);
lean_dec(v_snd_2075_);
lean_dec_ref(v___x_2091_);
return v___x_2092_;
}
else
{
lean_inc(v_lineNo_2082_);
lean_inc_ref(v_constOrder_2081_);
lean_inc_ref(v_constMap_2080_);
lean_inc_ref(v_exprs_2079_);
lean_inc_ref(v_levels_2078_);
lean_inc_ref(v_names_2077_);
lean_dec(v_snd_2075_);
lean_dec(v_i_2071_);
v___y_1997_ = v_fst_2076_;
v_names_1998_ = v_names_2077_;
v_levels_1999_ = v_levels_2078_;
v_exprs_2000_ = v_exprs_2079_;
v_constMap_2001_ = v_constMap_2080_;
v_constOrder_2002_ = v_constOrder_2081_;
v_lineNo_2003_ = v_lineNo_2082_;
goto v___jp_1996_;
}
}
else
{
lean_object* v_a_2093_; lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2100_; 
lean_dec(v_i_2071_);
v_a_2093_ = lean_ctor_get(v___x_2073_, 0);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2073_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2095_ = v___x_2073_;
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
else
{
lean_inc(v_a_2093_);
lean_dec(v___x_2073_);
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
case 3:
{
lean_object* v_d_2101_; lean_object* v___x_2102_; 
v_d_2101_ = lean_ctor_get(v_r_1967_, 0);
lean_inc_ref(v_d_2101_);
lean_dec_ref_known(v_r_1967_, 1);
v___x_2102_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_d_2101_, v___y_2010_);
return v___x_2102_;
}
default: 
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2103_ = lean_box(0);
v___x_2104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2103_);
lean_ctor_set(v___x_2104_, 1, v___y_2010_);
v___x_2105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2105_, 0, v___x_2104_);
return v___x_2105_;
}
}
}
v_resetjp_2112_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2115_ = lean_unsigned_to_nat(1u);
v___x_2116_ = lean_nat_add(v_lineNo_2111_, v___x_2115_);
lean_dec(v_lineNo_2111_);
lean_inc(v___x_2116_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 5, v___x_2116_);
v___x_2118_ = v___x_2113_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v_names_2106_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_levels_2107_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v_exprs_2108_);
lean_ctor_set(v_reuseFailAlloc_2127_, 3, v_constMap_2109_);
lean_ctor_set(v_reuseFailAlloc_2127_, 4, v_constOrder_2110_);
lean_ctor_set(v_reuseFailAlloc_2127_, 5, v___x_2116_);
v___x_2118_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
uint8_t v___x_2119_; 
v___x_2119_ = lean_nat_dec_eq(v___x_2116_, v___x_2115_);
lean_dec(v___x_2116_);
if (lean_obj_tag(v_r_1967_) == 4)
{
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2120_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0));
v___x_2121_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2120_, v___x_2118_);
lean_dec_ref(v___x_2118_);
return v___x_2121_;
}
else
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2122_ = lean_box(0);
v___x_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
lean_ctor_set(v___x_2123_, 1, v___x_2118_);
v___x_2124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2124_, 0, v___x_2123_);
return v___x_2124_;
}
}
else
{
if (v___x_2119_ == 0)
{
v___y_2010_ = v___x_2118_;
goto v___jp_2009_;
}
else
{
lean_object* v___x_2125_; lean_object* v___x_2126_; 
lean_dec(v_r_1967_);
v___x_2125_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1));
v___x_2126_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2125_, v___x_2118_);
lean_dec_ref(v___x_2118_);
return v___x_2126_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___boxed(lean_object* v_r_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_){
_start:
{
lean_object* v_res_2132_; 
v_res_2132_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_r_2129_, v_a_2130_);
return v_res_2132_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(lean_object* v_e_2133_, size_t v_lineStart_2134_, lean_object* v_a_2135_){
_start:
{
lean_object* v_names_2137_; lean_object* v_levels_2138_; lean_object* v_exprs_2139_; lean_object* v_constMap_2140_; lean_object* v_constOrder_2141_; lean_object* v_lineNo_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2164_; 
v_names_2137_ = lean_ctor_get(v_a_2135_, 0);
v_levels_2138_ = lean_ctor_get(v_a_2135_, 1);
v_exprs_2139_ = lean_ctor_get(v_a_2135_, 2);
v_constMap_2140_ = lean_ctor_get(v_a_2135_, 3);
v_constOrder_2141_ = lean_ctor_get(v_a_2135_, 4);
v_lineNo_2142_ = lean_ctor_get(v_a_2135_, 5);
v_isSharedCheck_2164_ = !lean_is_exclusive(v_a_2135_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2144_ = v_a_2135_;
v_isShared_2145_ = v_isSharedCheck_2164_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_lineNo_2142_);
lean_inc(v_constOrder_2141_);
lean_inc(v_constMap_2140_);
lean_inc(v_exprs_2139_);
lean_inc(v_levels_2138_);
lean_inc(v_names_2137_);
lean_dec(v_a_2135_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2164_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v_offset_2146_; uint8_t v_what_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2163_; 
v_offset_2146_ = lean_ctor_get(v_e_2133_, 0);
v_what_2147_ = lean_ctor_get_uint8(v_e_2133_, sizeof(void*)*1);
v_isSharedCheck_2163_ = !lean_is_exclusive(v_e_2133_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2149_ = v_e_2133_;
v_isShared_2150_ = v_isSharedCheck_2163_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_offset_2146_);
lean_dec(v_e_2133_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2163_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2154_; 
v___x_2151_ = lean_unsigned_to_nat(1u);
v___x_2152_ = lean_nat_add(v_lineNo_2142_, v___x_2151_);
lean_dec(v_lineNo_2142_);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 5, v___x_2152_);
v___x_2154_ = v___x_2144_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v_names_2137_);
lean_ctor_set(v_reuseFailAlloc_2162_, 1, v_levels_2138_);
lean_ctor_set(v_reuseFailAlloc_2162_, 2, v_exprs_2139_);
lean_ctor_set(v_reuseFailAlloc_2162_, 3, v_constMap_2140_);
lean_ctor_set(v_reuseFailAlloc_2162_, 4, v_constOrder_2141_);
lean_ctor_set(v_reuseFailAlloc_2162_, 5, v___x_2152_);
v___x_2154_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2158_; 
v___x_2155_ = lean_usize_to_nat(v_lineStart_2134_);
v___x_2156_ = lean_nat_sub(v_offset_2146_, v___x_2155_);
lean_dec(v___x_2155_);
lean_dec(v_offset_2146_);
if (v_isShared_2150_ == 0)
{
lean_ctor_set(v___x_2149_, 0, v___x_2156_);
v___x_2158_ = v___x_2149_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v___x_2156_);
lean_ctor_set_uint8(v_reuseFailAlloc_2161_, sizeof(void*)*1, v_what_2147_);
v___x_2158_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = l_LeanExport_Scan_ScanErr_render(v___x_2158_);
lean_dec_ref(v___x_2158_);
v___x_2160_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2159_, v___x_2154_);
lean_dec_ref(v___x_2154_);
lean_dec_ref(v___x_2159_);
return v___x_2160_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg___boxed(lean_object* v_e_2165_, lean_object* v_lineStart_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_){
_start:
{
size_t v_lineStart_boxed_2169_; lean_object* v_res_2170_; 
v_lineStart_boxed_2169_ = lean_unbox_usize(v_lineStart_2166_);
lean_dec(v_lineStart_2166_);
v_res_2170_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2165_, v_lineStart_boxed_2169_, v_a_2167_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(lean_object* v_00_u03b1_2171_, lean_object* v_e_2172_, size_t v_lineStart_2173_, lean_object* v_a_2174_){
_start:
{
lean_object* v___x_2176_; 
v___x_2176_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2172_, v_lineStart_2173_, v_a_2174_);
return v___x_2176_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___boxed(lean_object* v_00_u03b1_2177_, lean_object* v_e_2178_, lean_object* v_lineStart_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_){
_start:
{
size_t v_lineStart_boxed_2182_; lean_object* v_res_2183_; 
v_lineStart_boxed_2182_ = lean_unbox_usize(v_lineStart_2179_);
lean_dec(v_lineStart_2179_);
v_res_2183_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(v_00_u03b1_2177_, v_e_2178_, v_lineStart_boxed_2182_, v_a_2180_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed(lean_object* v_b_2184_, size_t v_i_2185_, lean_object* v_a_2186_){
_start:
{
size_t v___x_2188_; uint8_t v___x_2189_; 
v___x_2188_ = lean_sarray_size(v_b_2184_);
v___x_2189_ = lean_usize_dec_lt(v_i_2185_, v___x_2188_);
if (v___x_2189_ == 0)
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; 
v___x_2190_ = lean_box_usize(v_i_2185_);
v___x_2191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2191_, 0, v___x_2190_);
lean_ctor_set(v___x_2191_, 1, v_a_2186_);
v___x_2192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2192_, 0, v___x_2191_);
return v___x_2192_;
}
else
{
lean_object* v___x_2193_; 
v___x_2193_ = l_LeanExport_Scan_scanLineFwd(v_b_2184_, v_i_2185_);
if (lean_obj_tag(v___x_2193_) == 0)
{
lean_object* v_val_2194_; size_t v_pos_2195_; size_t v___x_2196_; uint8_t v___x_2197_; 
v_val_2194_ = lean_ctor_get(v___x_2193_, 0);
lean_inc(v_val_2194_);
v_pos_2195_ = lean_ctor_get_usize(v___x_2193_, 1);
lean_dec_ref_known(v___x_2193_, 1);
v___x_2196_ = ((size_t)0ULL);
v___x_2197_ = lean_usize_dec_eq(v_pos_2195_, v___x_2196_);
if (v___x_2197_ == 0)
{
lean_object* v___x_2198_; 
v___x_2198_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_2194_, v_a_2186_);
if (lean_obj_tag(v___x_2198_) == 0)
{
lean_object* v_a_2199_; lean_object* v_snd_2200_; 
v_a_2199_ = lean_ctor_get(v___x_2198_, 0);
lean_inc(v_a_2199_);
lean_dec_ref_known(v___x_2198_, 1);
v_snd_2200_ = lean_ctor_get(v_a_2199_, 1);
lean_inc(v_snd_2200_);
lean_dec(v_a_2199_);
v_i_2185_ = v_pos_2195_;
v_a_2186_ = v_snd_2200_;
goto _start;
}
else
{
lean_object* v_a_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2209_; 
v_a_2202_ = lean_ctor_get(v___x_2198_, 0);
v_isSharedCheck_2209_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2204_ = v___x_2198_;
v_isShared_2205_ = v_isSharedCheck_2209_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_a_2202_);
lean_dec(v___x_2198_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2209_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2207_; 
if (v_isShared_2205_ == 0)
{
v___x_2207_ = v___x_2204_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v_a_2202_);
v___x_2207_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
return v___x_2207_;
}
}
}
}
else
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
lean_dec(v_val_2194_);
v___x_2210_ = lean_box_usize(v_i_2185_);
v___x_2211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2210_);
lean_ctor_set(v___x_2211_, 1, v_a_2186_);
v___x_2212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2211_);
return v___x_2212_;
}
}
else
{
lean_object* v_e_2213_; lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2224_; 
v_e_2213_ = lean_ctor_get(v___x_2193_, 0);
v_isSharedCheck_2224_ = !lean_is_exclusive(v___x_2193_);
if (v_isSharedCheck_2224_ == 0)
{
v___x_2215_ = v___x_2193_;
v_isShared_2216_ = v_isSharedCheck_2224_;
goto v_resetjp_2214_;
}
else
{
lean_inc(v_e_2213_);
lean_dec(v___x_2193_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2224_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
uint8_t v___x_2217_; 
v___x_2217_ = l_LeanExport_Scan_newlineFrom(v_b_2184_, v_i_2185_);
if (v___x_2217_ == 0)
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2221_; 
lean_dec_ref(v_e_2213_);
v___x_2218_ = lean_box_usize(v_i_2185_);
v___x_2219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
lean_ctor_set(v___x_2219_, 1, v_a_2186_);
if (v_isShared_2216_ == 0)
{
lean_ctor_set_tag(v___x_2215_, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2219_);
v___x_2221_ = v___x_2215_;
goto v_reusejp_2220_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v___x_2219_);
v___x_2221_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2220_;
}
v_reusejp_2220_:
{
return v___x_2221_;
}
}
else
{
lean_object* v___x_2223_; 
lean_del_object(v___x_2215_);
v___x_2223_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2213_, v_i_2185_, v_a_2186_);
return v___x_2223_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed___boxed(lean_object* v_b_2225_, lean_object* v_i_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_){
_start:
{
size_t v_i_boxed_2229_; lean_object* v_res_2230_; 
v_i_boxed_2229_ = lean_unbox_usize(v_i_2226_);
lean_dec(v_i_2226_);
v_res_2230_ = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v_b_2225_, v_i_boxed_2229_, v_a_2227_);
lean_dec_ref(v_b_2225_);
return v_res_2230_;
}
}
static size_t _init_l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize(void){
_start:
{
size_t v___x_2231_; 
v___x_2231_ = ((size_t)1048576ULL);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(lean_object* v_stream_2234_, lean_object* v_carry_2235_, lean_object* v_a_2236_){
_start:
{
lean_object* v_read_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v_read_2238_ = lean_ctor_get(v_stream_2234_, 1);
v___x_2239_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1));
lean_inc_ref(v_read_2238_);
v___x_2240_ = lean_apply_2(v_read_2238_, v___x_2239_, lean_box(0));
if (lean_obj_tag(v___x_2240_) == 0)
{
lean_object* v_a_2241_; lean_object* v___x_2243_; uint8_t v_isShared_2244_; uint8_t v_isSharedCheck_2283_; 
v_a_2241_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2283_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2283_ == 0)
{
v___x_2243_ = v___x_2240_;
v_isShared_2244_ = v_isSharedCheck_2283_;
goto v_resetjp_2242_;
}
else
{
lean_inc(v_a_2241_);
lean_dec(v___x_2240_);
v___x_2243_ = lean_box(0);
v_isShared_2244_ = v_isSharedCheck_2283_;
goto v_resetjp_2242_;
}
v_resetjp_2242_:
{
lean_object* v___y_2246_; uint8_t v___x_2265_; 
v___x_2265_ = l_ByteArray_isEmpty(v_a_2241_);
if (v___x_2265_ == 0)
{
uint8_t v___x_2266_; 
lean_del_object(v___x_2243_);
v___x_2266_ = l_ByteArray_isEmpty(v_carry_2235_);
if (v___x_2266_ == 0)
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v___x_2267_ = lean_unsigned_to_nat(0u);
v___x_2268_ = lean_byte_array_size(v_carry_2235_);
v___x_2269_ = lean_byte_array_size(v_a_2241_);
v___x_2270_ = lean_byte_array_copy_slice(v_a_2241_, v___x_2267_, v_carry_2235_, v___x_2268_, v___x_2269_, v___x_2266_);
lean_dec(v_a_2241_);
v___y_2246_ = v___x_2270_;
goto v___jp_2245_;
}
else
{
lean_dec_ref(v_carry_2235_);
v___y_2246_ = v_a_2241_;
goto v___jp_2245_;
}
}
else
{
uint8_t v___x_2271_; 
lean_dec(v_a_2241_);
lean_dec_ref(v_stream_2234_);
v___x_2271_ = l_ByteArray_isEmpty(v_carry_2235_);
if (v___x_2271_ == 0)
{
size_t v___x_2272_; lean_object* v___x_2273_; 
lean_del_object(v___x_2243_);
v___x_2272_ = ((size_t)0ULL);
v___x_2273_ = l_LeanExport_Scan_scanLineFwd(v_carry_2235_, v___x_2272_);
lean_dec_ref(v_carry_2235_);
if (lean_obj_tag(v___x_2273_) == 0)
{
lean_object* v_val_2274_; lean_object* v___x_2275_; 
v_val_2274_ = lean_ctor_get(v___x_2273_, 0);
lean_inc(v_val_2274_);
lean_dec_ref_known(v___x_2273_, 1);
v___x_2275_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_2274_, v_a_2236_);
return v___x_2275_;
}
else
{
lean_object* v_e_2276_; lean_object* v___x_2277_; 
v_e_2276_ = lean_ctor_get(v___x_2273_, 0);
lean_inc_ref(v_e_2276_);
lean_dec_ref_known(v___x_2273_, 1);
v___x_2277_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2276_, v___x_2272_, v_a_2236_);
return v___x_2277_;
}
}
else
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2281_; 
lean_dec_ref(v_carry_2235_);
v___x_2278_ = lean_box(0);
v___x_2279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2279_, 0, v___x_2278_);
lean_ctor_set(v___x_2279_, 1, v_a_2236_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 0, v___x_2279_);
v___x_2281_ = v___x_2243_;
goto v_reusejp_2280_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v___x_2279_);
v___x_2281_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2280_;
}
v_reusejp_2280_:
{
return v___x_2281_;
}
}
}
v___jp_2245_:
{
size_t v___x_2247_; lean_object* v___x_2248_; 
v___x_2247_ = ((size_t)0ULL);
v___x_2248_ = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v___y_2246_, v___x_2247_, v_a_2236_);
if (lean_obj_tag(v___x_2248_) == 0)
{
lean_object* v_a_2249_; lean_object* v_fst_2250_; lean_object* v_snd_2251_; size_t v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v_a_2249_ = lean_ctor_get(v___x_2248_, 0);
lean_inc(v_a_2249_);
lean_dec_ref_known(v___x_2248_, 1);
v_fst_2250_ = lean_ctor_get(v_a_2249_, 0);
lean_inc(v_fst_2250_);
v_snd_2251_ = lean_ctor_get(v_a_2249_, 1);
lean_inc(v_snd_2251_);
lean_dec(v_a_2249_);
v___x_2252_ = lean_unbox_usize(v_fst_2250_);
lean_dec(v_fst_2250_);
v___x_2253_ = lean_usize_to_nat(v___x_2252_);
v___x_2254_ = lean_byte_array_size(v___y_2246_);
v___x_2255_ = l_ByteArray_extract(v___y_2246_, v___x_2253_, v___x_2254_);
lean_dec(v___x_2253_);
lean_dec_ref(v___y_2246_);
v_carry_2235_ = v___x_2255_;
v_a_2236_ = v_snd_2251_;
goto _start;
}
else
{
lean_object* v_a_2257_; lean_object* v___x_2259_; uint8_t v_isShared_2260_; uint8_t v_isSharedCheck_2264_; 
lean_dec_ref(v___y_2246_);
lean_dec_ref(v_stream_2234_);
v_a_2257_ = lean_ctor_get(v___x_2248_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v___x_2248_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2259_ = v___x_2248_;
v_isShared_2260_ = v_isSharedCheck_2264_;
goto v_resetjp_2258_;
}
else
{
lean_inc(v_a_2257_);
lean_dec(v___x_2248_);
v___x_2259_ = lean_box(0);
v_isShared_2260_ = v_isSharedCheck_2264_;
goto v_resetjp_2258_;
}
v_resetjp_2258_:
{
lean_object* v___x_2262_; 
if (v_isShared_2260_ == 0)
{
v___x_2262_ = v___x_2259_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v_a_2257_);
v___x_2262_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
return v___x_2262_;
}
}
}
}
}
}
else
{
lean_object* v_a_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2291_; 
lean_dec_ref(v_a_2236_);
lean_dec_ref(v_carry_2235_);
lean_dec_ref(v_stream_2234_);
v_a_2284_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2291_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2286_ = v___x_2240_;
v_isShared_2287_ = v_isSharedCheck_2291_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_a_2284_);
lean_dec(v___x_2240_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2291_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2289_; 
if (v_isShared_2287_ == 0)
{
v___x_2289_ = v___x_2286_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_a_2284_);
v___x_2289_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
return v___x_2289_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed(lean_object* v_stream_2292_, lean_object* v_carry_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
lean_object* v_res_2296_; 
v_res_2296_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2292_, v_carry_2293_, v_a_2294_);
return v_res_2296_;
}
}
static lean_object* _init_l_LeanExport_parseStream___closed__3(void){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2307_ = lean_unsigned_to_nat(0u);
v___x_2308_ = lean_obj_once(&l_LeanExport_instInhabitedExportedEnv_default___closed__1, &l_LeanExport_instInhabitedExportedEnv_default___closed__1_once, _init_l_LeanExport_instInhabitedExportedEnv_default___closed__1);
v___x_2309_ = ((lean_object*)(l_LeanExport_parseStream___closed__2));
v___x_2310_ = ((lean_object*)(l_LeanExport_parseStream___closed__1));
v___x_2311_ = ((lean_object*)(l_LeanExport_parseStream___closed__0));
v___x_2312_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2311_);
lean_ctor_set(v___x_2312_, 1, v___x_2310_);
lean_ctor_set(v___x_2312_, 2, v___x_2309_);
lean_ctor_set(v___x_2312_, 3, v___x_2308_);
lean_ctor_set(v___x_2312_, 4, v___x_2309_);
lean_ctor_set(v___x_2312_, 5, v___x_2307_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream(lean_object* v_stream_2313_){
_start:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = l_ByteArray_empty;
v___x_2316_ = lean_obj_once(&l_LeanExport_parseStream___closed__3, &l_LeanExport_parseStream___closed__3_once, _init_l_LeanExport_parseStream___closed__3);
v___x_2317_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2313_, v___x_2315_, v___x_2316_);
if (lean_obj_tag(v___x_2317_) == 0)
{
lean_object* v_a_2318_; lean_object* v___x_2320_; uint8_t v_isShared_2321_; uint8_t v_isSharedCheck_2336_; 
v_a_2318_ = lean_ctor_get(v___x_2317_, 0);
v_isSharedCheck_2336_ = !lean_is_exclusive(v___x_2317_);
if (v_isSharedCheck_2336_ == 0)
{
v___x_2320_ = v___x_2317_;
v_isShared_2321_ = v_isSharedCheck_2336_;
goto v_resetjp_2319_;
}
else
{
lean_inc(v_a_2318_);
lean_dec(v___x_2317_);
v___x_2320_ = lean_box(0);
v_isShared_2321_ = v_isSharedCheck_2336_;
goto v_resetjp_2319_;
}
v_resetjp_2319_:
{
lean_object* v_snd_2322_; lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2334_; 
v_snd_2322_ = lean_ctor_get(v_a_2318_, 1);
v_isSharedCheck_2334_ = !lean_is_exclusive(v_a_2318_);
if (v_isSharedCheck_2334_ == 0)
{
lean_object* v_unused_2335_; 
v_unused_2335_ = lean_ctor_get(v_a_2318_, 0);
lean_dec(v_unused_2335_);
v___x_2324_ = v_a_2318_;
v_isShared_2325_ = v_isSharedCheck_2334_;
goto v_resetjp_2323_;
}
else
{
lean_inc(v_snd_2322_);
lean_dec(v_a_2318_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2334_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v_constMap_2326_; lean_object* v_constOrder_2327_; lean_object* v___x_2329_; 
v_constMap_2326_ = lean_ctor_get(v_snd_2322_, 3);
lean_inc_ref(v_constMap_2326_);
v_constOrder_2327_ = lean_ctor_get(v_snd_2322_, 4);
lean_inc_ref(v_constOrder_2327_);
lean_dec(v_snd_2322_);
if (v_isShared_2325_ == 0)
{
lean_ctor_set(v___x_2324_, 1, v_constOrder_2327_);
lean_ctor_set(v___x_2324_, 0, v_constMap_2326_);
v___x_2329_ = v___x_2324_;
goto v_reusejp_2328_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v_constMap_2326_);
lean_ctor_set(v_reuseFailAlloc_2333_, 1, v_constOrder_2327_);
v___x_2329_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2328_;
}
v_reusejp_2328_:
{
lean_object* v___x_2331_; 
if (v_isShared_2321_ == 0)
{
lean_ctor_set(v___x_2320_, 0, v___x_2329_);
v___x_2331_ = v___x_2320_;
goto v_reusejp_2330_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v___x_2329_);
v___x_2331_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2330_;
}
v_reusejp_2330_:
{
return v___x_2331_;
}
}
}
}
}
else
{
lean_object* v_a_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2344_; 
v_a_2337_ = lean_ctor_get(v___x_2317_, 0);
v_isSharedCheck_2344_ = !lean_is_exclusive(v___x_2317_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2339_ = v___x_2317_;
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_a_2337_);
lean_dec(v___x_2317_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2342_; 
if (v_isShared_2340_ == 0)
{
v___x_2342_ = v___x_2339_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_a_2337_);
v___x_2342_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
return v___x_2342_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream___boxed(lean_object* v_stream_2345_, lean_object* v_a_2346_){
_start:
{
lean_object* v_res_2347_; 
v_res_2347_ = l_LeanExport_parseStream(v_stream_2345_);
return v_res_2347_;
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
