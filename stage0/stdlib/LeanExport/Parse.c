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
v___x_631_ = l_Lean_Expr_lam___override(v___y_627_, v___y_626_, v_fst_628_, v___x_630_);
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
v___y_626_ = v_fst_636_;
v___y_627_ = v___y_635_;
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
default: 
{
lean_object* v_expr_854_; lean_object* v_exprs_855_; lean_object* v___x_856_; uint8_t v___x_857_; 
v_expr_854_ = lean_ctor_get(v_x_501_, 0);
lean_inc(v_expr_854_);
lean_dec_ref_known(v_x_501_, 1);
v_exprs_855_ = lean_ctor_get(v_a_502_, 2);
v___x_856_ = lean_array_get_size(v_exprs_855_);
v___x_857_ = lean_nat_dec_lt(v_expr_854_, v___x_856_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_858_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_859_ = l_Nat_reprFast(v_expr_854_);
lean_dec(v_expr_854_);
v___x_860_ = lean_string_append(v___x_858_, v___x_859_);
lean_dec_ref(v___x_859_);
v___x_861_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_860_, v_a_502_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v___x_860_);
return v___x_861_;
}
else
{
lean_object* v___x_862_; 
v___x_862_ = lean_array_fget(v_exprs_855_, v_expr_854_);
lean_dec(v_expr_854_);
v_fst_518_ = v___x_862_;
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
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf___boxed(lean_object* v_x_863_, lean_object* v_a_864_, lean_object* v_a_865_){
_start:
{
lean_object* v_res_866_; 
v_res_866_ = l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(v_x_863_, v_a_864_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(lean_object* v_cv_867_, lean_object* v_a_868_){
_start:
{
lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v_fst_873_; lean_object* v_snd_874_; lean_object* v_name_878_; lean_object* v_levelParams_879_; lean_object* v_type_880_; lean_object* v_fst_882_; lean_object* v_snd_883_; lean_object* v_names_912_; lean_object* v___x_913_; uint8_t v___x_914_; 
v_name_878_ = lean_ctor_get(v_cv_867_, 0);
lean_inc(v_name_878_);
v_levelParams_879_ = lean_ctor_get(v_cv_867_, 1);
lean_inc(v_levelParams_879_);
v_type_880_ = lean_ctor_get(v_cv_867_, 2);
lean_inc(v_type_880_);
lean_dec_ref(v_cv_867_);
v_names_912_ = lean_ctor_get(v_a_868_, 0);
v___x_913_ = lean_array_get_size(v_names_912_);
v___x_914_ = lean_nat_dec_lt(v_name_878_, v___x_913_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v_a_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_926_; 
lean_dec(v_type_880_);
lean_dec(v_levelParams_879_);
v___x_915_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_916_ = l_Nat_reprFast(v_name_878_);
lean_dec(v_name_878_);
v___x_917_ = lean_string_append(v___x_915_, v___x_916_);
lean_dec_ref(v___x_916_);
v___x_918_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_917_, v_a_868_);
lean_dec_ref(v_a_868_);
lean_dec_ref(v___x_917_);
v_a_919_ = lean_ctor_get(v___x_918_, 0);
v_isSharedCheck_926_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_926_ == 0)
{
v___x_921_ = v___x_918_;
v_isShared_922_ = v_isSharedCheck_926_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_a_919_);
lean_dec(v___x_918_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_926_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_924_; 
if (v_isShared_922_ == 0)
{
v___x_924_ = v___x_921_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_a_919_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
}
else
{
lean_object* v___x_927_; 
v___x_927_ = lean_array_fget(v_names_912_, v_name_878_);
lean_dec(v_name_878_);
v_fst_882_ = v___x_927_;
v_snd_883_ = v_a_868_;
goto v___jp_881_;
}
v___jp_870_:
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_875_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_875_, 0, v___y_871_);
lean_ctor_set(v___x_875_, 1, v___y_872_);
lean_ctor_set(v___x_875_, 2, v_fst_873_);
v___x_876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_876_, 0, v___x_875_);
lean_ctor_set(v___x_876_, 1, v_snd_874_);
v___x_877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_877_, 0, v___x_876_);
return v___x_877_;
}
v___jp_881_:
{
lean_object* v___x_884_; 
v___x_884_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_levelParams_879_, v_snd_883_);
if (lean_obj_tag(v___x_884_) == 0)
{
lean_object* v_a_885_; lean_object* v_snd_886_; lean_object* v_fst_887_; lean_object* v_exprs_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v_a_885_ = lean_ctor_get(v___x_884_, 0);
lean_inc(v_a_885_);
lean_dec_ref_known(v___x_884_, 1);
v_snd_886_ = lean_ctor_get(v_a_885_, 1);
lean_inc(v_snd_886_);
v_fst_887_ = lean_ctor_get(v_a_885_, 0);
lean_inc(v_fst_887_);
lean_dec(v_a_885_);
v_exprs_888_ = lean_ctor_get(v_snd_886_, 2);
v___x_889_ = lean_array_get_size(v_exprs_888_);
v___x_890_ = lean_nat_dec_lt(v_type_880_, v___x_889_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v_a_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_902_; 
lean_dec(v_fst_887_);
lean_dec(v_fst_882_);
v___x_891_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_892_ = l_Nat_reprFast(v_type_880_);
lean_dec(v_type_880_);
v___x_893_ = lean_string_append(v___x_891_, v___x_892_);
lean_dec_ref(v___x_892_);
v___x_894_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_893_, v_snd_886_);
lean_dec(v_snd_886_);
lean_dec_ref(v___x_893_);
v_a_895_ = lean_ctor_get(v___x_894_, 0);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_894_);
if (v_isSharedCheck_902_ == 0)
{
v___x_897_ = v___x_894_;
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_a_895_);
lean_dec(v___x_894_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_900_; 
if (v_isShared_898_ == 0)
{
v___x_900_ = v___x_897_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_a_895_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
else
{
lean_object* v___x_903_; 
v___x_903_ = lean_array_fget(v_exprs_888_, v_type_880_);
lean_dec(v_type_880_);
v___y_871_ = v_fst_882_;
v___y_872_ = v_fst_887_;
v_fst_873_ = v___x_903_;
v_snd_874_ = v_snd_886_;
goto v___jp_870_;
}
}
else
{
lean_object* v_a_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_911_; 
lean_dec(v_fst_882_);
lean_dec(v_type_880_);
v_a_904_ = lean_ctor_get(v___x_884_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_884_);
if (v_isSharedCheck_911_ == 0)
{
v___x_906_ = v___x_884_;
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_a_904_);
lean_dec(v___x_884_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_909_; 
if (v_isShared_907_ == 0)
{
v___x_909_ = v___x_906_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_a_904_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal___boxed(lean_object* v_cv_928_, lean_object* v_a_929_, lean_object* v_a_930_){
_start:
{
lean_object* v_res_931_; 
v_res_931_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_928_, v_a_929_);
return v_res_931_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(lean_object* v_a_932_, lean_object* v_x_933_){
_start:
{
if (lean_obj_tag(v_x_933_) == 0)
{
uint8_t v___x_934_; 
v___x_934_ = 0;
return v___x_934_;
}
else
{
lean_object* v_key_935_; lean_object* v_tail_936_; uint8_t v___x_937_; 
v_key_935_ = lean_ctor_get(v_x_933_, 0);
v_tail_936_ = lean_ctor_get(v_x_933_, 2);
v___x_937_ = lean_name_eq(v_key_935_, v_a_932_);
if (v___x_937_ == 0)
{
v_x_933_ = v_tail_936_;
goto _start;
}
else
{
return v___x_937_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg___boxed(lean_object* v_a_939_, lean_object* v_x_940_){
_start:
{
uint8_t v_res_941_; lean_object* v_r_942_; 
v_res_941_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_939_, v_x_940_);
lean_dec(v_x_940_);
lean_dec(v_a_939_);
v_r_942_ = lean_box(v_res_941_);
return v_r_942_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(lean_object* v_m_943_, lean_object* v_a_944_){
_start:
{
lean_object* v_buckets_945_; lean_object* v___x_946_; uint64_t v___y_948_; 
v_buckets_945_ = lean_ctor_get(v_m_943_, 1);
v___x_946_ = lean_array_get_size(v_buckets_945_);
if (lean_obj_tag(v_a_944_) == 0)
{
uint64_t v___x_962_; 
v___x_962_ = 1723ULL;
v___y_948_ = v___x_962_;
goto v___jp_947_;
}
else
{
uint64_t v_hash_963_; 
v_hash_963_ = lean_ctor_get_uint64(v_a_944_, sizeof(void*)*2);
v___y_948_ = v_hash_963_;
goto v___jp_947_;
}
v___jp_947_:
{
uint64_t v___x_949_; uint64_t v___x_950_; uint64_t v_fold_951_; uint64_t v___x_952_; uint64_t v___x_953_; uint64_t v___x_954_; size_t v___x_955_; size_t v___x_956_; size_t v___x_957_; size_t v___x_958_; size_t v___x_959_; lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_949_ = 32ULL;
v___x_950_ = lean_uint64_shift_right(v___y_948_, v___x_949_);
v_fold_951_ = lean_uint64_xor(v___y_948_, v___x_950_);
v___x_952_ = 16ULL;
v___x_953_ = lean_uint64_shift_right(v_fold_951_, v___x_952_);
v___x_954_ = lean_uint64_xor(v_fold_951_, v___x_953_);
v___x_955_ = lean_uint64_to_usize(v___x_954_);
v___x_956_ = lean_usize_of_nat(v___x_946_);
v___x_957_ = ((size_t)1ULL);
v___x_958_ = lean_usize_sub(v___x_956_, v___x_957_);
v___x_959_ = lean_usize_land(v___x_955_, v___x_958_);
v___x_960_ = lean_array_uget_borrowed(v_buckets_945_, v___x_959_);
v___x_961_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_944_, v___x_960_);
return v___x_961_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg___boxed(lean_object* v_m_964_, lean_object* v_a_965_){
_start:
{
uint8_t v_res_966_; lean_object* v_r_967_; 
v_res_966_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_m_964_, v_a_965_);
lean_dec(v_a_965_);
lean_dec_ref(v_m_964_);
v_r_967_ = lean_box(v_res_966_);
return v_r_967_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(lean_object* v_a_968_, lean_object* v_b_969_, lean_object* v_x_970_){
_start:
{
if (lean_obj_tag(v_x_970_) == 0)
{
lean_dec(v_b_969_);
lean_dec(v_a_968_);
return v_x_970_;
}
else
{
lean_object* v_key_971_; lean_object* v_value_972_; lean_object* v_tail_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_985_; 
v_key_971_ = lean_ctor_get(v_x_970_, 0);
v_value_972_ = lean_ctor_get(v_x_970_, 1);
v_tail_973_ = lean_ctor_get(v_x_970_, 2);
v_isSharedCheck_985_ = !lean_is_exclusive(v_x_970_);
if (v_isSharedCheck_985_ == 0)
{
v___x_975_ = v_x_970_;
v_isShared_976_ = v_isSharedCheck_985_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_tail_973_);
lean_inc(v_value_972_);
lean_inc(v_key_971_);
lean_dec(v_x_970_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_985_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
uint8_t v___x_977_; 
v___x_977_ = lean_name_eq(v_key_971_, v_a_968_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; lean_object* v___x_980_; 
v___x_978_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_968_, v_b_969_, v_tail_973_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 2, v___x_978_);
v___x_980_ = v___x_975_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_key_971_);
lean_ctor_set(v_reuseFailAlloc_981_, 1, v_value_972_);
lean_ctor_set(v_reuseFailAlloc_981_, 2, v___x_978_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
else
{
lean_object* v___x_983_; 
lean_dec(v_value_972_);
lean_dec(v_key_971_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 1, v_b_969_);
lean_ctor_set(v___x_975_, 0, v_a_968_);
v___x_983_ = v___x_975_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_a_968_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_b_969_);
lean_ctor_set(v_reuseFailAlloc_984_, 2, v_tail_973_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_986_, lean_object* v_x_987_){
_start:
{
if (lean_obj_tag(v_x_987_) == 0)
{
return v_x_986_;
}
else
{
lean_object* v_key_988_; lean_object* v_value_989_; lean_object* v_tail_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1016_; 
v_key_988_ = lean_ctor_get(v_x_987_, 0);
v_value_989_ = lean_ctor_get(v_x_987_, 1);
v_tail_990_ = lean_ctor_get(v_x_987_, 2);
v_isSharedCheck_1016_ = !lean_is_exclusive(v_x_987_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_992_ = v_x_987_;
v_isShared_993_ = v_isSharedCheck_1016_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_tail_990_);
lean_inc(v_value_989_);
lean_inc(v_key_988_);
lean_dec(v_x_987_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1016_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_994_; uint64_t v___y_996_; 
v___x_994_ = lean_array_get_size(v_x_986_);
if (lean_obj_tag(v_key_988_) == 0)
{
uint64_t v___x_1014_; 
v___x_1014_ = 1723ULL;
v___y_996_ = v___x_1014_;
goto v___jp_995_;
}
else
{
uint64_t v_hash_1015_; 
v_hash_1015_ = lean_ctor_get_uint64(v_key_988_, sizeof(void*)*2);
v___y_996_ = v_hash_1015_;
goto v___jp_995_;
}
v___jp_995_:
{
uint64_t v___x_997_; uint64_t v___x_998_; uint64_t v_fold_999_; uint64_t v___x_1000_; uint64_t v___x_1001_; uint64_t v___x_1002_; size_t v___x_1003_; size_t v___x_1004_; size_t v___x_1005_; size_t v___x_1006_; size_t v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1010_; 
v___x_997_ = 32ULL;
v___x_998_ = lean_uint64_shift_right(v___y_996_, v___x_997_);
v_fold_999_ = lean_uint64_xor(v___y_996_, v___x_998_);
v___x_1000_ = 16ULL;
v___x_1001_ = lean_uint64_shift_right(v_fold_999_, v___x_1000_);
v___x_1002_ = lean_uint64_xor(v_fold_999_, v___x_1001_);
v___x_1003_ = lean_uint64_to_usize(v___x_1002_);
v___x_1004_ = lean_usize_of_nat(v___x_994_);
v___x_1005_ = ((size_t)1ULL);
v___x_1006_ = lean_usize_sub(v___x_1004_, v___x_1005_);
v___x_1007_ = lean_usize_land(v___x_1003_, v___x_1006_);
v___x_1008_ = lean_array_uget_borrowed(v_x_986_, v___x_1007_);
lean_inc(v___x_1008_);
if (v_isShared_993_ == 0)
{
lean_ctor_set(v___x_992_, 2, v___x_1008_);
v___x_1010_ = v___x_992_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v_key_988_);
lean_ctor_set(v_reuseFailAlloc_1013_, 1, v_value_989_);
lean_ctor_set(v_reuseFailAlloc_1013_, 2, v___x_1008_);
v___x_1010_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
lean_object* v___x_1011_; 
v___x_1011_ = lean_array_uset(v_x_986_, v___x_1007_, v___x_1010_);
v_x_986_ = v___x_1011_;
v_x_987_ = v_tail_990_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1017_, lean_object* v_source_1018_, lean_object* v_target_1019_){
_start:
{
lean_object* v___x_1020_; uint8_t v___x_1021_; 
v___x_1020_ = lean_array_get_size(v_source_1018_);
v___x_1021_ = lean_nat_dec_lt(v_i_1017_, v___x_1020_);
if (v___x_1021_ == 0)
{
lean_dec_ref(v_source_1018_);
lean_dec(v_i_1017_);
return v_target_1019_;
}
else
{
lean_object* v_es_1022_; lean_object* v___x_1023_; lean_object* v_source_1024_; lean_object* v_target_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v_es_1022_ = lean_array_fget(v_source_1018_, v_i_1017_);
v___x_1023_ = lean_box(0);
v_source_1024_ = lean_array_fset(v_source_1018_, v_i_1017_, v___x_1023_);
v_target_1025_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_target_1019_, v_es_1022_);
v___x_1026_ = lean_unsigned_to_nat(1u);
v___x_1027_ = lean_nat_add(v_i_1017_, v___x_1026_);
lean_dec(v_i_1017_);
v_i_1017_ = v___x_1027_;
v_source_1018_ = v_source_1024_;
v_target_1019_ = v_target_1025_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(lean_object* v_data_1029_){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v_nbuckets_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1030_ = lean_array_get_size(v_data_1029_);
v___x_1031_ = lean_unsigned_to_nat(2u);
v_nbuckets_1032_ = lean_nat_mul(v___x_1030_, v___x_1031_);
v___x_1033_ = lean_unsigned_to_nat(0u);
v___x_1034_ = lean_box(0);
v___x_1035_ = lean_mk_array(v_nbuckets_1032_, v___x_1034_);
v___x_1036_ = lean_array_propagate_mark(v_data_1029_, v___x_1035_);
v___x_1037_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v___x_1033_, v_data_1029_, v___x_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(lean_object* v_m_1038_, lean_object* v_a_1039_, lean_object* v_b_1040_){
_start:
{
lean_object* v_size_1041_; lean_object* v_buckets_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1088_; 
v_size_1041_ = lean_ctor_get(v_m_1038_, 0);
v_buckets_1042_ = lean_ctor_get(v_m_1038_, 1);
v_isSharedCheck_1088_ = !lean_is_exclusive(v_m_1038_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1044_ = v_m_1038_;
v_isShared_1045_ = v_isSharedCheck_1088_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_buckets_1042_);
lean_inc(v_size_1041_);
lean_dec(v_m_1038_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1088_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1046_; uint64_t v___y_1048_; 
v___x_1046_ = lean_array_get_size(v_buckets_1042_);
if (lean_obj_tag(v_a_1039_) == 0)
{
uint64_t v___x_1086_; 
v___x_1086_ = 1723ULL;
v___y_1048_ = v___x_1086_;
goto v___jp_1047_;
}
else
{
uint64_t v_hash_1087_; 
v_hash_1087_ = lean_ctor_get_uint64(v_a_1039_, sizeof(void*)*2);
v___y_1048_ = v_hash_1087_;
goto v___jp_1047_;
}
v___jp_1047_:
{
uint64_t v___x_1049_; uint64_t v___x_1050_; uint64_t v_fold_1051_; uint64_t v___x_1052_; uint64_t v___x_1053_; uint64_t v___x_1054_; size_t v___x_1055_; size_t v___x_1056_; size_t v___x_1057_; size_t v___x_1058_; size_t v___x_1059_; lean_object* v_bkt_1060_; uint8_t v___x_1061_; 
v___x_1049_ = 32ULL;
v___x_1050_ = lean_uint64_shift_right(v___y_1048_, v___x_1049_);
v_fold_1051_ = lean_uint64_xor(v___y_1048_, v___x_1050_);
v___x_1052_ = 16ULL;
v___x_1053_ = lean_uint64_shift_right(v_fold_1051_, v___x_1052_);
v___x_1054_ = lean_uint64_xor(v_fold_1051_, v___x_1053_);
v___x_1055_ = lean_uint64_to_usize(v___x_1054_);
v___x_1056_ = lean_usize_of_nat(v___x_1046_);
v___x_1057_ = ((size_t)1ULL);
v___x_1058_ = lean_usize_sub(v___x_1056_, v___x_1057_);
v___x_1059_ = lean_usize_land(v___x_1055_, v___x_1058_);
v_bkt_1060_ = lean_array_uget_borrowed(v_buckets_1042_, v___x_1059_);
v___x_1061_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_1039_, v_bkt_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v_size_x27_1063_; lean_object* v___x_1064_; lean_object* v_buckets_x27_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; uint8_t v___x_1071_; 
v___x_1062_ = lean_unsigned_to_nat(1u);
v_size_x27_1063_ = lean_nat_add(v_size_1041_, v___x_1062_);
lean_dec(v_size_1041_);
lean_inc(v_bkt_1060_);
v___x_1064_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1064_, 0, v_a_1039_);
lean_ctor_set(v___x_1064_, 1, v_b_1040_);
lean_ctor_set(v___x_1064_, 2, v_bkt_1060_);
v_buckets_x27_1065_ = lean_array_uset(v_buckets_1042_, v___x_1059_, v___x_1064_);
v___x_1066_ = lean_unsigned_to_nat(4u);
v___x_1067_ = lean_nat_mul(v_size_x27_1063_, v___x_1066_);
v___x_1068_ = lean_unsigned_to_nat(3u);
v___x_1069_ = lean_nat_div(v___x_1067_, v___x_1068_);
lean_dec(v___x_1067_);
v___x_1070_ = lean_array_get_size(v_buckets_x27_1065_);
v___x_1071_ = lean_nat_dec_le(v___x_1069_, v___x_1070_);
lean_dec(v___x_1069_);
if (v___x_1071_ == 0)
{
lean_object* v_val_1072_; lean_object* v___x_1074_; 
v_val_1072_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_buckets_x27_1065_);
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 1, v_val_1072_);
lean_ctor_set(v___x_1044_, 0, v_size_x27_1063_);
v___x_1074_ = v___x_1044_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v_size_x27_1063_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v_val_1072_);
v___x_1074_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
return v___x_1074_;
}
}
else
{
lean_object* v___x_1077_; 
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 1, v_buckets_x27_1065_);
lean_ctor_set(v___x_1044_, 0, v_size_x27_1063_);
v___x_1077_ = v___x_1044_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_size_x27_1063_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v_buckets_x27_1065_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
return v___x_1077_;
}
}
}
else
{
lean_object* v___x_1079_; lean_object* v_buckets_x27_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1084_; 
lean_inc(v_bkt_1060_);
v___x_1079_ = lean_box(0);
v_buckets_x27_1080_ = lean_array_uset(v_buckets_1042_, v___x_1059_, v___x_1079_);
v___x_1081_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_1039_, v_b_1040_, v_bkt_1060_);
v___x_1082_ = lean_array_uset(v_buckets_x27_1080_, v___x_1059_, v___x_1081_);
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 1, v___x_1082_);
v___x_1084_ = v___x_1044_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_size_1041_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v___x_1082_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
return v___x_1084_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(lean_object* v_r_1089_, lean_object* v_a_1090_){
_start:
{
lean_object* v_cv_1092_; lean_object* v_ctors_1093_; uint8_t v_isRec_1094_; uint8_t v_isUnsafe_1095_; lean_object* v_numIndices_1096_; lean_object* v_numNested_1097_; lean_object* v_numParams_1098_; lean_object* v_all_1099_; uint8_t v_isImpredicative_1100_; uint8_t v_isK_1101_; uint8_t v_hasProjections_1102_; uint8_t v_hasEta_1103_; uint8_t v_hasLargeElim_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1185_; 
v_cv_1092_ = lean_ctor_get(v_r_1089_, 0);
v_ctors_1093_ = lean_ctor_get(v_r_1089_, 1);
v_isRec_1094_ = lean_ctor_get_uint8(v_r_1089_, sizeof(void*)*6);
v_isUnsafe_1095_ = lean_ctor_get_uint8(v_r_1089_, sizeof(void*)*6 + 1);
v_numIndices_1096_ = lean_ctor_get(v_r_1089_, 2);
v_numNested_1097_ = lean_ctor_get(v_r_1089_, 3);
v_numParams_1098_ = lean_ctor_get(v_r_1089_, 4);
v_all_1099_ = lean_ctor_get(v_r_1089_, 5);
v_isImpredicative_1100_ = lean_ctor_get_uint8(v_r_1089_, sizeof(void*)*6 + 2);
v_isK_1101_ = lean_ctor_get_uint8(v_r_1089_, sizeof(void*)*6 + 3);
v_hasProjections_1102_ = lean_ctor_get_uint8(v_r_1089_, sizeof(void*)*6 + 4);
v_hasEta_1103_ = lean_ctor_get_uint8(v_r_1089_, sizeof(void*)*6 + 5);
v_hasLargeElim_1104_ = lean_ctor_get_uint8(v_r_1089_, sizeof(void*)*6 + 6);
v_isSharedCheck_1185_ = !lean_is_exclusive(v_r_1089_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1106_ = v_r_1089_;
v_isShared_1107_ = v_isSharedCheck_1185_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_all_1099_);
lean_inc(v_numParams_1098_);
lean_inc(v_numNested_1097_);
lean_inc(v_numIndices_1096_);
lean_inc(v_ctors_1093_);
lean_inc(v_cv_1092_);
lean_dec(v_r_1089_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1185_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1108_; 
v___x_1108_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1092_, v_a_1090_);
if (lean_obj_tag(v___x_1108_) == 0)
{
lean_object* v_a_1109_; lean_object* v_fst_1110_; lean_object* v_snd_1111_; lean_object* v___x_1112_; 
v_a_1109_ = lean_ctor_get(v___x_1108_, 0);
lean_inc(v_a_1109_);
lean_dec_ref_known(v___x_1108_, 1);
v_fst_1110_ = lean_ctor_get(v_a_1109_, 0);
lean_inc(v_fst_1110_);
v_snd_1111_ = lean_ctor_get(v_a_1109_, 1);
lean_inc(v_snd_1111_);
lean_dec(v_a_1109_);
v___x_1112_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1099_, v_snd_1111_);
if (lean_obj_tag(v___x_1112_) == 0)
{
lean_object* v_a_1113_; lean_object* v_fst_1114_; lean_object* v_snd_1115_; lean_object* v___x_1116_; 
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
lean_inc(v_a_1113_);
lean_dec_ref_known(v___x_1112_, 1);
v_fst_1114_ = lean_ctor_get(v_a_1113_, 0);
lean_inc(v_fst_1114_);
v_snd_1115_ = lean_ctor_get(v_a_1113_, 1);
lean_inc(v_snd_1115_);
lean_dec(v_a_1113_);
v___x_1116_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_ctors_1093_, v_snd_1115_);
if (lean_obj_tag(v___x_1116_) == 0)
{
lean_object* v_a_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1160_; 
v_a_1117_ = lean_ctor_get(v___x_1116_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1116_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1119_ = v___x_1116_;
v_isShared_1120_ = v_isSharedCheck_1160_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_a_1117_);
lean_dec(v___x_1116_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1160_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v_snd_1121_; lean_object* v_fst_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1159_; 
v_snd_1121_ = lean_ctor_get(v_a_1117_, 1);
v_fst_1122_ = lean_ctor_get(v_a_1117_, 0);
v_isSharedCheck_1159_ = !lean_is_exclusive(v_a_1117_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1124_ = v_a_1117_;
v_isShared_1125_ = v_isSharedCheck_1159_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_snd_1121_);
lean_inc(v_fst_1122_);
lean_dec(v_a_1117_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1159_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v_name_1126_; lean_object* v_names_1127_; lean_object* v_levels_1128_; lean_object* v_exprs_1129_; lean_object* v_constMap_1130_; lean_object* v_constOrder_1131_; lean_object* v_lineNo_1132_; lean_object* v___x_1134_; 
v_name_1126_ = lean_ctor_get(v_fst_1110_, 0);
lean_inc(v_name_1126_);
v_names_1127_ = lean_ctor_get(v_snd_1121_, 0);
v_levels_1128_ = lean_ctor_get(v_snd_1121_, 1);
v_exprs_1129_ = lean_ctor_get(v_snd_1121_, 2);
v_constMap_1130_ = lean_ctor_get(v_snd_1121_, 3);
v_constOrder_1131_ = lean_ctor_get(v_snd_1121_, 4);
v_lineNo_1132_ = lean_ctor_get(v_snd_1121_, 5);
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 5, v_numNested_1097_);
lean_ctor_set(v___x_1106_, 4, v_fst_1122_);
lean_ctor_set(v___x_1106_, 3, v_fst_1114_);
lean_ctor_set(v___x_1106_, 1, v_numParams_1098_);
lean_ctor_set(v___x_1106_, 0, v_fst_1110_);
v___x_1134_ = v___x_1106_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_fst_1110_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v_numParams_1098_);
lean_ctor_set(v_reuseFailAlloc_1158_, 2, v_numIndices_1096_);
lean_ctor_set(v_reuseFailAlloc_1158_, 3, v_fst_1114_);
lean_ctor_set(v_reuseFailAlloc_1158_, 4, v_fst_1122_);
lean_ctor_set(v_reuseFailAlloc_1158_, 5, v_numNested_1097_);
lean_ctor_set_uint8(v_reuseFailAlloc_1158_, sizeof(void*)*6, v_isRec_1094_);
lean_ctor_set_uint8(v_reuseFailAlloc_1158_, sizeof(void*)*6 + 1, v_isUnsafe_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1158_, sizeof(void*)*6 + 2, v_isImpredicative_1100_);
lean_ctor_set_uint8(v_reuseFailAlloc_1158_, sizeof(void*)*6 + 3, v_isK_1101_);
lean_ctor_set_uint8(v_reuseFailAlloc_1158_, sizeof(void*)*6 + 4, v_hasProjections_1102_);
lean_ctor_set_uint8(v_reuseFailAlloc_1158_, sizeof(void*)*6 + 5, v_hasEta_1103_);
lean_ctor_set_uint8(v_reuseFailAlloc_1158_, sizeof(void*)*6 + 6, v_hasLargeElim_1104_);
v___x_1134_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1135_; lean_object* v_names_1137_; lean_object* v_levels_1138_; lean_object* v_exprs_1139_; lean_object* v_constMap_1140_; lean_object* v_constOrder_1141_; lean_object* v_lineNo_1142_; uint8_t v___x_1153_; 
v___x_1135_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
v___x_1153_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1130_, v_name_1126_);
if (v___x_1153_ == 0)
{
lean_inc(v_lineNo_1132_);
lean_inc_ref(v_constOrder_1131_);
lean_inc_ref(v_constMap_1130_);
lean_inc_ref(v_exprs_1129_);
lean_inc_ref(v_levels_1128_);
lean_inc_ref(v_names_1127_);
lean_dec(v_snd_1121_);
v_names_1137_ = v_names_1127_;
v_levels_1138_ = v_levels_1128_;
v_exprs_1139_ = v_exprs_1129_;
v_constMap_1140_ = v_constMap_1130_;
v_constOrder_1141_ = v_constOrder_1131_;
v_lineNo_1142_ = v_lineNo_1132_;
goto v___jp_1136_;
}
else
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
lean_dec_ref_known(v___x_1135_, 1);
lean_del_object(v___x_1124_);
lean_del_object(v___x_1119_);
v___x_1154_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1155_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1126_, v___x_1153_);
v___x_1156_ = lean_string_append(v___x_1154_, v___x_1155_);
lean_dec_ref(v___x_1155_);
v___x_1157_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1156_, v_snd_1121_);
lean_dec(v_snd_1121_);
lean_dec_ref(v___x_1156_);
return v___x_1157_;
}
v___jp_1136_:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1148_; 
v___x_1143_ = lean_box(0);
lean_inc(v_name_1126_);
v___x_1144_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1140_, v_name_1126_, v___x_1135_);
v___x_1145_ = lean_array_push(v_constOrder_1141_, v_name_1126_);
v___x_1146_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1146_, 0, v_names_1137_);
lean_ctor_set(v___x_1146_, 1, v_levels_1138_);
lean_ctor_set(v___x_1146_, 2, v_exprs_1139_);
lean_ctor_set(v___x_1146_, 3, v___x_1144_);
lean_ctor_set(v___x_1146_, 4, v___x_1145_);
lean_ctor_set(v___x_1146_, 5, v_lineNo_1142_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 1, v___x_1146_);
lean_ctor_set(v___x_1124_, 0, v___x_1143_);
v___x_1148_ = v___x_1124_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v___x_1143_);
lean_ctor_set(v_reuseFailAlloc_1152_, 1, v___x_1146_);
v___x_1148_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
lean_object* v___x_1150_; 
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 0, v___x_1148_);
v___x_1150_ = v___x_1119_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1148_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1168_; 
lean_dec(v_fst_1114_);
lean_dec(v_fst_1110_);
lean_del_object(v___x_1106_);
lean_dec(v_numParams_1098_);
lean_dec(v_numNested_1097_);
lean_dec(v_numIndices_1096_);
v_a_1161_ = lean_ctor_get(v___x_1116_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1116_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1163_ = v___x_1116_;
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___x_1116_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
if (v_isShared_1164_ == 0)
{
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1161_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
else
{
lean_object* v_a_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1176_; 
lean_dec(v_fst_1110_);
lean_del_object(v___x_1106_);
lean_dec(v_numParams_1098_);
lean_dec(v_numNested_1097_);
lean_dec(v_numIndices_1096_);
lean_dec(v_ctors_1093_);
v_a_1169_ = lean_ctor_get(v___x_1112_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1171_ = v___x_1112_;
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_a_1169_);
lean_dec(v___x_1112_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1174_; 
if (v_isShared_1172_ == 0)
{
v___x_1174_ = v___x_1171_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_a_1169_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
}
else
{
lean_object* v_a_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1184_; 
lean_del_object(v___x_1106_);
lean_dec(v_all_1099_);
lean_dec(v_numParams_1098_);
lean_dec(v_numNested_1097_);
lean_dec(v_numIndices_1096_);
lean_dec(v_ctors_1093_);
v_a_1177_ = lean_ctor_get(v___x_1108_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___x_1108_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1179_ = v___x_1108_;
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_a_1177_);
lean_dec(v___x_1108_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1182_; 
if (v_isShared_1180_ == 0)
{
v___x_1182_ = v___x_1179_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_a_1177_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType___boxed(lean_object* v_r_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_r_1186_, v_a_1187_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0(lean_object* v_00_u03b2_1190_, lean_object* v_m_1191_, lean_object* v_a_1192_, lean_object* v_b_1193_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_m_1191_, v_a_1192_, v_b_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(lean_object* v_00_u03b2_1195_, lean_object* v_m_1196_, lean_object* v_a_1197_){
_start:
{
uint8_t v___x_1198_; 
v___x_1198_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_m_1196_, v_a_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___boxed(lean_object* v_00_u03b2_1199_, lean_object* v_m_1200_, lean_object* v_a_1201_){
_start:
{
uint8_t v_res_1202_; lean_object* v_r_1203_; 
v_res_1202_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1(v_00_u03b2_1199_, v_m_1200_, v_a_1201_);
lean_dec(v_a_1201_);
lean_dec_ref(v_m_1200_);
v_r_1203_ = lean_box(v_res_1202_);
return v_r_1203_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(lean_object* v_00_u03b2_1204_, lean_object* v_a_1205_, lean_object* v_x_1206_){
_start:
{
uint8_t v___x_1207_; 
v___x_1207_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___redArg(v_a_1205_, v_x_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1208_, lean_object* v_a_1209_, lean_object* v_x_1210_){
_start:
{
uint8_t v_res_1211_; lean_object* v_r_1212_; 
v_res_1211_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__0(v_00_u03b2_1208_, v_a_1209_, v_x_1210_);
lean_dec(v_x_1210_);
lean_dec(v_a_1209_);
v_r_1212_ = lean_box(v_res_1211_);
return v_r_1212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1(lean_object* v_00_u03b2_1213_, lean_object* v_data_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1___redArg(v_data_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2(lean_object* v_00_u03b2_1216_, lean_object* v_a_1217_, lean_object* v_b_1218_, lean_object* v_x_1219_){
_start:
{
lean_object* v___x_1220_; 
v___x_1220_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__2___redArg(v_a_1217_, v_b_1218_, v_x_1219_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1221_, lean_object* v_i_1222_, lean_object* v_source_1223_, lean_object* v_target_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2___redArg(v_i_1222_, v_source_1223_, v_target_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1226_, lean_object* v_x_1227_, lean_object* v_x_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1227_, v_x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(lean_object* v_r_1230_, lean_object* v_a_1231_){
_start:
{
lean_object* v___y_1234_; lean_object* v___y_1235_; lean_object* v_names_1236_; lean_object* v_levels_1237_; lean_object* v_exprs_1238_; lean_object* v_constMap_1239_; lean_object* v_constOrder_1240_; lean_object* v_lineNo_1241_; lean_object* v_cv_1248_; uint8_t v_isUnsafe_1249_; lean_object* v_numFields_1250_; lean_object* v_numParams_1251_; lean_object* v_cidx_1252_; lean_object* v_induct_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1304_; 
v_cv_1248_ = lean_ctor_get(v_r_1230_, 0);
v_isUnsafe_1249_ = lean_ctor_get_uint8(v_r_1230_, sizeof(void*)*5);
v_numFields_1250_ = lean_ctor_get(v_r_1230_, 1);
v_numParams_1251_ = lean_ctor_get(v_r_1230_, 2);
v_cidx_1252_ = lean_ctor_get(v_r_1230_, 3);
v_induct_1253_ = lean_ctor_get(v_r_1230_, 4);
v_isSharedCheck_1304_ = !lean_is_exclusive(v_r_1230_);
if (v_isSharedCheck_1304_ == 0)
{
v___x_1255_ = v_r_1230_;
v_isShared_1256_ = v_isSharedCheck_1304_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_induct_1253_);
lean_inc(v_cidx_1252_);
lean_inc(v_numParams_1251_);
lean_inc(v_numFields_1250_);
lean_inc(v_cv_1248_);
lean_dec(v_r_1230_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1304_;
goto v_resetjp_1254_;
}
v___jp_1233_:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1242_ = lean_box(0);
lean_inc(v___y_1235_);
v___x_1243_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1239_, v___y_1235_, v___y_1234_);
v___x_1244_ = lean_array_push(v_constOrder_1240_, v___y_1235_);
v___x_1245_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1245_, 0, v_names_1236_);
lean_ctor_set(v___x_1245_, 1, v_levels_1237_);
lean_ctor_set(v___x_1245_, 2, v_exprs_1238_);
lean_ctor_set(v___x_1245_, 3, v___x_1243_);
lean_ctor_set(v___x_1245_, 4, v___x_1244_);
lean_ctor_set(v___x_1245_, 5, v_lineNo_1241_);
v___x_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1246_, 0, v___x_1242_);
lean_ctor_set(v___x_1246_, 1, v___x_1245_);
v___x_1247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1246_);
return v___x_1247_;
}
v_resetjp_1254_:
{
lean_object* v___x_1257_; 
v___x_1257_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1248_, v_a_1231_);
if (lean_obj_tag(v___x_1257_) == 0)
{
lean_object* v_a_1258_; lean_object* v_fst_1259_; lean_object* v_snd_1260_; lean_object* v_fst_1262_; lean_object* v_snd_1263_; lean_object* v_names_1280_; lean_object* v___x_1281_; uint8_t v___x_1282_; 
v_a_1258_ = lean_ctor_get(v___x_1257_, 0);
lean_inc(v_a_1258_);
lean_dec_ref_known(v___x_1257_, 1);
v_fst_1259_ = lean_ctor_get(v_a_1258_, 0);
lean_inc(v_fst_1259_);
v_snd_1260_ = lean_ctor_get(v_a_1258_, 1);
lean_inc(v_snd_1260_);
lean_dec(v_a_1258_);
v_names_1280_ = lean_ctor_get(v_snd_1260_, 0);
v___x_1281_ = lean_array_get_size(v_names_1280_);
v___x_1282_ = lean_nat_dec_lt(v_induct_1253_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v_a_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1294_; 
lean_dec(v_fst_1259_);
lean_del_object(v___x_1255_);
lean_dec(v_cidx_1252_);
lean_dec(v_numParams_1251_);
lean_dec(v_numFields_1250_);
v___x_1283_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1284_ = l_Nat_reprFast(v_induct_1253_);
lean_dec(v_induct_1253_);
v___x_1285_ = lean_string_append(v___x_1283_, v___x_1284_);
lean_dec_ref(v___x_1284_);
v___x_1286_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1285_, v_snd_1260_);
lean_dec(v_snd_1260_);
lean_dec_ref(v___x_1285_);
v_a_1287_ = lean_ctor_get(v___x_1286_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v___x_1286_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1289_ = v___x_1286_;
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_a_1287_);
lean_dec(v___x_1286_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1292_; 
if (v_isShared_1290_ == 0)
{
v___x_1292_ = v___x_1289_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v_a_1287_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
}
else
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_array_fget(v_names_1280_, v_induct_1253_);
lean_dec(v_induct_1253_);
v_fst_1262_ = v___x_1295_;
v_snd_1263_ = v_snd_1260_;
goto v___jp_1261_;
}
v___jp_1261_:
{
lean_object* v_name_1264_; lean_object* v_names_1265_; lean_object* v_levels_1266_; lean_object* v_exprs_1267_; lean_object* v_constMap_1268_; lean_object* v_constOrder_1269_; lean_object* v_lineNo_1270_; lean_object* v___x_1272_; 
v_name_1264_ = lean_ctor_get(v_fst_1259_, 0);
lean_inc(v_name_1264_);
v_names_1265_ = lean_ctor_get(v_snd_1263_, 0);
v_levels_1266_ = lean_ctor_get(v_snd_1263_, 1);
v_exprs_1267_ = lean_ctor_get(v_snd_1263_, 2);
v_constMap_1268_ = lean_ctor_get(v_snd_1263_, 3);
v_constOrder_1269_ = lean_ctor_get(v_snd_1263_, 4);
v_lineNo_1270_ = lean_ctor_get(v_snd_1263_, 5);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 4, v_numFields_1250_);
lean_ctor_set(v___x_1255_, 3, v_numParams_1251_);
lean_ctor_set(v___x_1255_, 2, v_cidx_1252_);
lean_ctor_set(v___x_1255_, 1, v_fst_1262_);
lean_ctor_set(v___x_1255_, 0, v_fst_1259_);
v___x_1272_ = v___x_1255_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v_fst_1259_);
lean_ctor_set(v_reuseFailAlloc_1279_, 1, v_fst_1262_);
lean_ctor_set(v_reuseFailAlloc_1279_, 2, v_cidx_1252_);
lean_ctor_set(v_reuseFailAlloc_1279_, 3, v_numParams_1251_);
lean_ctor_set(v_reuseFailAlloc_1279_, 4, v_numFields_1250_);
lean_ctor_set_uint8(v_reuseFailAlloc_1279_, sizeof(void*)*5, v_isUnsafe_1249_);
v___x_1272_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1273_; uint8_t v___x_1274_; 
v___x_1273_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1272_);
v___x_1274_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1268_, v_name_1264_);
if (v___x_1274_ == 0)
{
lean_inc(v_lineNo_1270_);
lean_inc_ref(v_constOrder_1269_);
lean_inc_ref(v_constMap_1268_);
lean_inc_ref(v_exprs_1267_);
lean_inc_ref(v_levels_1266_);
lean_inc_ref(v_names_1265_);
lean_dec_ref(v_snd_1263_);
v___y_1234_ = v___x_1273_;
v___y_1235_ = v_name_1264_;
v_names_1236_ = v_names_1265_;
v_levels_1237_ = v_levels_1266_;
v_exprs_1238_ = v_exprs_1267_;
v_constMap_1239_ = v_constMap_1268_;
v_constOrder_1240_ = v_constOrder_1269_;
v_lineNo_1241_ = v_lineNo_1270_;
goto v___jp_1233_;
}
else
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; 
lean_dec_ref_known(v___x_1273_, 1);
v___x_1275_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1276_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1264_, v___x_1274_);
v___x_1277_ = lean_string_append(v___x_1275_, v___x_1276_);
lean_dec_ref(v___x_1276_);
v___x_1278_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1277_, v_snd_1263_);
lean_dec_ref(v_snd_1263_);
lean_dec_ref(v___x_1277_);
return v___x_1278_;
}
}
}
}
else
{
lean_object* v_a_1296_; lean_object* v___x_1298_; uint8_t v_isShared_1299_; uint8_t v_isSharedCheck_1303_; 
lean_del_object(v___x_1255_);
lean_dec(v_induct_1253_);
lean_dec(v_cidx_1252_);
lean_dec(v_numParams_1251_);
lean_dec(v_numFields_1250_);
v_a_1296_ = lean_ctor_get(v___x_1257_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v___x_1257_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1298_ = v___x_1257_;
v_isShared_1299_ = v_isSharedCheck_1303_;
goto v_resetjp_1297_;
}
else
{
lean_inc(v_a_1296_);
lean_dec(v___x_1257_);
v___x_1298_ = lean_box(0);
v_isShared_1299_ = v_isSharedCheck_1303_;
goto v_resetjp_1297_;
}
v_resetjp_1297_:
{
lean_object* v___x_1301_; 
if (v_isShared_1299_ == 0)
{
v___x_1301_ = v___x_1298_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v_a_1296_);
v___x_1301_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
return v___x_1301_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor___boxed(lean_object* v_r_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_r_1305_, v_a_1306_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(lean_object* v_x_1309_, lean_object* v_x_1310_, lean_object* v___y_1311_){
_start:
{
if (lean_obj_tag(v_x_1309_) == 0)
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1313_ = l_List_reverse___redArg(v_x_1310_);
v___x_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1313_);
lean_ctor_set(v___x_1314_, 1, v___y_1311_);
v___x_1315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1315_, 0, v___x_1314_);
return v___x_1315_;
}
else
{
lean_object* v_head_1316_; lean_object* v_tail_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1375_; 
v_head_1316_ = lean_ctor_get(v_x_1309_, 0);
v_tail_1317_ = lean_ctor_get(v_x_1309_, 1);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_x_1309_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1319_ = v_x_1309_;
v_isShared_1320_ = v_isSharedCheck_1375_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_tail_1317_);
lean_inc(v_head_1316_);
lean_dec(v_x_1309_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1375_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
lean_object* v_ctor_1321_; lean_object* v_nfields_1322_; lean_object* v_rhs_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1374_; 
v_ctor_1321_ = lean_ctor_get(v_head_1316_, 0);
v_nfields_1322_ = lean_ctor_get(v_head_1316_, 1);
v_rhs_1323_ = lean_ctor_get(v_head_1316_, 2);
v_isSharedCheck_1374_ = !lean_is_exclusive(v_head_1316_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1325_ = v_head_1316_;
v_isShared_1326_ = v_isSharedCheck_1374_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_rhs_1323_);
lean_inc(v_nfields_1322_);
lean_inc(v_ctor_1321_);
lean_dec(v_head_1316_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1374_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___y_1328_; lean_object* v_fst_1329_; lean_object* v_snd_1330_; lean_object* v_fst_1339_; lean_object* v_snd_1340_; lean_object* v_exprs_1341_; lean_object* v_names_1357_; lean_object* v_exprs_1358_; lean_object* v___x_1359_; uint8_t v___x_1360_; 
v_names_1357_ = lean_ctor_get(v___y_1311_, 0);
v_exprs_1358_ = lean_ctor_get(v___y_1311_, 2);
v___x_1359_ = lean_array_get_size(v_names_1357_);
v___x_1360_ = lean_nat_dec_lt(v_ctor_1321_, v___x_1359_);
if (v___x_1360_ == 0)
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v_a_1365_; lean_object* v___x_1367_; uint8_t v_isShared_1368_; uint8_t v_isSharedCheck_1372_; 
lean_del_object(v___x_1325_);
lean_dec(v_rhs_1323_);
lean_dec(v_nfields_1322_);
lean_del_object(v___x_1319_);
lean_dec(v_tail_1317_);
lean_dec(v_x_1310_);
v___x_1361_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___x_1362_ = l_Nat_reprFast(v_ctor_1321_);
lean_dec(v_ctor_1321_);
v___x_1363_ = lean_string_append(v___x_1361_, v___x_1362_);
lean_dec_ref(v___x_1362_);
v___x_1364_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1363_, v___y_1311_);
lean_dec_ref(v___y_1311_);
lean_dec_ref(v___x_1363_);
v_a_1365_ = lean_ctor_get(v___x_1364_, 0);
v_isSharedCheck_1372_ = !lean_is_exclusive(v___x_1364_);
if (v_isSharedCheck_1372_ == 0)
{
v___x_1367_ = v___x_1364_;
v_isShared_1368_ = v_isSharedCheck_1372_;
goto v_resetjp_1366_;
}
else
{
lean_inc(v_a_1365_);
lean_dec(v___x_1364_);
v___x_1367_ = lean_box(0);
v_isShared_1368_ = v_isSharedCheck_1372_;
goto v_resetjp_1366_;
}
v_resetjp_1366_:
{
lean_object* v___x_1370_; 
if (v_isShared_1368_ == 0)
{
v___x_1370_ = v___x_1367_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v_a_1365_);
v___x_1370_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
return v___x_1370_;
}
}
}
else
{
lean_object* v___x_1373_; 
lean_inc_ref(v_exprs_1358_);
v___x_1373_ = lean_array_fget(v_names_1357_, v_ctor_1321_);
lean_dec(v_ctor_1321_);
v_fst_1339_ = v___x_1373_;
v_snd_1340_ = v___y_1311_;
v_exprs_1341_ = v_exprs_1358_;
goto v___jp_1338_;
}
v___jp_1327_:
{
lean_object* v___x_1332_; 
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 2, v_fst_1329_);
lean_ctor_set(v___x_1325_, 0, v___y_1328_);
v___x_1332_ = v___x_1325_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___y_1328_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v_nfields_1322_);
lean_ctor_set(v_reuseFailAlloc_1337_, 2, v_fst_1329_);
v___x_1332_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
lean_object* v___x_1334_; 
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 1, v_x_1310_);
lean_ctor_set(v___x_1319_, 0, v___x_1332_);
v___x_1334_ = v___x_1319_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1332_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v_x_1310_);
v___x_1334_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
v_x_1309_ = v_tail_1317_;
v_x_1310_ = v___x_1334_;
v___y_1311_ = v_snd_1330_;
goto _start;
}
}
}
v___jp_1338_:
{
lean_object* v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = lean_array_get_size(v_exprs_1341_);
v___x_1343_ = lean_nat_dec_lt(v_rhs_1323_, v___x_1342_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v_a_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1355_; 
lean_dec_ref(v_exprs_1341_);
lean_dec(v_fst_1339_);
lean_del_object(v___x_1325_);
lean_dec(v_nfields_1322_);
lean_del_object(v___x_1319_);
lean_dec(v_tail_1317_);
lean_dec(v_x_1310_);
v___x_1344_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1345_ = l_Nat_reprFast(v_rhs_1323_);
lean_dec(v_rhs_1323_);
v___x_1346_ = lean_string_append(v___x_1344_, v___x_1345_);
lean_dec_ref(v___x_1345_);
v___x_1347_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1346_, v_snd_1340_);
lean_dec_ref(v_snd_1340_);
lean_dec_ref(v___x_1346_);
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1355_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1350_ = v___x_1347_;
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_a_1348_);
lean_dec(v___x_1347_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_a_1348_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
else
{
lean_object* v___x_1356_; 
v___x_1356_ = lean_array_fget(v_exprs_1341_, v_rhs_1323_);
lean_dec(v_rhs_1323_);
lean_dec_ref(v_exprs_1341_);
v___y_1328_ = v_fst_1339_;
v_fst_1329_ = v___x_1356_;
v_snd_1330_ = v_snd_1340_;
goto v___jp_1327_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0___boxed(lean_object* v_x_1376_, lean_object* v_x_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_x_1376_, v_x_1377_, v___y_1378_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(lean_object* v_r_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v_cv_1384_; uint8_t v_isUnsafe_1385_; uint8_t v_k_1386_; lean_object* v_numIndices_1387_; lean_object* v_numMinors_1388_; lean_object* v_numMotives_1389_; lean_object* v_numParams_1390_; lean_object* v_rules_1391_; lean_object* v_all_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1474_; 
v_cv_1384_ = lean_ctor_get(v_r_1381_, 0);
v_isUnsafe_1385_ = lean_ctor_get_uint8(v_r_1381_, sizeof(void*)*7);
v_k_1386_ = lean_ctor_get_uint8(v_r_1381_, sizeof(void*)*7 + 1);
v_numIndices_1387_ = lean_ctor_get(v_r_1381_, 1);
v_numMinors_1388_ = lean_ctor_get(v_r_1381_, 2);
v_numMotives_1389_ = lean_ctor_get(v_r_1381_, 3);
v_numParams_1390_ = lean_ctor_get(v_r_1381_, 4);
v_rules_1391_ = lean_ctor_get(v_r_1381_, 5);
v_all_1392_ = lean_ctor_get(v_r_1381_, 6);
v_isSharedCheck_1474_ = !lean_is_exclusive(v_r_1381_);
if (v_isSharedCheck_1474_ == 0)
{
v___x_1394_ = v_r_1381_;
v_isShared_1395_ = v_isSharedCheck_1474_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_all_1392_);
lean_inc(v_rules_1391_);
lean_inc(v_numParams_1390_);
lean_inc(v_numMotives_1389_);
lean_inc(v_numMinors_1388_);
lean_inc(v_numIndices_1387_);
lean_inc(v_cv_1384_);
lean_dec(v_r_1381_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1474_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v___x_1396_; 
v___x_1396_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1384_, v_a_1382_);
if (lean_obj_tag(v___x_1396_) == 0)
{
lean_object* v_a_1397_; lean_object* v_fst_1398_; lean_object* v_snd_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; 
v_a_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc(v_a_1397_);
lean_dec_ref_known(v___x_1396_, 1);
v_fst_1398_ = lean_ctor_get(v_a_1397_, 0);
lean_inc(v_fst_1398_);
v_snd_1399_ = lean_ctor_get(v_a_1397_, 1);
lean_inc(v_snd_1399_);
lean_dec(v_a_1397_);
v___x_1400_ = lean_box(0);
v___x_1401_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductRec_spec__0(v_rules_1391_, v___x_1400_, v_snd_1399_);
if (lean_obj_tag(v___x_1401_) == 0)
{
lean_object* v_a_1402_; lean_object* v_fst_1403_; lean_object* v_snd_1404_; lean_object* v___x_1405_; 
v_a_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___x_1401_, 1);
v_fst_1403_ = lean_ctor_get(v_a_1402_, 0);
lean_inc(v_fst_1403_);
v_snd_1404_ = lean_ctor_get(v_a_1402_, 1);
lean_inc(v_snd_1404_);
lean_dec(v_a_1402_);
v___x_1405_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1392_, v_snd_1404_);
if (lean_obj_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1449_; 
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1408_ = v___x_1405_;
v_isShared_1409_ = v_isSharedCheck_1449_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1405_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1449_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v_snd_1410_; lean_object* v_fst_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1448_; 
v_snd_1410_ = lean_ctor_get(v_a_1406_, 1);
v_fst_1411_ = lean_ctor_get(v_a_1406_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v_a_1406_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1413_ = v_a_1406_;
v_isShared_1414_ = v_isSharedCheck_1448_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_snd_1410_);
lean_inc(v_fst_1411_);
lean_dec(v_a_1406_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1448_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v_name_1415_; lean_object* v_names_1416_; lean_object* v_levels_1417_; lean_object* v_exprs_1418_; lean_object* v_constMap_1419_; lean_object* v_constOrder_1420_; lean_object* v_lineNo_1421_; lean_object* v___x_1423_; 
v_name_1415_ = lean_ctor_get(v_fst_1398_, 0);
lean_inc(v_name_1415_);
v_names_1416_ = lean_ctor_get(v_snd_1410_, 0);
v_levels_1417_ = lean_ctor_get(v_snd_1410_, 1);
v_exprs_1418_ = lean_ctor_get(v_snd_1410_, 2);
v_constMap_1419_ = lean_ctor_get(v_snd_1410_, 3);
v_constOrder_1420_ = lean_ctor_get(v_snd_1410_, 4);
v_lineNo_1421_ = lean_ctor_get(v_snd_1410_, 5);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 6, v_fst_1403_);
lean_ctor_set(v___x_1394_, 5, v_numMinors_1388_);
lean_ctor_set(v___x_1394_, 4, v_numMotives_1389_);
lean_ctor_set(v___x_1394_, 3, v_numIndices_1387_);
lean_ctor_set(v___x_1394_, 2, v_numParams_1390_);
lean_ctor_set(v___x_1394_, 1, v_fst_1411_);
lean_ctor_set(v___x_1394_, 0, v_fst_1398_);
v___x_1423_ = v___x_1394_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v_fst_1398_);
lean_ctor_set(v_reuseFailAlloc_1447_, 1, v_fst_1411_);
lean_ctor_set(v_reuseFailAlloc_1447_, 2, v_numParams_1390_);
lean_ctor_set(v_reuseFailAlloc_1447_, 3, v_numIndices_1387_);
lean_ctor_set(v_reuseFailAlloc_1447_, 4, v_numMotives_1389_);
lean_ctor_set(v_reuseFailAlloc_1447_, 5, v_numMinors_1388_);
lean_ctor_set(v_reuseFailAlloc_1447_, 6, v_fst_1403_);
v___x_1423_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
lean_object* v___x_1424_; lean_object* v_names_1426_; lean_object* v_levels_1427_; lean_object* v_exprs_1428_; lean_object* v_constMap_1429_; lean_object* v_constOrder_1430_; lean_object* v_lineNo_1431_; uint8_t v___x_1442_; 
lean_ctor_set_uint8(v___x_1423_, sizeof(void*)*7, v_k_1386_);
lean_ctor_set_uint8(v___x_1423_, sizeof(void*)*7 + 1, v_isUnsafe_1385_);
v___x_1424_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
v___x_1442_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1419_, v_name_1415_);
if (v___x_1442_ == 0)
{
lean_inc(v_lineNo_1421_);
lean_inc_ref(v_constOrder_1420_);
lean_inc_ref(v_constMap_1419_);
lean_inc_ref(v_exprs_1418_);
lean_inc_ref(v_levels_1417_);
lean_inc_ref(v_names_1416_);
lean_dec(v_snd_1410_);
v_names_1426_ = v_names_1416_;
v_levels_1427_ = v_levels_1417_;
v_exprs_1428_ = v_exprs_1418_;
v_constMap_1429_ = v_constMap_1419_;
v_constOrder_1430_ = v_constOrder_1420_;
v_lineNo_1431_ = v_lineNo_1421_;
goto v___jp_1425_;
}
else
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
lean_dec_ref_known(v___x_1424_, 1);
lean_del_object(v___x_1413_);
lean_del_object(v___x_1408_);
v___x_1443_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1444_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1415_, v___x_1442_);
v___x_1445_ = lean_string_append(v___x_1443_, v___x_1444_);
lean_dec_ref(v___x_1444_);
v___x_1446_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1445_, v_snd_1410_);
lean_dec(v_snd_1410_);
lean_dec_ref(v___x_1445_);
return v___x_1446_;
}
v___jp_1425_:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1437_; 
v___x_1432_ = lean_box(0);
lean_inc(v_name_1415_);
v___x_1433_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1429_, v_name_1415_, v___x_1424_);
v___x_1434_ = lean_array_push(v_constOrder_1430_, v_name_1415_);
v___x_1435_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1435_, 0, v_names_1426_);
lean_ctor_set(v___x_1435_, 1, v_levels_1427_);
lean_ctor_set(v___x_1435_, 2, v_exprs_1428_);
lean_ctor_set(v___x_1435_, 3, v___x_1433_);
lean_ctor_set(v___x_1435_, 4, v___x_1434_);
lean_ctor_set(v___x_1435_, 5, v_lineNo_1431_);
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 1, v___x_1435_);
lean_ctor_set(v___x_1413_, 0, v___x_1432_);
v___x_1437_ = v___x_1413_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v___x_1435_);
v___x_1437_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
lean_object* v___x_1439_; 
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 0, v___x_1437_);
v___x_1439_ = v___x_1408_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1437_);
v___x_1439_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
return v___x_1439_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1457_; 
lean_dec(v_fst_1403_);
lean_dec(v_fst_1398_);
lean_del_object(v___x_1394_);
lean_dec(v_numParams_1390_);
lean_dec(v_numMotives_1389_);
lean_dec(v_numMinors_1388_);
lean_dec(v_numIndices_1387_);
v_a_1450_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1452_ = v___x_1405_;
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_a_1450_);
lean_dec(v___x_1405_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v___x_1455_; 
if (v_isShared_1453_ == 0)
{
v___x_1455_ = v___x_1452_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_a_1450_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
else
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1465_; 
lean_dec(v_fst_1398_);
lean_del_object(v___x_1394_);
lean_dec(v_all_1392_);
lean_dec(v_numParams_1390_);
lean_dec(v_numMotives_1389_);
lean_dec(v_numMinors_1388_);
lean_dec(v_numIndices_1387_);
v_a_1458_ = lean_ctor_get(v___x_1401_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1401_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1460_ = v___x_1401_;
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1401_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_a_1458_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
}
}
else
{
lean_object* v_a_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1473_; 
lean_del_object(v___x_1394_);
lean_dec(v_all_1392_);
lean_dec(v_rules_1391_);
lean_dec(v_numParams_1390_);
lean_dec(v_numMotives_1389_);
lean_dec(v_numMinors_1388_);
lean_dec(v_numIndices_1387_);
v_a_1466_ = lean_ctor_get(v___x_1396_, 0);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1468_ = v___x_1396_;
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_a_1466_);
lean_dec(v___x_1396_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1471_; 
if (v_isShared_1469_ == 0)
{
v___x_1471_ = v___x_1468_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v_a_1466_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec___boxed(lean_object* v_r_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_){
_start:
{
lean_object* v_res_1478_; 
v_res_1478_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_r_1475_, v_a_1476_);
return v_res_1478_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(lean_object* v_as_1479_, lean_object* v___y_1480_){
_start:
{
if (lean_obj_tag(v_as_1479_) == 0)
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = lean_box(0);
v___x_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
lean_ctor_set(v___x_1483_, 1, v___y_1480_);
v___x_1484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
return v___x_1484_;
}
else
{
lean_object* v_head_1485_; lean_object* v_tail_1486_; lean_object* v___x_1487_; 
v_head_1485_ = lean_ctor_get(v_as_1479_, 0);
lean_inc(v_head_1485_);
v_tail_1486_ = lean_ctor_get(v_as_1479_, 1);
lean_inc(v_tail_1486_);
lean_dec_ref_known(v_as_1479_, 2);
v___x_1487_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductCtor(v_head_1485_, v___y_1480_);
if (lean_obj_tag(v___x_1487_) == 0)
{
lean_object* v_a_1488_; lean_object* v_snd_1489_; 
v_a_1488_ = lean_ctor_get(v___x_1487_, 0);
lean_inc(v_a_1488_);
lean_dec_ref_known(v___x_1487_, 1);
v_snd_1489_ = lean_ctor_get(v_a_1488_, 1);
lean_inc(v_snd_1489_);
lean_dec(v_a_1488_);
v_as_1479_ = v_tail_1486_;
v___y_1480_ = v_snd_1489_;
goto _start;
}
else
{
lean_dec(v_tail_1486_);
return v___x_1487_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1___boxed(lean_object* v_as_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
lean_object* v_res_1494_; 
v_res_1494_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_as_1491_, v___y_1492_);
return v_res_1494_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(lean_object* v_as_1495_, lean_object* v___y_1496_){
_start:
{
if (lean_obj_tag(v_as_1495_) == 0)
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1498_ = lean_box(0);
v___x_1499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1498_);
lean_ctor_set(v___x_1499_, 1, v___y_1496_);
v___x_1500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
return v___x_1500_;
}
else
{
lean_object* v_head_1501_; lean_object* v_tail_1502_; lean_object* v___x_1503_; 
v_head_1501_ = lean_ctor_get(v_as_1495_, 0);
lean_inc(v_head_1501_);
v_tail_1502_ = lean_ctor_get(v_as_1495_, 1);
lean_inc(v_tail_1502_);
lean_dec_ref_known(v_as_1495_, 2);
v___x_1503_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductType(v_head_1501_, v___y_1496_);
if (lean_obj_tag(v___x_1503_) == 0)
{
lean_object* v_a_1504_; lean_object* v_snd_1505_; 
v_a_1504_ = lean_ctor_get(v___x_1503_, 0);
lean_inc(v_a_1504_);
lean_dec_ref_known(v___x_1503_, 1);
v_snd_1505_ = lean_ctor_get(v_a_1504_, 1);
lean_inc(v_snd_1505_);
lean_dec(v_a_1504_);
v_as_1495_ = v_tail_1502_;
v___y_1496_ = v_snd_1505_;
goto _start;
}
else
{
lean_dec(v_tail_1502_);
return v___x_1503_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0___boxed(lean_object* v_as_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_as_1507_, v___y_1508_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(lean_object* v_as_1511_, lean_object* v___y_1512_){
_start:
{
if (lean_obj_tag(v_as_1511_) == 0)
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1514_ = lean_box(0);
v___x_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1514_);
lean_ctor_set(v___x_1515_, 1, v___y_1512_);
v___x_1516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1515_);
return v___x_1516_;
}
else
{
lean_object* v_head_1517_; lean_object* v_tail_1518_; lean_object* v___x_1519_; 
v_head_1517_ = lean_ctor_get(v_as_1511_, 0);
lean_inc(v_head_1517_);
v_tail_1518_ = lean_ctor_get(v_as_1511_, 1);
lean_inc(v_tail_1518_);
lean_dec_ref_known(v_as_1511_, 2);
v___x_1519_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addInductRec(v_head_1517_, v___y_1512_);
if (lean_obj_tag(v___x_1519_) == 0)
{
lean_object* v_a_1520_; lean_object* v_snd_1521_; 
v_a_1520_ = lean_ctor_get(v___x_1519_, 0);
lean_inc(v_a_1520_);
lean_dec_ref_known(v___x_1519_, 1);
v_snd_1521_ = lean_ctor_get(v_a_1520_, 1);
lean_inc(v_snd_1521_);
lean_dec(v_a_1520_);
v_as_1511_ = v_tail_1518_;
v___y_1512_ = v_snd_1521_;
goto _start;
}
else
{
lean_dec(v_tail_1518_);
return v___x_1519_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2___boxed(lean_object* v_as_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_){
_start:
{
lean_object* v_res_1526_; 
v_res_1526_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_as_1523_, v___y_1524_);
return v_res_1526_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(lean_object* v_x_1536_, lean_object* v_a_1537_){
_start:
{
lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v_names_1542_; lean_object* v_levels_1543_; lean_object* v_exprs_1544_; lean_object* v_constMap_1545_; lean_object* v_constOrder_1546_; lean_object* v_lineNo_1547_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v_names_1557_; lean_object* v_levels_1558_; lean_object* v_exprs_1559_; lean_object* v_constMap_1560_; lean_object* v_constOrder_1561_; lean_object* v_lineNo_1562_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v_names_1572_; lean_object* v_levels_1573_; lean_object* v_exprs_1574_; lean_object* v_constMap_1575_; lean_object* v_constOrder_1576_; lean_object* v_lineNo_1577_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v_names_1587_; lean_object* v_levels_1588_; lean_object* v_exprs_1589_; lean_object* v_constMap_1590_; lean_object* v_constOrder_1591_; lean_object* v_lineNo_1592_; 
switch(lean_obj_tag(v_x_1536_))
{
case 0:
{
lean_object* v_cv_1599_; uint8_t v_isUnsafe_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1657_; 
v_cv_1599_ = lean_ctor_get(v_x_1536_, 0);
v_isUnsafe_1600_ = lean_ctor_get_uint8(v_x_1536_, sizeof(void*)*1);
v_isSharedCheck_1657_ = !lean_is_exclusive(v_x_1536_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1602_ = v_x_1536_;
v_isShared_1603_ = v_isSharedCheck_1657_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_cv_1599_);
lean_dec(v_x_1536_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1657_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1604_; 
v___x_1604_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1599_, v_a_1537_);
if (lean_obj_tag(v___x_1604_) == 0)
{
lean_object* v_a_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1648_; 
v_a_1605_ = lean_ctor_get(v___x_1604_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v___x_1604_);
if (v_isSharedCheck_1648_ == 0)
{
v___x_1607_ = v___x_1604_;
v_isShared_1608_ = v_isSharedCheck_1648_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_a_1605_);
lean_dec(v___x_1604_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1648_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v_fst_1609_; lean_object* v_snd_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1647_; 
v_fst_1609_ = lean_ctor_get(v_a_1605_, 0);
v_snd_1610_ = lean_ctor_get(v_a_1605_, 1);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_a_1605_);
if (v_isSharedCheck_1647_ == 0)
{
v___x_1612_ = v_a_1605_;
v_isShared_1613_ = v_isSharedCheck_1647_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_snd_1610_);
lean_inc(v_fst_1609_);
lean_dec(v_a_1605_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1647_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v_name_1614_; lean_object* v_names_1615_; lean_object* v_levels_1616_; lean_object* v_exprs_1617_; lean_object* v_constMap_1618_; lean_object* v_constOrder_1619_; lean_object* v_lineNo_1620_; lean_object* v___x_1622_; 
v_name_1614_ = lean_ctor_get(v_fst_1609_, 0);
lean_inc(v_name_1614_);
v_names_1615_ = lean_ctor_get(v_snd_1610_, 0);
v_levels_1616_ = lean_ctor_get(v_snd_1610_, 1);
v_exprs_1617_ = lean_ctor_get(v_snd_1610_, 2);
v_constMap_1618_ = lean_ctor_get(v_snd_1610_, 3);
v_constOrder_1619_ = lean_ctor_get(v_snd_1610_, 4);
v_lineNo_1620_ = lean_ctor_get(v_snd_1610_, 5);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v_fst_1609_);
v___x_1622_ = v___x_1602_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_fst_1609_);
lean_ctor_set_uint8(v_reuseFailAlloc_1646_, sizeof(void*)*1, v_isUnsafe_1600_);
v___x_1622_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
lean_object* v___x_1623_; lean_object* v_names_1625_; lean_object* v_levels_1626_; lean_object* v_exprs_1627_; lean_object* v_constMap_1628_; lean_object* v_constOrder_1629_; lean_object* v_lineNo_1630_; uint8_t v___x_1641_; 
v___x_1623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1622_);
v___x_1641_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1618_, v_name_1614_);
if (v___x_1641_ == 0)
{
lean_inc(v_lineNo_1620_);
lean_inc_ref(v_constOrder_1619_);
lean_inc_ref(v_constMap_1618_);
lean_inc_ref(v_exprs_1617_);
lean_inc_ref(v_levels_1616_);
lean_inc_ref(v_names_1615_);
lean_dec(v_snd_1610_);
v_names_1625_ = v_names_1615_;
v_levels_1626_ = v_levels_1616_;
v_exprs_1627_ = v_exprs_1617_;
v_constMap_1628_ = v_constMap_1618_;
v_constOrder_1629_ = v_constOrder_1619_;
v_lineNo_1630_ = v_lineNo_1620_;
goto v___jp_1624_;
}
else
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_dec_ref_known(v___x_1623_, 1);
lean_del_object(v___x_1612_);
lean_del_object(v___x_1607_);
v___x_1642_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1643_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1614_, v___x_1641_);
v___x_1644_ = lean_string_append(v___x_1642_, v___x_1643_);
lean_dec_ref(v___x_1643_);
v___x_1645_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1644_, v_snd_1610_);
lean_dec(v_snd_1610_);
lean_dec_ref(v___x_1644_);
return v___x_1645_;
}
v___jp_1624_:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1636_; 
v___x_1631_ = lean_box(0);
lean_inc(v_name_1614_);
v___x_1632_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1628_, v_name_1614_, v___x_1623_);
v___x_1633_ = lean_array_push(v_constOrder_1629_, v_name_1614_);
v___x_1634_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1634_, 0, v_names_1625_);
lean_ctor_set(v___x_1634_, 1, v_levels_1626_);
lean_ctor_set(v___x_1634_, 2, v_exprs_1627_);
lean_ctor_set(v___x_1634_, 3, v___x_1632_);
lean_ctor_set(v___x_1634_, 4, v___x_1633_);
lean_ctor_set(v___x_1634_, 5, v_lineNo_1630_);
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 1, v___x_1634_);
lean_ctor_set(v___x_1612_, 0, v___x_1631_);
v___x_1636_ = v___x_1612_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v___x_1634_);
v___x_1636_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___x_1638_; 
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 0, v___x_1636_);
v___x_1638_ = v___x_1607_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1636_);
v___x_1638_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
return v___x_1638_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1656_; 
lean_del_object(v___x_1602_);
v_a_1649_ = lean_ctor_get(v___x_1604_, 0);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1604_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1651_ = v___x_1604_;
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_a_1649_);
lean_dec(v___x_1604_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___x_1654_; 
if (v_isShared_1652_ == 0)
{
v___x_1654_ = v___x_1651_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_a_1649_);
v___x_1654_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
return v___x_1654_;
}
}
}
}
}
case 1:
{
lean_object* v_cv_1658_; lean_object* v_value_1659_; lean_object* v_hints_1660_; lean_object* v_safety_1661_; lean_object* v_all_1662_; lean_object* v___x_1663_; 
v_cv_1658_ = lean_ctor_get(v_x_1536_, 0);
lean_inc_ref(v_cv_1658_);
v_value_1659_ = lean_ctor_get(v_x_1536_, 1);
lean_inc(v_value_1659_);
v_hints_1660_ = lean_ctor_get(v_x_1536_, 2);
lean_inc(v_hints_1660_);
v_safety_1661_ = lean_ctor_get(v_x_1536_, 3);
lean_inc_ref(v_safety_1661_);
v_all_1662_ = lean_ctor_get(v_x_1536_, 4);
lean_inc(v_all_1662_);
lean_dec_ref_known(v_x_1536_, 5);
v___x_1663_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1658_, v_a_1537_);
if (lean_obj_tag(v___x_1663_) == 0)
{
lean_object* v_a_1664_; lean_object* v_fst_1665_; lean_object* v_snd_1666_; uint8_t v___y_1668_; lean_object* v___y_1669_; lean_object* v_fst_1670_; lean_object* v_snd_1671_; lean_object* v___y_1699_; uint8_t v_safety_1700_; lean_object* v___y_1701_; lean_object* v___y_1719_; 
v_a_1664_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_a_1664_);
lean_dec_ref_known(v___x_1663_, 1);
v_fst_1665_ = lean_ctor_get(v_a_1664_, 0);
lean_inc(v_fst_1665_);
v_snd_1666_ = lean_ctor_get(v_a_1664_, 1);
lean_inc(v_snd_1666_);
lean_dec(v_a_1664_);
switch(lean_obj_tag(v_hints_1660_))
{
case 0:
{
lean_object* v___x_1740_; 
v___x_1740_ = lean_box(1);
v___y_1719_ = v___x_1740_;
goto v___jp_1718_;
}
case 1:
{
lean_object* v___x_1741_; 
v___x_1741_ = lean_box(0);
v___y_1719_ = v___x_1741_;
goto v___jp_1718_;
}
default: 
{
lean_object* v_n_1742_; uint32_t v___x_1743_; lean_object* v___x_1744_; 
v_n_1742_ = lean_ctor_get(v_hints_1660_, 0);
lean_inc(v_n_1742_);
lean_dec_ref_known(v_hints_1660_, 1);
v___x_1743_ = lean_uint32_of_nat(v_n_1742_);
lean_dec(v_n_1742_);
v___x_1744_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_1744_, 0, v___x_1743_);
v___y_1719_ = v___x_1744_;
goto v___jp_1718_;
}
}
v___jp_1667_:
{
lean_object* v___x_1672_; 
v___x_1672_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1662_, v_snd_1671_);
if (lean_obj_tag(v___x_1672_) == 0)
{
lean_object* v_a_1673_; lean_object* v_snd_1674_; lean_object* v_fst_1675_; lean_object* v_name_1676_; lean_object* v_names_1677_; lean_object* v_levels_1678_; lean_object* v_exprs_1679_; lean_object* v_constMap_1680_; lean_object* v_constOrder_1681_; lean_object* v_lineNo_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; uint8_t v___x_1685_; 
v_a_1673_ = lean_ctor_get(v___x_1672_, 0);
lean_inc(v_a_1673_);
lean_dec_ref_known(v___x_1672_, 1);
v_snd_1674_ = lean_ctor_get(v_a_1673_, 1);
lean_inc(v_snd_1674_);
v_fst_1675_ = lean_ctor_get(v_a_1673_, 0);
lean_inc(v_fst_1675_);
lean_dec(v_a_1673_);
v_name_1676_ = lean_ctor_get(v_fst_1665_, 0);
lean_inc(v_name_1676_);
v_names_1677_ = lean_ctor_get(v_snd_1674_, 0);
v_levels_1678_ = lean_ctor_get(v_snd_1674_, 1);
v_exprs_1679_ = lean_ctor_get(v_snd_1674_, 2);
v_constMap_1680_ = lean_ctor_get(v_snd_1674_, 3);
v_constOrder_1681_ = lean_ctor_get(v_snd_1674_, 4);
v_lineNo_1682_ = lean_ctor_get(v_snd_1674_, 5);
v___x_1683_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1683_, 0, v_fst_1665_);
lean_ctor_set(v___x_1683_, 1, v_fst_1670_);
lean_ctor_set(v___x_1683_, 2, v___y_1669_);
lean_ctor_set(v___x_1683_, 3, v_fst_1675_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*4, v___y_1668_);
v___x_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1684_, 0, v___x_1683_);
v___x_1685_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1680_, v_name_1676_);
if (v___x_1685_ == 0)
{
lean_inc(v_lineNo_1682_);
lean_inc_ref(v_constOrder_1681_);
lean_inc_ref(v_constMap_1680_);
lean_inc_ref(v_exprs_1679_);
lean_inc_ref(v_levels_1678_);
lean_inc_ref(v_names_1677_);
lean_dec(v_snd_1674_);
v___y_1570_ = v_name_1676_;
v___y_1571_ = v___x_1684_;
v_names_1572_ = v_names_1677_;
v_levels_1573_ = v_levels_1678_;
v_exprs_1574_ = v_exprs_1679_;
v_constMap_1575_ = v_constMap_1680_;
v_constOrder_1576_ = v_constOrder_1681_;
v_lineNo_1577_ = v_lineNo_1682_;
goto v___jp_1569_;
}
else
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
lean_dec_ref_known(v___x_1684_, 1);
v___x_1686_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1687_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1676_, v___x_1685_);
v___x_1688_ = lean_string_append(v___x_1686_, v___x_1687_);
lean_dec_ref(v___x_1687_);
v___x_1689_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1688_, v_snd_1674_);
lean_dec(v_snd_1674_);
lean_dec_ref(v___x_1688_);
return v___x_1689_;
}
}
else
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1697_; 
lean_dec_ref(v_fst_1670_);
lean_dec(v___y_1669_);
lean_dec(v_fst_1665_);
v_a_1690_ = lean_ctor_get(v___x_1672_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1672_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1692_ = v___x_1672_;
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v___x_1672_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1695_; 
if (v_isShared_1693_ == 0)
{
v___x_1695_ = v___x_1692_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_a_1690_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
v___jp_1698_:
{
lean_object* v_exprs_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v_exprs_1702_ = lean_ctor_get(v___y_1701_, 2);
v___x_1703_ = lean_array_get_size(v_exprs_1702_);
v___x_1704_ = lean_nat_dec_lt(v_value_1659_, v___x_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v_a_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1716_; 
lean_dec(v___y_1699_);
lean_dec(v_fst_1665_);
lean_dec(v_all_1662_);
v___x_1705_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1706_ = l_Nat_reprFast(v_value_1659_);
lean_dec(v_value_1659_);
v___x_1707_ = lean_string_append(v___x_1705_, v___x_1706_);
lean_dec_ref(v___x_1706_);
v___x_1708_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1707_, v___y_1701_);
lean_dec_ref(v___y_1701_);
lean_dec_ref(v___x_1707_);
v_a_1709_ = lean_ctor_get(v___x_1708_, 0);
v_isSharedCheck_1716_ = !lean_is_exclusive(v___x_1708_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1711_ = v___x_1708_;
v_isShared_1712_ = v_isSharedCheck_1716_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_a_1709_);
lean_dec(v___x_1708_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1716_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1714_; 
if (v_isShared_1712_ == 0)
{
v___x_1714_ = v___x_1711_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v_a_1709_);
v___x_1714_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
return v___x_1714_;
}
}
}
else
{
lean_object* v___x_1717_; 
v___x_1717_ = lean_array_fget(v_exprs_1702_, v_value_1659_);
lean_dec(v_value_1659_);
v___y_1668_ = v_safety_1700_;
v___y_1669_ = v___y_1699_;
v_fst_1670_ = v___x_1717_;
v_snd_1671_ = v___y_1701_;
goto v___jp_1667_;
}
}
v___jp_1718_:
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1720_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__0));
v___x_1721_ = lean_string_dec_eq(v_safety_1661_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; uint8_t v___x_1723_; 
v___x_1722_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__1));
v___x_1723_ = lean_string_dec_eq(v_safety_1661_, v___x_1722_);
if (v___x_1723_ == 0)
{
lean_object* v___x_1724_; uint8_t v___x_1725_; 
v___x_1724_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__2));
v___x_1725_ = lean_string_dec_eq(v_safety_1661_, v___x_1724_);
if (v___x_1725_ == 0)
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v_a_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1736_; 
lean_dec(v___y_1719_);
lean_dec(v_fst_1665_);
lean_dec(v_all_1662_);
lean_dec(v_value_1659_);
v___x_1726_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__3));
v___x_1727_ = lean_string_append(v___x_1726_, v_safety_1661_);
lean_dec_ref(v_safety_1661_);
v___x_1728_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1727_, v_snd_1666_);
lean_dec(v_snd_1666_);
lean_dec_ref(v___x_1727_);
v_a_1729_ = lean_ctor_get(v___x_1728_, 0);
v_isSharedCheck_1736_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_1736_ == 0)
{
v___x_1731_ = v___x_1728_;
v_isShared_1732_ = v_isSharedCheck_1736_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_a_1729_);
lean_dec(v___x_1728_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1736_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1734_; 
if (v_isShared_1732_ == 0)
{
v___x_1734_ = v___x_1731_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v_a_1729_);
v___x_1734_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
return v___x_1734_;
}
}
}
else
{
uint8_t v___x_1737_; 
lean_dec_ref(v_safety_1661_);
v___x_1737_ = 2;
v___y_1699_ = v___y_1719_;
v_safety_1700_ = v___x_1737_;
v___y_1701_ = v_snd_1666_;
goto v___jp_1698_;
}
}
else
{
uint8_t v___x_1738_; 
lean_dec_ref(v_safety_1661_);
v___x_1738_ = 1;
v___y_1699_ = v___y_1719_;
v_safety_1700_ = v___x_1738_;
v___y_1701_ = v_snd_1666_;
goto v___jp_1698_;
}
}
else
{
uint8_t v___x_1739_; 
lean_dec_ref(v_safety_1661_);
v___x_1739_ = 0;
v___y_1699_ = v___y_1719_;
v_safety_1700_ = v___x_1739_;
v___y_1701_ = v_snd_1666_;
goto v___jp_1698_;
}
}
}
else
{
lean_object* v_a_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1752_; 
lean_dec(v_all_1662_);
lean_dec_ref(v_safety_1661_);
lean_dec(v_hints_1660_);
lean_dec(v_value_1659_);
v_a_1745_ = lean_ctor_get(v___x_1663_, 0);
v_isSharedCheck_1752_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1752_ == 0)
{
v___x_1747_ = v___x_1663_;
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_a_1745_);
lean_dec(v___x_1663_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1750_; 
if (v_isShared_1748_ == 0)
{
v___x_1750_ = v___x_1747_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v_a_1745_);
v___x_1750_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
return v___x_1750_;
}
}
}
}
case 2:
{
lean_object* v_cv_1753_; lean_object* v_value_1754_; lean_object* v_all_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1818_; 
v_cv_1753_ = lean_ctor_get(v_x_1536_, 0);
v_value_1754_ = lean_ctor_get(v_x_1536_, 1);
v_all_1755_ = lean_ctor_get(v_x_1536_, 2);
v_isSharedCheck_1818_ = !lean_is_exclusive(v_x_1536_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1757_ = v_x_1536_;
v_isShared_1758_ = v_isSharedCheck_1818_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_all_1755_);
lean_inc(v_value_1754_);
lean_inc(v_cv_1753_);
lean_dec(v_x_1536_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1818_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v___x_1759_; 
v___x_1759_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1753_, v_a_1537_);
if (lean_obj_tag(v___x_1759_) == 0)
{
lean_object* v_a_1760_; lean_object* v_fst_1761_; lean_object* v_snd_1762_; lean_object* v_fst_1764_; lean_object* v_snd_1765_; lean_object* v_exprs_1794_; lean_object* v___x_1795_; uint8_t v___x_1796_; 
v_a_1760_ = lean_ctor_get(v___x_1759_, 0);
lean_inc(v_a_1760_);
lean_dec_ref_known(v___x_1759_, 1);
v_fst_1761_ = lean_ctor_get(v_a_1760_, 0);
lean_inc(v_fst_1761_);
v_snd_1762_ = lean_ctor_get(v_a_1760_, 1);
lean_inc(v_snd_1762_);
lean_dec(v_a_1760_);
v_exprs_1794_ = lean_ctor_get(v_snd_1762_, 2);
v___x_1795_ = lean_array_get_size(v_exprs_1794_);
v___x_1796_ = lean_nat_dec_lt(v_value_1754_, v___x_1795_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v_a_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1808_; 
lean_dec(v_fst_1761_);
lean_del_object(v___x_1757_);
lean_dec(v_all_1755_);
v___x_1797_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1798_ = l_Nat_reprFast(v_value_1754_);
lean_dec(v_value_1754_);
v___x_1799_ = lean_string_append(v___x_1797_, v___x_1798_);
lean_dec_ref(v___x_1798_);
v___x_1800_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1799_, v_snd_1762_);
lean_dec(v_snd_1762_);
lean_dec_ref(v___x_1799_);
v_a_1801_ = lean_ctor_get(v___x_1800_, 0);
v_isSharedCheck_1808_ = !lean_is_exclusive(v___x_1800_);
if (v_isSharedCheck_1808_ == 0)
{
v___x_1803_ = v___x_1800_;
v_isShared_1804_ = v_isSharedCheck_1808_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_a_1801_);
lean_dec(v___x_1800_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1808_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1806_; 
if (v_isShared_1804_ == 0)
{
v___x_1806_ = v___x_1803_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v_a_1801_);
v___x_1806_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
return v___x_1806_;
}
}
}
else
{
lean_object* v___x_1809_; 
v___x_1809_ = lean_array_fget(v_exprs_1794_, v_value_1754_);
lean_dec(v_value_1754_);
v_fst_1764_ = v___x_1809_;
v_snd_1765_ = v_snd_1762_;
goto v___jp_1763_;
}
v___jp_1763_:
{
lean_object* v___x_1766_; 
v___x_1766_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1755_, v_snd_1765_);
if (lean_obj_tag(v___x_1766_) == 0)
{
lean_object* v_a_1767_; lean_object* v_snd_1768_; lean_object* v_fst_1769_; lean_object* v_name_1770_; lean_object* v_names_1771_; lean_object* v_levels_1772_; lean_object* v_exprs_1773_; lean_object* v_constMap_1774_; lean_object* v_constOrder_1775_; lean_object* v_lineNo_1776_; lean_object* v___x_1778_; 
v_a_1767_ = lean_ctor_get(v___x_1766_, 0);
lean_inc(v_a_1767_);
lean_dec_ref_known(v___x_1766_, 1);
v_snd_1768_ = lean_ctor_get(v_a_1767_, 1);
lean_inc(v_snd_1768_);
v_fst_1769_ = lean_ctor_get(v_a_1767_, 0);
lean_inc(v_fst_1769_);
lean_dec(v_a_1767_);
v_name_1770_ = lean_ctor_get(v_fst_1761_, 0);
lean_inc(v_name_1770_);
v_names_1771_ = lean_ctor_get(v_snd_1768_, 0);
v_levels_1772_ = lean_ctor_get(v_snd_1768_, 1);
v_exprs_1773_ = lean_ctor_get(v_snd_1768_, 2);
v_constMap_1774_ = lean_ctor_get(v_snd_1768_, 3);
v_constOrder_1775_ = lean_ctor_get(v_snd_1768_, 4);
v_lineNo_1776_ = lean_ctor_get(v_snd_1768_, 5);
if (v_isShared_1758_ == 0)
{
lean_ctor_set_tag(v___x_1757_, 0);
lean_ctor_set(v___x_1757_, 2, v_fst_1769_);
lean_ctor_set(v___x_1757_, 1, v_fst_1764_);
lean_ctor_set(v___x_1757_, 0, v_fst_1761_);
v___x_1778_ = v___x_1757_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_fst_1761_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_fst_1764_);
lean_ctor_set(v_reuseFailAlloc_1785_, 2, v_fst_1769_);
v___x_1778_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1779_; uint8_t v___x_1780_; 
v___x_1779_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1778_);
v___x_1780_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1774_, v_name_1770_);
if (v___x_1780_ == 0)
{
lean_inc(v_lineNo_1776_);
lean_inc_ref(v_constOrder_1775_);
lean_inc_ref(v_constMap_1774_);
lean_inc_ref(v_exprs_1773_);
lean_inc_ref(v_levels_1772_);
lean_inc_ref(v_names_1771_);
lean_dec(v_snd_1768_);
v___y_1555_ = v_name_1770_;
v___y_1556_ = v___x_1779_;
v_names_1557_ = v_names_1771_;
v_levels_1558_ = v_levels_1772_;
v_exprs_1559_ = v_exprs_1773_;
v_constMap_1560_ = v_constMap_1774_;
v_constOrder_1561_ = v_constOrder_1775_;
v_lineNo_1562_ = v_lineNo_1776_;
goto v___jp_1554_;
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
lean_dec_ref_known(v___x_1779_, 1);
v___x_1781_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1782_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1770_, v___x_1780_);
v___x_1783_ = lean_string_append(v___x_1781_, v___x_1782_);
lean_dec_ref(v___x_1782_);
v___x_1784_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1783_, v_snd_1768_);
lean_dec(v_snd_1768_);
lean_dec_ref(v___x_1783_);
return v___x_1784_;
}
}
}
else
{
lean_object* v_a_1786_; lean_object* v___x_1788_; uint8_t v_isShared_1789_; uint8_t v_isSharedCheck_1793_; 
lean_dec_ref(v_fst_1764_);
lean_dec(v_fst_1761_);
lean_del_object(v___x_1757_);
v_a_1786_ = lean_ctor_get(v___x_1766_, 0);
v_isSharedCheck_1793_ = !lean_is_exclusive(v___x_1766_);
if (v_isSharedCheck_1793_ == 0)
{
v___x_1788_ = v___x_1766_;
v_isShared_1789_ = v_isSharedCheck_1793_;
goto v_resetjp_1787_;
}
else
{
lean_inc(v_a_1786_);
lean_dec(v___x_1766_);
v___x_1788_ = lean_box(0);
v_isShared_1789_ = v_isSharedCheck_1793_;
goto v_resetjp_1787_;
}
v_resetjp_1787_:
{
lean_object* v___x_1791_; 
if (v_isShared_1789_ == 0)
{
v___x_1791_ = v___x_1788_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_a_1786_);
v___x_1791_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
return v___x_1791_;
}
}
}
}
}
else
{
lean_object* v_a_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1817_; 
lean_del_object(v___x_1757_);
lean_dec(v_all_1755_);
lean_dec(v_value_1754_);
v_a_1810_ = lean_ctor_get(v___x_1759_, 0);
v_isSharedCheck_1817_ = !lean_is_exclusive(v___x_1759_);
if (v_isSharedCheck_1817_ == 0)
{
v___x_1812_ = v___x_1759_;
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_a_1810_);
lean_dec(v___x_1759_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1815_; 
if (v_isShared_1813_ == 0)
{
v___x_1815_ = v___x_1812_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_a_1810_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
}
}
case 3:
{
lean_object* v_cv_1819_; lean_object* v_value_1820_; uint8_t v_isUnsafe_1821_; lean_object* v_all_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1885_; 
v_cv_1819_ = lean_ctor_get(v_x_1536_, 0);
v_value_1820_ = lean_ctor_get(v_x_1536_, 1);
v_isUnsafe_1821_ = lean_ctor_get_uint8(v_x_1536_, sizeof(void*)*3);
v_all_1822_ = lean_ctor_get(v_x_1536_, 2);
v_isSharedCheck_1885_ = !lean_is_exclusive(v_x_1536_);
if (v_isSharedCheck_1885_ == 0)
{
v___x_1824_ = v_x_1536_;
v_isShared_1825_ = v_isSharedCheck_1885_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_all_1822_);
lean_inc(v_value_1820_);
lean_inc(v_cv_1819_);
lean_dec(v_x_1536_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1885_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v___x_1826_; 
v___x_1826_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1819_, v_a_1537_);
if (lean_obj_tag(v___x_1826_) == 0)
{
lean_object* v_a_1827_; lean_object* v_fst_1828_; lean_object* v_snd_1829_; lean_object* v_fst_1831_; lean_object* v_snd_1832_; lean_object* v_exprs_1861_; lean_object* v___x_1862_; uint8_t v___x_1863_; 
v_a_1827_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_a_1827_);
lean_dec_ref_known(v___x_1826_, 1);
v_fst_1828_ = lean_ctor_get(v_a_1827_, 0);
lean_inc(v_fst_1828_);
v_snd_1829_ = lean_ctor_get(v_a_1827_, 1);
lean_inc(v_snd_1829_);
lean_dec(v_a_1827_);
v_exprs_1861_ = lean_ctor_get(v_snd_1829_, 2);
v___x_1862_ = lean_array_get_size(v_exprs_1861_);
v___x_1863_ = lean_nat_dec_lt(v_value_1820_, v___x_1862_);
if (v___x_1863_ == 0)
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v_a_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1875_; 
lean_dec(v_fst_1828_);
lean_del_object(v___x_1824_);
lean_dec(v_all_1822_);
v___x_1864_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1865_ = l_Nat_reprFast(v_value_1820_);
lean_dec(v_value_1820_);
v___x_1866_ = lean_string_append(v___x_1864_, v___x_1865_);
lean_dec_ref(v___x_1865_);
v___x_1867_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1866_, v_snd_1829_);
lean_dec(v_snd_1829_);
lean_dec_ref(v___x_1866_);
v_a_1868_ = lean_ctor_get(v___x_1867_, 0);
v_isSharedCheck_1875_ = !lean_is_exclusive(v___x_1867_);
if (v_isSharedCheck_1875_ == 0)
{
v___x_1870_ = v___x_1867_;
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_a_1868_);
lean_dec(v___x_1867_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1873_; 
if (v_isShared_1871_ == 0)
{
v___x_1873_ = v___x_1870_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_a_1868_);
v___x_1873_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
return v___x_1873_;
}
}
}
else
{
lean_object* v___x_1876_; 
v___x_1876_ = lean_array_fget(v_exprs_1861_, v_value_1820_);
lean_dec(v_value_1820_);
v_fst_1831_ = v___x_1876_;
v_snd_1832_ = v_snd_1829_;
goto v___jp_1830_;
}
v___jp_1830_:
{
lean_object* v___x_1833_; 
v___x_1833_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNames(v_all_1822_, v_snd_1832_);
if (lean_obj_tag(v___x_1833_) == 0)
{
lean_object* v_a_1834_; lean_object* v_snd_1835_; lean_object* v_fst_1836_; lean_object* v_name_1837_; lean_object* v_names_1838_; lean_object* v_levels_1839_; lean_object* v_exprs_1840_; lean_object* v_constMap_1841_; lean_object* v_constOrder_1842_; lean_object* v_lineNo_1843_; lean_object* v___x_1845_; 
v_a_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_a_1834_);
lean_dec_ref_known(v___x_1833_, 1);
v_snd_1835_ = lean_ctor_get(v_a_1834_, 1);
lean_inc(v_snd_1835_);
v_fst_1836_ = lean_ctor_get(v_a_1834_, 0);
lean_inc(v_fst_1836_);
lean_dec(v_a_1834_);
v_name_1837_ = lean_ctor_get(v_fst_1828_, 0);
lean_inc(v_name_1837_);
v_names_1838_ = lean_ctor_get(v_snd_1835_, 0);
v_levels_1839_ = lean_ctor_get(v_snd_1835_, 1);
v_exprs_1840_ = lean_ctor_get(v_snd_1835_, 2);
v_constMap_1841_ = lean_ctor_get(v_snd_1835_, 3);
v_constOrder_1842_ = lean_ctor_get(v_snd_1835_, 4);
v_lineNo_1843_ = lean_ctor_get(v_snd_1835_, 5);
if (v_isShared_1825_ == 0)
{
lean_ctor_set_tag(v___x_1824_, 0);
lean_ctor_set(v___x_1824_, 2, v_fst_1836_);
lean_ctor_set(v___x_1824_, 1, v_fst_1831_);
lean_ctor_set(v___x_1824_, 0, v_fst_1828_);
v___x_1845_ = v___x_1824_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_fst_1828_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v_fst_1831_);
lean_ctor_set(v_reuseFailAlloc_1852_, 2, v_fst_1836_);
lean_ctor_set_uint8(v_reuseFailAlloc_1852_, sizeof(void*)*3, v_isUnsafe_1821_);
v___x_1845_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
lean_object* v___x_1846_; uint8_t v___x_1847_; 
v___x_1846_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1845_);
v___x_1847_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1841_, v_name_1837_);
if (v___x_1847_ == 0)
{
lean_inc(v_lineNo_1843_);
lean_inc_ref(v_constOrder_1842_);
lean_inc_ref(v_constMap_1841_);
lean_inc_ref(v_exprs_1840_);
lean_inc_ref(v_levels_1839_);
lean_inc_ref(v_names_1838_);
lean_dec(v_snd_1835_);
v___y_1585_ = v___x_1846_;
v___y_1586_ = v_name_1837_;
v_names_1587_ = v_names_1838_;
v_levels_1588_ = v_levels_1839_;
v_exprs_1589_ = v_exprs_1840_;
v_constMap_1590_ = v_constMap_1841_;
v_constOrder_1591_ = v_constOrder_1842_;
v_lineNo_1592_ = v_lineNo_1843_;
goto v___jp_1584_;
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
lean_dec_ref_known(v___x_1846_, 1);
v___x_1848_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1849_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1837_, v___x_1847_);
v___x_1850_ = lean_string_append(v___x_1848_, v___x_1849_);
lean_dec_ref(v___x_1849_);
v___x_1851_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1850_, v_snd_1835_);
lean_dec(v_snd_1835_);
lean_dec_ref(v___x_1850_);
return v___x_1851_;
}
}
}
else
{
lean_object* v_a_1853_; lean_object* v___x_1855_; uint8_t v_isShared_1856_; uint8_t v_isSharedCheck_1860_; 
lean_dec_ref(v_fst_1831_);
lean_dec(v_fst_1828_);
lean_del_object(v___x_1824_);
v_a_1853_ = lean_ctor_get(v___x_1833_, 0);
v_isSharedCheck_1860_ = !lean_is_exclusive(v___x_1833_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1855_ = v___x_1833_;
v_isShared_1856_ = v_isSharedCheck_1860_;
goto v_resetjp_1854_;
}
else
{
lean_inc(v_a_1853_);
lean_dec(v___x_1833_);
v___x_1855_ = lean_box(0);
v_isShared_1856_ = v_isSharedCheck_1860_;
goto v_resetjp_1854_;
}
v_resetjp_1854_:
{
lean_object* v___x_1858_; 
if (v_isShared_1856_ == 0)
{
v___x_1858_ = v___x_1855_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v_a_1853_);
v___x_1858_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
return v___x_1858_;
}
}
}
}
}
else
{
lean_object* v_a_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1884_; 
lean_del_object(v___x_1824_);
lean_dec(v_all_1822_);
lean_dec(v_value_1820_);
v_a_1877_ = lean_ctor_get(v___x_1826_, 0);
v_isSharedCheck_1884_ = !lean_is_exclusive(v___x_1826_);
if (v_isSharedCheck_1884_ == 0)
{
v___x_1879_ = v___x_1826_;
v_isShared_1880_ = v_isSharedCheck_1884_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_a_1877_);
lean_dec(v___x_1826_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1884_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
lean_object* v___x_1882_; 
if (v_isShared_1880_ == 0)
{
v___x_1882_ = v___x_1879_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v_a_1877_);
v___x_1882_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
return v___x_1882_;
}
}
}
}
}
case 4:
{
lean_object* v_cv_1886_; lean_object* v_kind_1887_; lean_object* v___x_1888_; 
v_cv_1886_ = lean_ctor_get(v_x_1536_, 0);
lean_inc_ref(v_cv_1886_);
v_kind_1887_ = lean_ctor_get(v_x_1536_, 1);
lean_inc_ref(v_kind_1887_);
lean_dec_ref_known(v_x_1536_, 2);
v___x_1888_ = l___private_LeanExport_Parse_0__LeanExport_Parse_constantVal(v_cv_1886_, v_a_1537_);
if (lean_obj_tag(v___x_1888_) == 0)
{
lean_object* v_a_1889_; lean_object* v_fst_1890_; lean_object* v_snd_1891_; uint8_t v_kind_1893_; lean_object* v___y_1894_; lean_object* v___x_1909_; uint8_t v___x_1910_; 
v_a_1889_ = lean_ctor_get(v___x_1888_, 0);
lean_inc(v_a_1889_);
lean_dec_ref_known(v___x_1888_, 1);
v_fst_1890_ = lean_ctor_get(v_a_1889_, 0);
lean_inc(v_fst_1890_);
v_snd_1891_ = lean_ctor_get(v_a_1889_, 1);
lean_inc(v_snd_1891_);
lean_dec(v_a_1889_);
v___x_1909_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__4));
v___x_1910_ = lean_string_dec_eq(v_kind_1887_, v___x_1909_);
if (v___x_1910_ == 0)
{
lean_object* v___x_1911_; uint8_t v___x_1912_; 
v___x_1911_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__5));
v___x_1912_ = lean_string_dec_eq(v_kind_1887_, v___x_1911_);
if (v___x_1912_ == 0)
{
lean_object* v___x_1913_; uint8_t v___x_1914_; 
v___x_1913_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__6));
v___x_1914_ = lean_string_dec_eq(v_kind_1887_, v___x_1913_);
if (v___x_1914_ == 0)
{
lean_object* v___x_1915_; uint8_t v___x_1916_; 
v___x_1915_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__7));
v___x_1916_ = lean_string_dec_eq(v_kind_1887_, v___x_1915_);
if (v___x_1916_ == 0)
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v_a_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1927_; 
lean_dec(v_fst_1890_);
v___x_1917_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___closed__8));
v___x_1918_ = lean_string_append(v___x_1917_, v_kind_1887_);
lean_dec_ref(v_kind_1887_);
v___x_1919_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1918_, v_snd_1891_);
lean_dec(v_snd_1891_);
lean_dec_ref(v___x_1918_);
v_a_1920_ = lean_ctor_get(v___x_1919_, 0);
v_isSharedCheck_1927_ = !lean_is_exclusive(v___x_1919_);
if (v_isSharedCheck_1927_ == 0)
{
v___x_1922_ = v___x_1919_;
v_isShared_1923_ = v_isSharedCheck_1927_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_a_1920_);
lean_dec(v___x_1919_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1927_;
goto v_resetjp_1921_;
}
v_resetjp_1921_:
{
lean_object* v___x_1925_; 
if (v_isShared_1923_ == 0)
{
v___x_1925_ = v___x_1922_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_a_1920_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
}
else
{
uint8_t v___x_1928_; 
lean_dec_ref(v_kind_1887_);
v___x_1928_ = 3;
v_kind_1893_ = v___x_1928_;
v___y_1894_ = v_snd_1891_;
goto v___jp_1892_;
}
}
else
{
uint8_t v___x_1929_; 
lean_dec_ref(v_kind_1887_);
v___x_1929_ = 2;
v_kind_1893_ = v___x_1929_;
v___y_1894_ = v_snd_1891_;
goto v___jp_1892_;
}
}
else
{
uint8_t v___x_1930_; 
lean_dec_ref(v_kind_1887_);
v___x_1930_ = 1;
v_kind_1893_ = v___x_1930_;
v___y_1894_ = v_snd_1891_;
goto v___jp_1892_;
}
}
else
{
uint8_t v___x_1931_; 
lean_dec_ref(v_kind_1887_);
v___x_1931_ = 0;
v_kind_1893_ = v___x_1931_;
v___y_1894_ = v_snd_1891_;
goto v___jp_1892_;
}
v___jp_1892_:
{
lean_object* v_name_1895_; lean_object* v_names_1896_; lean_object* v_levels_1897_; lean_object* v_exprs_1898_; lean_object* v_constMap_1899_; lean_object* v_constOrder_1900_; lean_object* v_lineNo_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; 
v_name_1895_ = lean_ctor_get(v_fst_1890_, 0);
lean_inc(v_name_1895_);
v_names_1896_ = lean_ctor_get(v___y_1894_, 0);
v_levels_1897_ = lean_ctor_get(v___y_1894_, 1);
v_exprs_1898_ = lean_ctor_get(v___y_1894_, 2);
v_constMap_1899_ = lean_ctor_get(v___y_1894_, 3);
v_constOrder_1900_ = lean_ctor_get(v___y_1894_, 4);
v_lineNo_1901_ = lean_ctor_get(v___y_1894_, 5);
v___x_1902_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1902_, 0, v_fst_1890_);
lean_ctor_set_uint8(v___x_1902_, sizeof(void*)*1, v_kind_1893_);
v___x_1903_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1902_);
v___x_1904_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__1___redArg(v_constMap_1899_, v_name_1895_);
if (v___x_1904_ == 0)
{
lean_inc(v_lineNo_1901_);
lean_inc_ref(v_constOrder_1900_);
lean_inc_ref(v_constMap_1899_);
lean_inc_ref(v_exprs_1898_);
lean_inc_ref(v_levels_1897_);
lean_inc_ref(v_names_1896_);
lean_dec_ref(v___y_1894_);
v___y_1540_ = v___x_1903_;
v___y_1541_ = v_name_1895_;
v_names_1542_ = v_names_1896_;
v_levels_1543_ = v_levels_1897_;
v_exprs_1544_ = v_exprs_1898_;
v_constMap_1545_ = v_constMap_1899_;
v_constOrder_1546_ = v_constOrder_1900_;
v_lineNo_1547_ = v_lineNo_1901_;
goto v___jp_1539_;
}
else
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; 
lean_dec_ref_known(v___x_1903_, 1);
v___x_1905_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_1906_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1895_, v___x_1904_);
v___x_1907_ = lean_string_append(v___x_1905_, v___x_1906_);
lean_dec_ref(v___x_1906_);
v___x_1908_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_1907_, v___y_1894_);
lean_dec_ref(v___y_1894_);
lean_dec_ref(v___x_1907_);
return v___x_1908_;
}
}
}
else
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
lean_dec_ref(v_kind_1887_);
v_a_1932_ = lean_ctor_get(v___x_1888_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___x_1888_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1934_ = v___x_1888_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1888_);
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
}
default: 
{
lean_object* v_types_1940_; lean_object* v_ctors_1941_; lean_object* v_recs_1942_; lean_object* v___x_1943_; 
v_types_1940_ = lean_ctor_get(v_x_1536_, 0);
lean_inc(v_types_1940_);
v_ctors_1941_ = lean_ctor_get(v_x_1536_, 1);
lean_inc(v_ctors_1941_);
v_recs_1942_ = lean_ctor_get(v_x_1536_, 2);
lean_inc(v_recs_1942_);
lean_dec_ref_known(v_x_1536_, 3);
v___x_1943_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__0(v_types_1940_, v_a_1537_);
if (lean_obj_tag(v___x_1943_) == 0)
{
lean_object* v_a_1944_; lean_object* v_snd_1945_; lean_object* v___x_1946_; 
v_a_1944_ = lean_ctor_get(v___x_1943_, 0);
lean_inc(v_a_1944_);
lean_dec_ref_known(v___x_1943_, 1);
v_snd_1945_ = lean_ctor_get(v_a_1944_, 1);
lean_inc(v_snd_1945_);
lean_dec(v_a_1944_);
v___x_1946_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__1(v_ctors_1941_, v_snd_1945_);
if (lean_obj_tag(v___x_1946_) == 0)
{
lean_object* v_a_1947_; lean_object* v_snd_1948_; lean_object* v___x_1949_; 
v_a_1947_ = lean_ctor_get(v___x_1946_, 0);
lean_inc(v_a_1947_);
lean_dec_ref_known(v___x_1946_, 1);
v_snd_1948_ = lean_ctor_get(v_a_1947_, 1);
lean_inc(v_snd_1948_);
lean_dec(v_a_1947_);
v___x_1949_ = l_List_forM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addDecl_spec__2(v_recs_1942_, v_snd_1948_);
return v___x_1949_;
}
else
{
lean_dec(v_recs_1942_);
return v___x_1946_;
}
}
else
{
lean_dec(v_recs_1942_);
lean_dec(v_ctors_1941_);
return v___x_1943_;
}
}
}
v___jp_1539_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1548_ = lean_box(0);
lean_inc(v___y_1541_);
v___x_1549_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1545_, v___y_1541_, v___y_1540_);
v___x_1550_ = lean_array_push(v_constOrder_1546_, v___y_1541_);
v___x_1551_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1551_, 0, v_names_1542_);
lean_ctor_set(v___x_1551_, 1, v_levels_1543_);
lean_ctor_set(v___x_1551_, 2, v_exprs_1544_);
lean_ctor_set(v___x_1551_, 3, v___x_1549_);
lean_ctor_set(v___x_1551_, 4, v___x_1550_);
lean_ctor_set(v___x_1551_, 5, v_lineNo_1547_);
v___x_1552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1548_);
lean_ctor_set(v___x_1552_, 1, v___x_1551_);
v___x_1553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
return v___x_1553_;
}
v___jp_1554_:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1563_ = lean_box(0);
lean_inc(v___y_1555_);
v___x_1564_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1560_, v___y_1555_, v___y_1556_);
v___x_1565_ = lean_array_push(v_constOrder_1561_, v___y_1555_);
v___x_1566_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1566_, 0, v_names_1557_);
lean_ctor_set(v___x_1566_, 1, v_levels_1558_);
lean_ctor_set(v___x_1566_, 2, v_exprs_1559_);
lean_ctor_set(v___x_1566_, 3, v___x_1564_);
lean_ctor_set(v___x_1566_, 4, v___x_1565_);
lean_ctor_set(v___x_1566_, 5, v_lineNo_1562_);
v___x_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1563_);
lean_ctor_set(v___x_1567_, 1, v___x_1566_);
v___x_1568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1568_, 0, v___x_1567_);
return v___x_1568_;
}
v___jp_1569_:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1578_ = lean_box(0);
lean_inc(v___y_1570_);
v___x_1579_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1575_, v___y_1570_, v___y_1571_);
v___x_1580_ = lean_array_push(v_constOrder_1576_, v___y_1570_);
v___x_1581_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1581_, 0, v_names_1572_);
lean_ctor_set(v___x_1581_, 1, v_levels_1573_);
lean_ctor_set(v___x_1581_, 2, v_exprs_1574_);
lean_ctor_set(v___x_1581_, 3, v___x_1579_);
lean_ctor_set(v___x_1581_, 4, v___x_1580_);
lean_ctor_set(v___x_1581_, 5, v_lineNo_1577_);
v___x_1582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1578_);
lean_ctor_set(v___x_1582_, 1, v___x_1581_);
v___x_1583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1582_);
return v___x_1583_;
}
v___jp_1584_:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1593_ = lean_box(0);
lean_inc(v___y_1586_);
v___x_1594_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_addInductType_spec__0___redArg(v_constMap_1590_, v___y_1586_, v___y_1585_);
v___x_1595_ = lean_array_push(v_constOrder_1591_, v___y_1586_);
v___x_1596_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1596_, 0, v_names_1587_);
lean_ctor_set(v___x_1596_, 1, v_levels_1588_);
lean_ctor_set(v___x_1596_, 2, v_exprs_1589_);
lean_ctor_set(v___x_1596_, 3, v___x_1594_);
lean_ctor_set(v___x_1596_, 4, v___x_1595_);
lean_ctor_set(v___x_1596_, 5, v_lineNo_1592_);
v___x_1597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1593_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1597_);
return v___x_1598_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl___boxed(lean_object* v_x_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_){
_start:
{
lean_object* v_res_1953_; 
v_res_1953_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_x_1950_, v_a_1951_);
return v_res_1953_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(lean_object* v_r_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___y_1960_; lean_object* v_names_1961_; lean_object* v_levels_1962_; lean_object* v_exprs_1963_; lean_object* v_constMap_1964_; lean_object* v_constOrder_1965_; lean_object* v_lineNo_1966_; lean_object* v___y_1973_; lean_object* v_names_1974_; lean_object* v_levels_1975_; lean_object* v_exprs_1976_; lean_object* v_constMap_1977_; lean_object* v_constOrder_1978_; lean_object* v_lineNo_1979_; lean_object* v___y_1986_; lean_object* v_names_1987_; lean_object* v_levels_1988_; lean_object* v_exprs_1989_; lean_object* v_constMap_1990_; lean_object* v_constOrder_1991_; lean_object* v_lineNo_1992_; lean_object* v___y_1999_; lean_object* v_names_2095_; lean_object* v_levels_2096_; lean_object* v_exprs_2097_; lean_object* v_constMap_2098_; lean_object* v_constOrder_2099_; lean_object* v_lineNo_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2117_; 
v_names_2095_ = lean_ctor_get(v_a_1957_, 0);
v_levels_2096_ = lean_ctor_get(v_a_1957_, 1);
v_exprs_2097_ = lean_ctor_get(v_a_1957_, 2);
v_constMap_2098_ = lean_ctor_get(v_a_1957_, 3);
v_constOrder_2099_ = lean_ctor_get(v_a_1957_, 4);
v_lineNo_2100_ = lean_ctor_get(v_a_1957_, 5);
v_isSharedCheck_2117_ = !lean_is_exclusive(v_a_1957_);
if (v_isSharedCheck_2117_ == 0)
{
v___x_2102_ = v_a_1957_;
v_isShared_2103_ = v_isSharedCheck_2117_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_lineNo_2100_);
lean_inc(v_constOrder_2099_);
lean_inc(v_constMap_2098_);
lean_inc(v_exprs_2097_);
lean_inc(v_levels_2096_);
lean_inc(v_names_2095_);
lean_dec(v_a_1957_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2117_;
goto v_resetjp_2101_;
}
v___jp_1959_:
{
lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1967_ = lean_box(0);
v___x_1968_ = lean_array_push(v_names_1961_, v___y_1960_);
v___x_1969_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1968_);
lean_ctor_set(v___x_1969_, 1, v_levels_1962_);
lean_ctor_set(v___x_1969_, 2, v_exprs_1963_);
lean_ctor_set(v___x_1969_, 3, v_constMap_1964_);
lean_ctor_set(v___x_1969_, 4, v_constOrder_1965_);
lean_ctor_set(v___x_1969_, 5, v_lineNo_1966_);
v___x_1970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1967_);
lean_ctor_set(v___x_1970_, 1, v___x_1969_);
v___x_1971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1970_);
return v___x_1971_;
}
v___jp_1972_:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; 
v___x_1980_ = lean_box(0);
v___x_1981_ = lean_array_push(v_levels_1975_, v___y_1973_);
v___x_1982_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1982_, 0, v_names_1974_);
lean_ctor_set(v___x_1982_, 1, v___x_1981_);
lean_ctor_set(v___x_1982_, 2, v_exprs_1976_);
lean_ctor_set(v___x_1982_, 3, v_constMap_1977_);
lean_ctor_set(v___x_1982_, 4, v_constOrder_1978_);
lean_ctor_set(v___x_1982_, 5, v_lineNo_1979_);
v___x_1983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1980_);
lean_ctor_set(v___x_1983_, 1, v___x_1982_);
v___x_1984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1983_);
return v___x_1984_;
}
v___jp_1985_:
{
lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1993_ = lean_box(0);
v___x_1994_ = lean_array_push(v_exprs_1989_, v___y_1986_);
v___x_1995_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1995_, 0, v_names_1987_);
lean_ctor_set(v___x_1995_, 1, v_levels_1988_);
lean_ctor_set(v___x_1995_, 2, v___x_1994_);
lean_ctor_set(v___x_1995_, 3, v_constMap_1990_);
lean_ctor_set(v___x_1995_, 4, v_constOrder_1991_);
lean_ctor_set(v___x_1995_, 5, v_lineNo_1992_);
v___x_1996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1996_, 0, v___x_1993_);
lean_ctor_set(v___x_1996_, 1, v___x_1995_);
v___x_1997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1997_, 0, v___x_1996_);
return v___x_1997_;
}
v___jp_1998_:
{
switch(lean_obj_tag(v_r_1956_))
{
case 0:
{
lean_object* v_i_2000_; lean_object* v_r_2001_; lean_object* v___x_2002_; 
v_i_2000_ = lean_ctor_get(v_r_1956_, 0);
lean_inc(v_i_2000_);
v_r_2001_ = lean_ctor_get(v_r_1956_, 1);
lean_inc_ref(v_r_2001_);
lean_dec_ref_known(v_r_1956_, 2);
v___x_2002_ = l___private_LeanExport_Parse_0__LeanExport_Parse_nameOf(v_r_2001_, v___y_1999_);
if (lean_obj_tag(v___x_2002_) == 0)
{
lean_object* v_a_2003_; lean_object* v_snd_2004_; lean_object* v_fst_2005_; lean_object* v_names_2006_; lean_object* v_levels_2007_; lean_object* v_exprs_2008_; lean_object* v_constMap_2009_; lean_object* v_constOrder_2010_; lean_object* v_lineNo_2011_; lean_object* v___x_2012_; uint8_t v___x_2013_; 
v_a_2003_ = lean_ctor_get(v___x_2002_, 0);
lean_inc(v_a_2003_);
lean_dec_ref_known(v___x_2002_, 1);
v_snd_2004_ = lean_ctor_get(v_a_2003_, 1);
lean_inc(v_snd_2004_);
v_fst_2005_ = lean_ctor_get(v_a_2003_, 0);
lean_inc(v_fst_2005_);
lean_dec(v_a_2003_);
v_names_2006_ = lean_ctor_get(v_snd_2004_, 0);
v_levels_2007_ = lean_ctor_get(v_snd_2004_, 1);
v_exprs_2008_ = lean_ctor_get(v_snd_2004_, 2);
v_constMap_2009_ = lean_ctor_get(v_snd_2004_, 3);
v_constOrder_2010_ = lean_ctor_get(v_snd_2004_, 4);
v_lineNo_2011_ = lean_ctor_get(v_snd_2004_, 5);
v___x_2012_ = lean_array_get_size(v_names_2006_);
v___x_2013_ = lean_nat_dec_eq(v_i_2000_, v___x_2012_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
lean_dec(v_fst_2005_);
v___x_2014_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_2015_ = l_Nat_reprFast(v_i_2000_);
lean_dec(v_i_2000_);
v___x_2016_ = lean_string_append(v___x_2014_, v___x_2015_);
lean_dec_ref(v___x_2015_);
v___x_2017_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2018_ = lean_string_append(v___x_2016_, v___x_2017_);
v___x_2019_ = l_Nat_reprFast(v___x_2012_);
v___x_2020_ = lean_string_append(v___x_2018_, v___x_2019_);
lean_dec_ref(v___x_2019_);
v___x_2021_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2020_, v_snd_2004_);
lean_dec(v_snd_2004_);
lean_dec_ref(v___x_2020_);
return v___x_2021_;
}
else
{
lean_inc(v_lineNo_2011_);
lean_inc_ref(v_constOrder_2010_);
lean_inc_ref(v_constMap_2009_);
lean_inc_ref(v_exprs_2008_);
lean_inc_ref(v_levels_2007_);
lean_inc_ref(v_names_2006_);
lean_dec(v_snd_2004_);
lean_dec(v_i_2000_);
v___y_1960_ = v_fst_2005_;
v_names_1961_ = v_names_2006_;
v_levels_1962_ = v_levels_2007_;
v_exprs_1963_ = v_exprs_2008_;
v_constMap_1964_ = v_constMap_2009_;
v_constOrder_1965_ = v_constOrder_2010_;
v_lineNo_1966_ = v_lineNo_2011_;
goto v___jp_1959_;
}
}
else
{
lean_object* v_a_2022_; lean_object* v___x_2024_; uint8_t v_isShared_2025_; uint8_t v_isSharedCheck_2029_; 
lean_dec(v_i_2000_);
v_a_2022_ = lean_ctor_get(v___x_2002_, 0);
v_isSharedCheck_2029_ = !lean_is_exclusive(v___x_2002_);
if (v_isSharedCheck_2029_ == 0)
{
v___x_2024_ = v___x_2002_;
v_isShared_2025_ = v_isSharedCheck_2029_;
goto v_resetjp_2023_;
}
else
{
lean_inc(v_a_2022_);
lean_dec(v___x_2002_);
v___x_2024_ = lean_box(0);
v_isShared_2025_ = v_isSharedCheck_2029_;
goto v_resetjp_2023_;
}
v_resetjp_2023_:
{
lean_object* v___x_2027_; 
if (v_isShared_2025_ == 0)
{
v___x_2027_ = v___x_2024_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_a_2022_);
v___x_2027_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
return v___x_2027_;
}
}
}
}
case 1:
{
lean_object* v_i_2030_; lean_object* v_r_2031_; lean_object* v___x_2032_; 
v_i_2030_ = lean_ctor_get(v_r_1956_, 0);
lean_inc(v_i_2030_);
v_r_2031_ = lean_ctor_get(v_r_1956_, 1);
lean_inc_ref(v_r_2031_);
lean_dec_ref_known(v_r_1956_, 2);
v___x_2032_ = l___private_LeanExport_Parse_0__LeanExport_Parse_levelOf(v_r_2031_, v___y_1999_);
lean_dec_ref(v_r_2031_);
if (lean_obj_tag(v___x_2032_) == 0)
{
lean_object* v_a_2033_; lean_object* v_snd_2034_; lean_object* v_fst_2035_; lean_object* v_names_2036_; lean_object* v_levels_2037_; lean_object* v_exprs_2038_; lean_object* v_constMap_2039_; lean_object* v_constOrder_2040_; lean_object* v_lineNo_2041_; lean_object* v___x_2042_; uint8_t v___x_2043_; 
v_a_2033_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_a_2033_);
lean_dec_ref_known(v___x_2032_, 1);
v_snd_2034_ = lean_ctor_get(v_a_2033_, 1);
lean_inc(v_snd_2034_);
v_fst_2035_ = lean_ctor_get(v_a_2033_, 0);
lean_inc(v_fst_2035_);
lean_dec(v_a_2033_);
v_names_2036_ = lean_ctor_get(v_snd_2034_, 0);
v_levels_2037_ = lean_ctor_get(v_snd_2034_, 1);
v_exprs_2038_ = lean_ctor_get(v_snd_2034_, 2);
v_constMap_2039_ = lean_ctor_get(v_snd_2034_, 3);
v_constOrder_2040_ = lean_ctor_get(v_snd_2034_, 4);
v_lineNo_2041_ = lean_ctor_get(v_snd_2034_, 5);
v___x_2042_ = lean_array_get_size(v_levels_2037_);
v___x_2043_ = lean_nat_dec_eq(v_i_2030_, v___x_2042_);
if (v___x_2043_ == 0)
{
lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; 
lean_dec(v_fst_2035_);
v___x_2044_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_2045_ = l_Nat_reprFast(v_i_2030_);
lean_dec(v_i_2030_);
v___x_2046_ = lean_string_append(v___x_2044_, v___x_2045_);
lean_dec_ref(v___x_2045_);
v___x_2047_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2048_ = lean_string_append(v___x_2046_, v___x_2047_);
v___x_2049_ = l_Nat_reprFast(v___x_2042_);
v___x_2050_ = lean_string_append(v___x_2048_, v___x_2049_);
lean_dec_ref(v___x_2049_);
v___x_2051_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2050_, v_snd_2034_);
lean_dec(v_snd_2034_);
lean_dec_ref(v___x_2050_);
return v___x_2051_;
}
else
{
lean_inc(v_lineNo_2041_);
lean_inc_ref(v_constOrder_2040_);
lean_inc_ref(v_constMap_2039_);
lean_inc_ref(v_exprs_2038_);
lean_inc_ref(v_levels_2037_);
lean_inc_ref(v_names_2036_);
lean_dec(v_snd_2034_);
lean_dec(v_i_2030_);
v___y_1973_ = v_fst_2035_;
v_names_1974_ = v_names_2036_;
v_levels_1975_ = v_levels_2037_;
v_exprs_1976_ = v_exprs_2038_;
v_constMap_1977_ = v_constMap_2039_;
v_constOrder_1978_ = v_constOrder_2040_;
v_lineNo_1979_ = v_lineNo_2041_;
goto v___jp_1972_;
}
}
else
{
lean_object* v_a_2052_; lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2059_; 
lean_dec(v_i_2030_);
v_a_2052_ = lean_ctor_get(v___x_2032_, 0);
v_isSharedCheck_2059_ = !lean_is_exclusive(v___x_2032_);
if (v_isSharedCheck_2059_ == 0)
{
v___x_2054_ = v___x_2032_;
v_isShared_2055_ = v_isSharedCheck_2059_;
goto v_resetjp_2053_;
}
else
{
lean_inc(v_a_2052_);
lean_dec(v___x_2032_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2059_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
lean_object* v___x_2057_; 
if (v_isShared_2055_ == 0)
{
v___x_2057_ = v___x_2054_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v_a_2052_);
v___x_2057_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
return v___x_2057_;
}
}
}
}
case 2:
{
lean_object* v_i_2060_; lean_object* v_r_2061_; lean_object* v___x_2062_; 
v_i_2060_ = lean_ctor_get(v_r_1956_, 0);
lean_inc(v_i_2060_);
v_r_2061_ = lean_ctor_get(v_r_1956_, 1);
lean_inc_ref(v_r_2061_);
lean_dec_ref_known(v_r_1956_, 2);
v___x_2062_ = l___private_LeanExport_Parse_0__LeanExport_Parse_exprOf(v_r_2061_, v___y_1999_);
if (lean_obj_tag(v___x_2062_) == 0)
{
lean_object* v_a_2063_; lean_object* v_snd_2064_; lean_object* v_fst_2065_; lean_object* v_names_2066_; lean_object* v_levels_2067_; lean_object* v_exprs_2068_; lean_object* v_constMap_2069_; lean_object* v_constOrder_2070_; lean_object* v_lineNo_2071_; lean_object* v___x_2072_; uint8_t v___x_2073_; 
v_a_2063_ = lean_ctor_get(v___x_2062_, 0);
lean_inc(v_a_2063_);
lean_dec_ref_known(v___x_2062_, 1);
v_snd_2064_ = lean_ctor_get(v_a_2063_, 1);
lean_inc(v_snd_2064_);
v_fst_2065_ = lean_ctor_get(v_a_2063_, 0);
lean_inc(v_fst_2065_);
lean_dec(v_a_2063_);
v_names_2066_ = lean_ctor_get(v_snd_2064_, 0);
v_levels_2067_ = lean_ctor_get(v_snd_2064_, 1);
v_exprs_2068_ = lean_ctor_get(v_snd_2064_, 2);
v_constMap_2069_ = lean_ctor_get(v_snd_2064_, 3);
v_constOrder_2070_ = lean_ctor_get(v_snd_2064_, 4);
v_lineNo_2071_ = lean_ctor_get(v_snd_2064_, 5);
v___x_2072_ = lean_array_get_size(v_exprs_2068_);
v___x_2073_ = lean_nat_dec_eq(v_i_2060_, v___x_2072_);
if (v___x_2073_ == 0)
{
lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
lean_dec(v_fst_2065_);
v___x_2074_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_2075_ = l_Nat_reprFast(v_i_2060_);
lean_dec(v_i_2060_);
v___x_2076_ = lean_string_append(v___x_2074_, v___x_2075_);
lean_dec_ref(v___x_2075_);
v___x_2077_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_2078_ = lean_string_append(v___x_2076_, v___x_2077_);
v___x_2079_ = l_Nat_reprFast(v___x_2072_);
v___x_2080_ = lean_string_append(v___x_2078_, v___x_2079_);
lean_dec_ref(v___x_2079_);
v___x_2081_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2080_, v_snd_2064_);
lean_dec(v_snd_2064_);
lean_dec_ref(v___x_2080_);
return v___x_2081_;
}
else
{
lean_inc(v_lineNo_2071_);
lean_inc_ref(v_constOrder_2070_);
lean_inc_ref(v_constMap_2069_);
lean_inc_ref(v_exprs_2068_);
lean_inc_ref(v_levels_2067_);
lean_inc_ref(v_names_2066_);
lean_dec(v_snd_2064_);
lean_dec(v_i_2060_);
v___y_1986_ = v_fst_2065_;
v_names_1987_ = v_names_2066_;
v_levels_1988_ = v_levels_2067_;
v_exprs_1989_ = v_exprs_2068_;
v_constMap_1990_ = v_constMap_2069_;
v_constOrder_1991_ = v_constOrder_2070_;
v_lineNo_1992_ = v_lineNo_2071_;
goto v___jp_1985_;
}
}
else
{
lean_object* v_a_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2089_; 
lean_dec(v_i_2060_);
v_a_2082_ = lean_ctor_get(v___x_2062_, 0);
v_isSharedCheck_2089_ = !lean_is_exclusive(v___x_2062_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2084_ = v___x_2062_;
v_isShared_2085_ = v_isSharedCheck_2089_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_a_2082_);
lean_dec(v___x_2062_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2089_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
lean_object* v___x_2087_; 
if (v_isShared_2085_ == 0)
{
v___x_2087_ = v___x_2084_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_a_2082_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
return v___x_2087_;
}
}
}
}
case 3:
{
lean_object* v_d_2090_; lean_object* v___x_2091_; 
v_d_2090_ = lean_ctor_get(v_r_1956_, 0);
lean_inc_ref(v_d_2090_);
lean_dec_ref_known(v_r_1956_, 1);
v___x_2091_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addDecl(v_d_2090_, v___y_1999_);
return v___x_2091_;
}
default: 
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2092_ = lean_box(0);
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2092_);
lean_ctor_set(v___x_2093_, 1, v___y_1999_);
v___x_2094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2093_);
return v___x_2094_;
}
}
}
v_resetjp_2101_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2107_; 
v___x_2104_ = lean_unsigned_to_nat(1u);
v___x_2105_ = lean_nat_add(v_lineNo_2100_, v___x_2104_);
lean_dec(v_lineNo_2100_);
lean_inc(v___x_2105_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 5, v___x_2105_);
v___x_2107_ = v___x_2102_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v_names_2095_);
lean_ctor_set(v_reuseFailAlloc_2116_, 1, v_levels_2096_);
lean_ctor_set(v_reuseFailAlloc_2116_, 2, v_exprs_2097_);
lean_ctor_set(v_reuseFailAlloc_2116_, 3, v_constMap_2098_);
lean_ctor_set(v_reuseFailAlloc_2116_, 4, v_constOrder_2099_);
lean_ctor_set(v_reuseFailAlloc_2116_, 5, v___x_2105_);
v___x_2107_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
uint8_t v___x_2108_; 
v___x_2108_ = lean_nat_dec_eq(v___x_2105_, v___x_2104_);
lean_dec(v___x_2105_);
if (lean_obj_tag(v_r_1956_) == 4)
{
if (v___x_2108_ == 0)
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2109_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__0));
v___x_2110_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2109_, v___x_2107_);
lean_dec_ref(v___x_2107_);
return v___x_2110_;
}
else
{
lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2111_ = lean_box(0);
v___x_2112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2112_, 0, v___x_2111_);
lean_ctor_set(v___x_2112_, 1, v___x_2107_);
v___x_2113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2113_, 0, v___x_2112_);
return v___x_2113_;
}
}
else
{
if (v___x_2108_ == 0)
{
v___y_1999_ = v___x_2107_;
goto v___jp_1998_;
}
else
{
lean_object* v___x_2114_; lean_object* v___x_2115_; 
lean_dec(v_r_1956_);
v___x_2114_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___closed__1));
v___x_2115_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2114_, v___x_2107_);
lean_dec_ref(v___x_2107_);
return v___x_2115_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine___boxed(lean_object* v_r_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_){
_start:
{
lean_object* v_res_2121_; 
v_res_2121_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_r_2118_, v_a_2119_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(lean_object* v_e_2122_, size_t v_lineStart_2123_, lean_object* v_a_2124_){
_start:
{
lean_object* v_names_2126_; lean_object* v_levels_2127_; lean_object* v_exprs_2128_; lean_object* v_constMap_2129_; lean_object* v_constOrder_2130_; lean_object* v_lineNo_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2153_; 
v_names_2126_ = lean_ctor_get(v_a_2124_, 0);
v_levels_2127_ = lean_ctor_get(v_a_2124_, 1);
v_exprs_2128_ = lean_ctor_get(v_a_2124_, 2);
v_constMap_2129_ = lean_ctor_get(v_a_2124_, 3);
v_constOrder_2130_ = lean_ctor_get(v_a_2124_, 4);
v_lineNo_2131_ = lean_ctor_get(v_a_2124_, 5);
v_isSharedCheck_2153_ = !lean_is_exclusive(v_a_2124_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2133_ = v_a_2124_;
v_isShared_2134_ = v_isSharedCheck_2153_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_lineNo_2131_);
lean_inc(v_constOrder_2130_);
lean_inc(v_constMap_2129_);
lean_inc(v_exprs_2128_);
lean_inc(v_levels_2127_);
lean_inc(v_names_2126_);
lean_dec(v_a_2124_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2153_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v_offset_2135_; uint8_t v_what_2136_; lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2152_; 
v_offset_2135_ = lean_ctor_get(v_e_2122_, 0);
v_what_2136_ = lean_ctor_get_uint8(v_e_2122_, sizeof(void*)*1);
v_isSharedCheck_2152_ = !lean_is_exclusive(v_e_2122_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2138_ = v_e_2122_;
v_isShared_2139_ = v_isSharedCheck_2152_;
goto v_resetjp_2137_;
}
else
{
lean_inc(v_offset_2135_);
lean_dec(v_e_2122_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2152_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2143_; 
v___x_2140_ = lean_unsigned_to_nat(1u);
v___x_2141_ = lean_nat_add(v_lineNo_2131_, v___x_2140_);
lean_dec(v_lineNo_2131_);
if (v_isShared_2134_ == 0)
{
lean_ctor_set(v___x_2133_, 5, v___x_2141_);
v___x_2143_ = v___x_2133_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v_names_2126_);
lean_ctor_set(v_reuseFailAlloc_2151_, 1, v_levels_2127_);
lean_ctor_set(v_reuseFailAlloc_2151_, 2, v_exprs_2128_);
lean_ctor_set(v_reuseFailAlloc_2151_, 3, v_constMap_2129_);
lean_ctor_set(v_reuseFailAlloc_2151_, 4, v_constOrder_2130_);
lean_ctor_set(v_reuseFailAlloc_2151_, 5, v___x_2141_);
v___x_2143_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2147_; 
v___x_2144_ = lean_usize_to_nat(v_lineStart_2123_);
v___x_2145_ = lean_nat_sub(v_offset_2135_, v___x_2144_);
lean_dec(v___x_2144_);
lean_dec(v_offset_2135_);
if (v_isShared_2139_ == 0)
{
lean_ctor_set(v___x_2138_, 0, v___x_2145_);
v___x_2147_ = v___x_2138_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2145_);
lean_ctor_set_uint8(v_reuseFailAlloc_2150_, sizeof(void*)*1, v_what_2136_);
v___x_2147_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; 
v___x_2148_ = l_LeanExport_Scan_ScanErr_render(v___x_2147_);
lean_dec_ref(v___x_2147_);
v___x_2149_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v___x_2148_, v___x_2143_);
lean_dec_ref(v___x_2143_);
lean_dec_ref(v___x_2148_);
return v___x_2149_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg___boxed(lean_object* v_e_2154_, lean_object* v_lineStart_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_){
_start:
{
size_t v_lineStart_boxed_2158_; lean_object* v_res_2159_; 
v_lineStart_boxed_2158_ = lean_unbox_usize(v_lineStart_2155_);
lean_dec(v_lineStart_2155_);
v_res_2159_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2154_, v_lineStart_boxed_2158_, v_a_2156_);
return v_res_2159_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(lean_object* v_00_u03b1_2160_, lean_object* v_e_2161_, size_t v_lineStart_2162_, lean_object* v_a_2163_){
_start:
{
lean_object* v___x_2165_; 
v___x_2165_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2161_, v_lineStart_2162_, v_a_2163_);
return v___x_2165_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___boxed(lean_object* v_00_u03b1_2166_, lean_object* v_e_2167_, lean_object* v_lineStart_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_){
_start:
{
size_t v_lineStart_boxed_2171_; lean_object* v_res_2172_; 
v_lineStart_boxed_2171_ = lean_unbox_usize(v_lineStart_2168_);
lean_dec(v_lineStart_2168_);
v_res_2172_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail(v_00_u03b1_2166_, v_e_2167_, v_lineStart_boxed_2171_, v_a_2169_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed(lean_object* v_b_2173_, size_t v_i_2174_, lean_object* v_a_2175_){
_start:
{
size_t v___x_2177_; uint8_t v___x_2178_; 
v___x_2177_ = lean_sarray_size(v_b_2173_);
v___x_2178_ = lean_usize_dec_lt(v_i_2174_, v___x_2177_);
if (v___x_2178_ == 0)
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2179_ = lean_box_usize(v_i_2174_);
v___x_2180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2179_);
lean_ctor_set(v___x_2180_, 1, v_a_2175_);
v___x_2181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2180_);
return v___x_2181_;
}
else
{
lean_object* v___x_2182_; 
v___x_2182_ = l_LeanExport_Scan_scanLineFwd(v_b_2173_, v_i_2174_);
if (lean_obj_tag(v___x_2182_) == 0)
{
lean_object* v_val_2183_; size_t v_pos_2184_; size_t v___x_2185_; uint8_t v___x_2186_; 
v_val_2183_ = lean_ctor_get(v___x_2182_, 0);
lean_inc(v_val_2183_);
v_pos_2184_ = lean_ctor_get_usize(v___x_2182_, 1);
lean_dec_ref_known(v___x_2182_, 1);
v___x_2185_ = ((size_t)0ULL);
v___x_2186_ = lean_usize_dec_eq(v_pos_2184_, v___x_2185_);
if (v___x_2186_ == 0)
{
lean_object* v___x_2187_; 
v___x_2187_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_2183_, v_a_2175_);
if (lean_obj_tag(v___x_2187_) == 0)
{
lean_object* v_a_2188_; lean_object* v_snd_2189_; 
v_a_2188_ = lean_ctor_get(v___x_2187_, 0);
lean_inc(v_a_2188_);
lean_dec_ref_known(v___x_2187_, 1);
v_snd_2189_ = lean_ctor_get(v_a_2188_, 1);
lean_inc(v_snd_2189_);
lean_dec(v_a_2188_);
v_i_2174_ = v_pos_2184_;
v_a_2175_ = v_snd_2189_;
goto _start;
}
else
{
lean_object* v_a_2191_; lean_object* v___x_2193_; uint8_t v_isShared_2194_; uint8_t v_isSharedCheck_2198_; 
v_a_2191_ = lean_ctor_get(v___x_2187_, 0);
v_isSharedCheck_2198_ = !lean_is_exclusive(v___x_2187_);
if (v_isSharedCheck_2198_ == 0)
{
v___x_2193_ = v___x_2187_;
v_isShared_2194_ = v_isSharedCheck_2198_;
goto v_resetjp_2192_;
}
else
{
lean_inc(v_a_2191_);
lean_dec(v___x_2187_);
v___x_2193_ = lean_box(0);
v_isShared_2194_ = v_isSharedCheck_2198_;
goto v_resetjp_2192_;
}
v_resetjp_2192_:
{
lean_object* v___x_2196_; 
if (v_isShared_2194_ == 0)
{
v___x_2196_ = v___x_2193_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v_a_2191_);
v___x_2196_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
return v___x_2196_;
}
}
}
}
else
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
lean_dec(v_val_2183_);
v___x_2199_ = lean_box_usize(v_i_2174_);
v___x_2200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2199_);
lean_ctor_set(v___x_2200_, 1, v_a_2175_);
v___x_2201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2201_, 0, v___x_2200_);
return v___x_2201_;
}
}
else
{
lean_object* v_e_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2213_; 
v_e_2202_ = lean_ctor_get(v___x_2182_, 0);
v_isSharedCheck_2213_ = !lean_is_exclusive(v___x_2182_);
if (v_isSharedCheck_2213_ == 0)
{
v___x_2204_ = v___x_2182_;
v_isShared_2205_ = v_isSharedCheck_2213_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_e_2202_);
lean_dec(v___x_2182_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2213_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
uint8_t v___x_2206_; 
v___x_2206_ = l_LeanExport_Scan_newlineFrom(v_b_2173_, v_i_2174_);
if (v___x_2206_ == 0)
{
lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2210_; 
lean_dec_ref(v_e_2202_);
v___x_2207_ = lean_box_usize(v_i_2174_);
v___x_2208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2208_, 0, v___x_2207_);
lean_ctor_set(v___x_2208_, 1, v_a_2175_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set_tag(v___x_2204_, 0);
lean_ctor_set(v___x_2204_, 0, v___x_2208_);
v___x_2210_ = v___x_2204_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v___x_2208_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
else
{
lean_object* v___x_2212_; 
lean_del_object(v___x_2204_);
v___x_2212_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2202_, v_i_2174_, v_a_2175_);
return v___x_2212_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_feed___boxed(lean_object* v_b_2214_, lean_object* v_i_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_){
_start:
{
size_t v_i_boxed_2218_; lean_object* v_res_2219_; 
v_i_boxed_2218_ = lean_unbox_usize(v_i_2215_);
lean_dec(v_i_2215_);
v_res_2219_ = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v_b_2214_, v_i_boxed_2218_, v_a_2216_);
lean_dec_ref(v_b_2214_);
return v_res_2219_;
}
}
static size_t _init_l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize(void){
_start:
{
size_t v___x_2220_; 
v___x_2220_ = ((size_t)1048576ULL);
return v___x_2220_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(lean_object* v_stream_2223_, lean_object* v_carry_2224_, lean_object* v_a_2225_){
_start:
{
lean_object* v_read_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v_read_2227_ = lean_ctor_get(v_stream_2223_, 1);
v___x_2228_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed__const__1));
lean_inc_ref(v_read_2227_);
v___x_2229_ = lean_apply_2(v_read_2227_, v___x_2228_, lean_box(0));
if (lean_obj_tag(v___x_2229_) == 0)
{
lean_object* v_a_2230_; lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2272_; 
v_a_2230_ = lean_ctor_get(v___x_2229_, 0);
v_isSharedCheck_2272_ = !lean_is_exclusive(v___x_2229_);
if (v_isSharedCheck_2272_ == 0)
{
v___x_2232_ = v___x_2229_;
v_isShared_2233_ = v_isSharedCheck_2272_;
goto v_resetjp_2231_;
}
else
{
lean_inc(v_a_2230_);
lean_dec(v___x_2229_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2272_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v___y_2235_; uint8_t v___x_2254_; 
v___x_2254_ = l_ByteArray_isEmpty(v_a_2230_);
if (v___x_2254_ == 0)
{
uint8_t v___x_2255_; 
lean_del_object(v___x_2232_);
v___x_2255_ = l_ByteArray_isEmpty(v_carry_2224_);
if (v___x_2255_ == 0)
{
lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___x_2256_ = lean_unsigned_to_nat(0u);
v___x_2257_ = lean_byte_array_size(v_carry_2224_);
v___x_2258_ = lean_byte_array_size(v_a_2230_);
v___x_2259_ = lean_byte_array_copy_slice(v_a_2230_, v___x_2256_, v_carry_2224_, v___x_2257_, v___x_2258_, v___x_2255_);
lean_dec(v_a_2230_);
v___y_2235_ = v___x_2259_;
goto v___jp_2234_;
}
else
{
lean_dec_ref(v_carry_2224_);
v___y_2235_ = v_a_2230_;
goto v___jp_2234_;
}
}
else
{
uint8_t v___x_2260_; 
lean_dec(v_a_2230_);
lean_dec_ref(v_stream_2223_);
v___x_2260_ = l_ByteArray_isEmpty(v_carry_2224_);
if (v___x_2260_ == 0)
{
size_t v___x_2261_; lean_object* v___x_2262_; 
lean_del_object(v___x_2232_);
v___x_2261_ = ((size_t)0ULL);
v___x_2262_ = l_LeanExport_Scan_scanLineFwd(v_carry_2224_, v___x_2261_);
lean_dec_ref(v_carry_2224_);
if (lean_obj_tag(v___x_2262_) == 0)
{
lean_object* v_val_2263_; lean_object* v___x_2264_; 
v_val_2263_ = lean_ctor_get(v___x_2262_, 0);
lean_inc(v_val_2263_);
lean_dec_ref_known(v___x_2262_, 1);
v___x_2264_ = l___private_LeanExport_Parse_0__LeanExport_Parse_applyLine(v_val_2263_, v_a_2225_);
return v___x_2264_;
}
else
{
lean_object* v_e_2265_; lean_object* v___x_2266_; 
v_e_2265_ = lean_ctor_get(v___x_2262_, 0);
lean_inc_ref(v_e_2265_);
lean_dec_ref_known(v___x_2262_, 1);
v___x_2266_ = l___private_LeanExport_Parse_0__LeanExport_Parse_scanFail___redArg(v_e_2265_, v___x_2261_, v_a_2225_);
return v___x_2266_;
}
}
else
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2270_; 
lean_dec_ref(v_carry_2224_);
v___x_2267_ = lean_box(0);
v___x_2268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
lean_ctor_set(v___x_2268_, 1, v_a_2225_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 0, v___x_2268_);
v___x_2270_ = v___x_2232_;
goto v_reusejp_2269_;
}
else
{
lean_object* v_reuseFailAlloc_2271_; 
v_reuseFailAlloc_2271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2271_, 0, v___x_2268_);
v___x_2270_ = v_reuseFailAlloc_2271_;
goto v_reusejp_2269_;
}
v_reusejp_2269_:
{
return v___x_2270_;
}
}
}
v___jp_2234_:
{
size_t v___x_2236_; lean_object* v___x_2237_; 
v___x_2236_ = ((size_t)0ULL);
v___x_2237_ = l___private_LeanExport_Parse_0__LeanExport_Parse_feed(v___y_2235_, v___x_2236_, v_a_2225_);
if (lean_obj_tag(v___x_2237_) == 0)
{
lean_object* v_a_2238_; lean_object* v_fst_2239_; lean_object* v_snd_2240_; size_t v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v_a_2238_ = lean_ctor_get(v___x_2237_, 0);
lean_inc(v_a_2238_);
lean_dec_ref_known(v___x_2237_, 1);
v_fst_2239_ = lean_ctor_get(v_a_2238_, 0);
lean_inc(v_fst_2239_);
v_snd_2240_ = lean_ctor_get(v_a_2238_, 1);
lean_inc(v_snd_2240_);
lean_dec(v_a_2238_);
v___x_2241_ = lean_unbox_usize(v_fst_2239_);
lean_dec(v_fst_2239_);
v___x_2242_ = lean_usize_to_nat(v___x_2241_);
v___x_2243_ = lean_byte_array_size(v___y_2235_);
v___x_2244_ = l_ByteArray_extract(v___y_2235_, v___x_2242_, v___x_2243_);
lean_dec(v___x_2242_);
lean_dec_ref(v___y_2235_);
v_carry_2224_ = v___x_2244_;
v_a_2225_ = v_snd_2240_;
goto _start;
}
else
{
lean_object* v_a_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2253_; 
lean_dec_ref(v___y_2235_);
lean_dec_ref(v_stream_2223_);
v_a_2246_ = lean_ctor_get(v___x_2237_, 0);
v_isSharedCheck_2253_ = !lean_is_exclusive(v___x_2237_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2248_ = v___x_2237_;
v_isShared_2249_ = v_isSharedCheck_2253_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_a_2246_);
lean_dec(v___x_2237_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2253_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2251_; 
if (v_isShared_2249_ == 0)
{
v___x_2251_ = v___x_2248_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_a_2246_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
}
}
}
else
{
lean_object* v_a_2273_; lean_object* v___x_2275_; uint8_t v_isShared_2276_; uint8_t v_isSharedCheck_2280_; 
lean_dec_ref(v_a_2225_);
lean_dec_ref(v_carry_2224_);
lean_dec_ref(v_stream_2223_);
v_a_2273_ = lean_ctor_get(v___x_2229_, 0);
v_isSharedCheck_2280_ = !lean_is_exclusive(v___x_2229_);
if (v_isSharedCheck_2280_ == 0)
{
v___x_2275_ = v___x_2229_;
v_isShared_2276_ = v_isSharedCheck_2280_;
goto v_resetjp_2274_;
}
else
{
lean_inc(v_a_2273_);
lean_dec(v___x_2229_);
v___x_2275_ = lean_box(0);
v_isShared_2276_ = v_isSharedCheck_2280_;
goto v_resetjp_2274_;
}
v_resetjp_2274_:
{
lean_object* v___x_2278_; 
if (v_isShared_2276_ == 0)
{
v___x_2278_ = v___x_2275_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v_a_2273_);
v___x_2278_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
return v___x_2278_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop___boxed(lean_object* v_stream_2281_, lean_object* v_carry_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_){
_start:
{
lean_object* v_res_2285_; 
v_res_2285_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2281_, v_carry_2282_, v_a_2283_);
return v_res_2285_;
}
}
static lean_object* _init_l_LeanExport_parseStream___closed__3(void){
_start:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2296_ = lean_unsigned_to_nat(0u);
v___x_2297_ = lean_obj_once(&l_LeanExport_instInhabitedExportedEnv_default___closed__1, &l_LeanExport_instInhabitedExportedEnv_default___closed__1_once, _init_l_LeanExport_instInhabitedExportedEnv_default___closed__1);
v___x_2298_ = ((lean_object*)(l_LeanExport_parseStream___closed__2));
v___x_2299_ = ((lean_object*)(l_LeanExport_parseStream___closed__1));
v___x_2300_ = ((lean_object*)(l_LeanExport_parseStream___closed__0));
v___x_2301_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2301_, 0, v___x_2300_);
lean_ctor_set(v___x_2301_, 1, v___x_2299_);
lean_ctor_set(v___x_2301_, 2, v___x_2298_);
lean_ctor_set(v___x_2301_, 3, v___x_2297_);
lean_ctor_set(v___x_2301_, 4, v___x_2298_);
lean_ctor_set(v___x_2301_, 5, v___x_2296_);
return v___x_2301_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream(lean_object* v_stream_2302_){
_start:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___x_2304_ = l_ByteArray_empty;
v___x_2305_ = lean_obj_once(&l_LeanExport_parseStream___closed__3, &l_LeanExport_parseStream___closed__3_once, _init_l_LeanExport_parseStream___closed__3);
v___x_2306_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLoop(v_stream_2302_, v___x_2304_, v___x_2305_);
if (lean_obj_tag(v___x_2306_) == 0)
{
lean_object* v_a_2307_; lean_object* v___x_2309_; uint8_t v_isShared_2310_; uint8_t v_isSharedCheck_2325_; 
v_a_2307_ = lean_ctor_get(v___x_2306_, 0);
v_isSharedCheck_2325_ = !lean_is_exclusive(v___x_2306_);
if (v_isSharedCheck_2325_ == 0)
{
v___x_2309_ = v___x_2306_;
v_isShared_2310_ = v_isSharedCheck_2325_;
goto v_resetjp_2308_;
}
else
{
lean_inc(v_a_2307_);
lean_dec(v___x_2306_);
v___x_2309_ = lean_box(0);
v_isShared_2310_ = v_isSharedCheck_2325_;
goto v_resetjp_2308_;
}
v_resetjp_2308_:
{
lean_object* v_snd_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2323_; 
v_snd_2311_ = lean_ctor_get(v_a_2307_, 1);
v_isSharedCheck_2323_ = !lean_is_exclusive(v_a_2307_);
if (v_isSharedCheck_2323_ == 0)
{
lean_object* v_unused_2324_; 
v_unused_2324_ = lean_ctor_get(v_a_2307_, 0);
lean_dec(v_unused_2324_);
v___x_2313_ = v_a_2307_;
v_isShared_2314_ = v_isSharedCheck_2323_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_snd_2311_);
lean_dec(v_a_2307_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2323_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v_constMap_2315_; lean_object* v_constOrder_2316_; lean_object* v___x_2318_; 
v_constMap_2315_ = lean_ctor_get(v_snd_2311_, 3);
lean_inc_ref(v_constMap_2315_);
v_constOrder_2316_ = lean_ctor_get(v_snd_2311_, 4);
lean_inc_ref(v_constOrder_2316_);
lean_dec(v_snd_2311_);
if (v_isShared_2314_ == 0)
{
lean_ctor_set(v___x_2313_, 1, v_constOrder_2316_);
lean_ctor_set(v___x_2313_, 0, v_constMap_2315_);
v___x_2318_ = v___x_2313_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2322_; 
v_reuseFailAlloc_2322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2322_, 0, v_constMap_2315_);
lean_ctor_set(v_reuseFailAlloc_2322_, 1, v_constOrder_2316_);
v___x_2318_ = v_reuseFailAlloc_2322_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
lean_object* v___x_2320_; 
if (v_isShared_2310_ == 0)
{
lean_ctor_set(v___x_2309_, 0, v___x_2318_);
v___x_2320_ = v___x_2309_;
goto v_reusejp_2319_;
}
else
{
lean_object* v_reuseFailAlloc_2321_; 
v_reuseFailAlloc_2321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2321_, 0, v___x_2318_);
v___x_2320_ = v_reuseFailAlloc_2321_;
goto v_reusejp_2319_;
}
v_reusejp_2319_:
{
return v___x_2320_;
}
}
}
}
}
else
{
lean_object* v_a_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2333_; 
v_a_2326_ = lean_ctor_get(v___x_2306_, 0);
v_isSharedCheck_2333_ = !lean_is_exclusive(v___x_2306_);
if (v_isSharedCheck_2333_ == 0)
{
v___x_2328_ = v___x_2306_;
v_isShared_2329_ = v_isSharedCheck_2333_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_a_2326_);
lean_dec(v___x_2306_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2333_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v___x_2331_; 
if (v_isShared_2329_ == 0)
{
v___x_2331_ = v___x_2328_;
goto v_reusejp_2330_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v_a_2326_);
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
LEAN_EXPORT lean_object* l_LeanExport_parseStream___boxed(lean_object* v_stream_2334_, lean_object* v_a_2335_){
_start:
{
lean_object* v_res_2336_; 
v_res_2336_ = l_LeanExport_parseStream(v_stream_2334_);
return v_res_2336_;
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
