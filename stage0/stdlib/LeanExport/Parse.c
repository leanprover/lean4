// Lean compiler output
// Module: LeanExport.Parse
// Imports: public import Std.Data.HashMap public import Lean.Declaration import Init.Data.Array.GetLit import Init.Data.String.Search import Init.System.IO import Std.Internal.Parsec.String import Lean.Data.Json.Parser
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
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_UInt64_ofNat___boxed(lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Level_imax___override(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lit___override(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_toNat_x3f(lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
lean_object* l_Lean_Level_max___override(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__0;
static lean_once_cell_t l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1;
static lean_once_cell_t l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__2;
static lean_once_cell_t l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__3;
static const lean_array_object l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__4_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_ofNat___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0_value;
static lean_once_cell_t l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Name not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Name index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " bound twice"};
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
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "RecursorRule not found "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "RecursorRule index "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule___closed__0_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0_value;
static const lean_closure_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Duplicate declaration: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Invalid JSON: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Expected JSON object"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__1_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__1_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__2_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Name.str invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pre"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__2_value;
static lean_once_cell_t l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__4_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Name.num invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "i"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__2_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Level.succ invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Level.max invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Level.imax invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Level.param invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Expr.bvar invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Expr.sort invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Expr.const invalid"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "us"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Expr.app invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "fn"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "arg"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__3_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "implicit"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "strictImplicit"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instImplicit"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Invalid binder info: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__4_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Expr.lam invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "body"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "binderInfo"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__4_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Expr.forallE invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Expr.letE invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "nondep"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__3_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Expr.proj invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeName"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "idx"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "struct"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__4_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Expr.lit natVal invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Expr.lit strVal invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Expr.mdata invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "expr"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__3_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "failed to convert to name idx"};
static const lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__0 = (const lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__0_value)}};
static const lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__1 = (const lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "axiomInfo invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "levelParams"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "isUnsafe"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "defnInfo invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hints"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "safety"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unsafe"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__5 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__5_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "safe"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__6 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__6_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "partial"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__7 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__7_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Unknown safety parameter: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__8 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__8_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "opaque"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__9 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__9_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "abbrev"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__10 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__10_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__11 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__11_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "thmInfo invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "opaqueInfo invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "quotInfo invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "kind"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ctor"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__4_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ind"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__5 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__5_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unknown quot kind: "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__6 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__6_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "inductInfo invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "numParams"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "numIndices"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ctors"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__4_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "numNested"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__5 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__5_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "isRec"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__6 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__6_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "isImpredicative"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__7 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__7_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "isK"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__8 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__8_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hasProjections"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__9 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__9_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hasEta"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__10 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__10_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "hasLargeElim"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__11 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__11_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "inductInfo invalid: Expected JSON object"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__12 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__12_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__12_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__13 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__13_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ctorInfo invalid"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "induct"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cidx"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "numFields"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__4_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "recInfo invalid"};
static const lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__0 = (const lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__0_value)}};
static const lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1 = (const lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1_value;
static const lean_string_object l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "nfields"};
static const lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__2 = (const lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__2_value;
static const lean_string_object l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rhs"};
static const lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__3 = (const lean_object*)&l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "numMotives"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "numMinors"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "k"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "rules"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__3_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Inductive invalid, no `recs`"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__0_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__0_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Inductive invalid, no `ctors`"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__2_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__2_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Inductive invalid, no `types`"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__4_value;
static const lean_ctor_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__4_value)}};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__5 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__5_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "types"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__6 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__6_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "recs"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__7 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__7_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__0 = (const lean_object*)&l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__0_value;
static const lean_string_object l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__1 = (const lean_object*)&l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__1_value;
static const lean_string_object l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__2 = (const lean_object*)&l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Unknown export object with keys "};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__0 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__0_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "in"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__1 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__1_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "il"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__2 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__2_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ie"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__3 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__3_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "axiom"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__4 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__4_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "def"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__5 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__5_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "thm"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__6 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__6_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "quot"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__7 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__7_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "inductive"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__8 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__8_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "bvar"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__9 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__9_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "sort"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__10 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__10_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__11 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__11_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__12 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__12_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lam"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__13 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__13_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "forallE"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__14 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__14_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "letE"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__15 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__15_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__16 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__16_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natVal"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__17 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__17_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "strVal"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__18 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__18_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mdata"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__19 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__19_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__20 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__20_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "max"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__21 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__21_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "imax"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__22 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__22_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "param"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__23 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__23_value;
static const lean_string_object l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__24 = (const lean_object*)&l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__24_value;
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems_go(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseMdata(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseMdata___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseFile(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseFile___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_14_, lean_object* v_x_15_){
_start:
{
if (lean_obj_tag(v_x_15_) == 0)
{
return v_x_14_;
}
else
{
lean_object* v_key_16_; lean_object* v_value_17_; lean_object* v_tail_18_; lean_object* v___x_20_; uint8_t v_isShared_21_; uint8_t v_isSharedCheck_41_; 
v_key_16_ = lean_ctor_get(v_x_15_, 0);
v_value_17_ = lean_ctor_get(v_x_15_, 1);
v_tail_18_ = lean_ctor_get(v_x_15_, 2);
v_isSharedCheck_41_ = !lean_is_exclusive(v_x_15_);
if (v_isSharedCheck_41_ == 0)
{
v___x_20_ = v_x_15_;
v_isShared_21_ = v_isSharedCheck_41_;
goto v_resetjp_19_;
}
else
{
lean_inc(v_tail_18_);
lean_inc(v_value_17_);
lean_inc(v_key_16_);
lean_dec(v_x_15_);
v___x_20_ = lean_box(0);
v_isShared_21_ = v_isSharedCheck_41_;
goto v_resetjp_19_;
}
v_resetjp_19_:
{
lean_object* v___x_22_; uint64_t v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v_fold_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v___x_29_; size_t v___x_30_; size_t v___x_31_; size_t v___x_32_; size_t v___x_33_; size_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_22_ = lean_array_get_size(v_x_14_);
v___x_23_ = lean_uint64_of_nat(v_key_16_);
v___x_24_ = 32ULL;
v___x_25_ = lean_uint64_shift_right(v___x_23_, v___x_24_);
v_fold_26_ = lean_uint64_xor(v___x_23_, v___x_25_);
v___x_27_ = 16ULL;
v___x_28_ = lean_uint64_shift_right(v_fold_26_, v___x_27_);
v___x_29_ = lean_uint64_xor(v_fold_26_, v___x_28_);
v___x_30_ = lean_uint64_to_usize(v___x_29_);
v___x_31_ = lean_usize_of_nat(v___x_22_);
v___x_32_ = ((size_t)1ULL);
v___x_33_ = lean_usize_sub(v___x_31_, v___x_32_);
v___x_34_ = lean_usize_land(v___x_30_, v___x_33_);
v___x_35_ = lean_array_uget_borrowed(v_x_14_, v___x_34_);
lean_inc(v___x_35_);
if (v_isShared_21_ == 0)
{
lean_ctor_set(v___x_20_, 2, v___x_35_);
v___x_37_ = v___x_20_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v_key_16_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v_value_17_);
lean_ctor_set(v_reuseFailAlloc_40_, 2, v___x_35_);
v___x_37_ = v_reuseFailAlloc_40_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
lean_object* v___x_38_; 
v___x_38_ = lean_array_uset(v_x_14_, v___x_34_, v___x_37_);
v_x_14_ = v___x_38_;
v_x_15_ = v_tail_18_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2___redArg(lean_object* v_i_42_, lean_object* v_source_43_, lean_object* v_target_44_){
_start:
{
lean_object* v___x_45_; uint8_t v___x_46_; 
v___x_45_ = lean_array_get_size(v_source_43_);
v___x_46_ = lean_nat_dec_lt(v_i_42_, v___x_45_);
if (v___x_46_ == 0)
{
lean_dec_ref(v_source_43_);
lean_dec(v_i_42_);
return v_target_44_;
}
else
{
lean_object* v_es_47_; lean_object* v___x_48_; lean_object* v_source_49_; lean_object* v_target_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v_es_47_ = lean_array_fget(v_source_43_, v_i_42_);
v___x_48_ = lean_box(0);
v_source_49_ = lean_array_fset(v_source_43_, v_i_42_, v___x_48_);
v_target_50_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2_spec__3___redArg(v_target_44_, v_es_47_);
v___x_51_ = lean_unsigned_to_nat(1u);
v___x_52_ = lean_nat_add(v_i_42_, v___x_51_);
lean_dec(v_i_42_);
v_i_42_ = v___x_52_;
v_source_43_ = v_source_49_;
v_target_44_ = v_target_50_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1___redArg(lean_object* v_data_54_){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v_nbuckets_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_55_ = lean_array_get_size(v_data_54_);
v___x_56_ = lean_unsigned_to_nat(2u);
v_nbuckets_57_ = lean_nat_mul(v___x_55_, v___x_56_);
v___x_58_ = lean_unsigned_to_nat(0u);
v___x_59_ = lean_box(0);
v___x_60_ = lean_mk_array(v_nbuckets_57_, v___x_59_);
v___x_61_ = lean_array_propagate_mark(v_data_54_, v___x_60_);
v___x_62_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2___redArg(v___x_58_, v_data_54_, v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__2___redArg(lean_object* v_a_63_, lean_object* v_b_64_, lean_object* v_x_65_){
_start:
{
if (lean_obj_tag(v_x_65_) == 0)
{
lean_dec(v_b_64_);
lean_dec(v_a_63_);
return v_x_65_;
}
else
{
lean_object* v_key_66_; lean_object* v_value_67_; lean_object* v_tail_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_80_; 
v_key_66_ = lean_ctor_get(v_x_65_, 0);
v_value_67_ = lean_ctor_get(v_x_65_, 1);
v_tail_68_ = lean_ctor_get(v_x_65_, 2);
v_isSharedCheck_80_ = !lean_is_exclusive(v_x_65_);
if (v_isSharedCheck_80_ == 0)
{
v___x_70_ = v_x_65_;
v_isShared_71_ = v_isSharedCheck_80_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_tail_68_);
lean_inc(v_value_67_);
lean_inc(v_key_66_);
lean_dec(v_x_65_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_80_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
uint8_t v___x_72_; 
v___x_72_ = lean_nat_dec_eq(v_key_66_, v_a_63_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; lean_object* v___x_75_; 
v___x_73_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__2___redArg(v_a_63_, v_b_64_, v_tail_68_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 2, v___x_73_);
v___x_75_ = v___x_70_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_76_; 
v_reuseFailAlloc_76_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_76_, 0, v_key_66_);
lean_ctor_set(v_reuseFailAlloc_76_, 1, v_value_67_);
lean_ctor_set(v_reuseFailAlloc_76_, 2, v___x_73_);
v___x_75_ = v_reuseFailAlloc_76_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
return v___x_75_;
}
}
else
{
lean_object* v___x_78_; 
lean_dec(v_value_67_);
lean_dec(v_key_66_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 1, v_b_64_);
lean_ctor_set(v___x_70_, 0, v_a_63_);
v___x_78_ = v___x_70_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v_a_63_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_b_64_);
lean_ctor_set(v_reuseFailAlloc_79_, 2, v_tail_68_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg(lean_object* v_a_81_, lean_object* v_x_82_){
_start:
{
if (lean_obj_tag(v_x_82_) == 0)
{
uint8_t v___x_83_; 
v___x_83_ = 0;
return v___x_83_;
}
else
{
lean_object* v_key_84_; lean_object* v_tail_85_; uint8_t v___x_86_; 
v_key_84_ = lean_ctor_get(v_x_82_, 0);
v_tail_85_ = lean_ctor_get(v_x_82_, 2);
v___x_86_ = lean_nat_dec_eq(v_key_84_, v_a_81_);
if (v___x_86_ == 0)
{
v_x_82_ = v_tail_85_;
goto _start;
}
else
{
return v___x_86_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg___boxed(lean_object* v_a_88_, lean_object* v_x_89_){
_start:
{
uint8_t v_res_90_; lean_object* v_r_91_; 
v_res_90_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg(v_a_88_, v_x_89_);
lean_dec(v_x_89_);
lean_dec(v_a_88_);
v_r_91_ = lean_box(v_res_90_);
return v_r_91_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(lean_object* v_m_92_, lean_object* v_a_93_, lean_object* v_b_94_){
_start:
{
lean_object* v_size_95_; lean_object* v_buckets_96_; lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_139_; 
v_size_95_ = lean_ctor_get(v_m_92_, 0);
v_buckets_96_ = lean_ctor_get(v_m_92_, 1);
v_isSharedCheck_139_ = !lean_is_exclusive(v_m_92_);
if (v_isSharedCheck_139_ == 0)
{
v___x_98_ = v_m_92_;
v_isShared_99_ = v_isSharedCheck_139_;
goto v_resetjp_97_;
}
else
{
lean_inc(v_buckets_96_);
lean_inc(v_size_95_);
lean_dec(v_m_92_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_139_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v___x_100_; uint64_t v___x_101_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v_fold_104_; uint64_t v___x_105_; uint64_t v___x_106_; uint64_t v___x_107_; size_t v___x_108_; size_t v___x_109_; size_t v___x_110_; size_t v___x_111_; size_t v___x_112_; lean_object* v_bkt_113_; uint8_t v___x_114_; 
v___x_100_ = lean_array_get_size(v_buckets_96_);
v___x_101_ = lean_uint64_of_nat(v_a_93_);
v___x_102_ = 32ULL;
v___x_103_ = lean_uint64_shift_right(v___x_101_, v___x_102_);
v_fold_104_ = lean_uint64_xor(v___x_101_, v___x_103_);
v___x_105_ = 16ULL;
v___x_106_ = lean_uint64_shift_right(v_fold_104_, v___x_105_);
v___x_107_ = lean_uint64_xor(v_fold_104_, v___x_106_);
v___x_108_ = lean_uint64_to_usize(v___x_107_);
v___x_109_ = lean_usize_of_nat(v___x_100_);
v___x_110_ = ((size_t)1ULL);
v___x_111_ = lean_usize_sub(v___x_109_, v___x_110_);
v___x_112_ = lean_usize_land(v___x_108_, v___x_111_);
v_bkt_113_ = lean_array_uget_borrowed(v_buckets_96_, v___x_112_);
v___x_114_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg(v_a_93_, v_bkt_113_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; lean_object* v_size_x27_116_; lean_object* v___x_117_; lean_object* v_buckets_x27_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_115_ = lean_unsigned_to_nat(1u);
v_size_x27_116_ = lean_nat_add(v_size_95_, v___x_115_);
lean_dec(v_size_95_);
lean_inc(v_bkt_113_);
v___x_117_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_117_, 0, v_a_93_);
lean_ctor_set(v___x_117_, 1, v_b_94_);
lean_ctor_set(v___x_117_, 2, v_bkt_113_);
v_buckets_x27_118_ = lean_array_uset(v_buckets_96_, v___x_112_, v___x_117_);
v___x_119_ = lean_unsigned_to_nat(4u);
v___x_120_ = lean_nat_mul(v_size_x27_116_, v___x_119_);
v___x_121_ = lean_unsigned_to_nat(3u);
v___x_122_ = lean_nat_div(v___x_120_, v___x_121_);
lean_dec(v___x_120_);
v___x_123_ = lean_array_get_size(v_buckets_x27_118_);
v___x_124_ = lean_nat_dec_le(v___x_122_, v___x_123_);
lean_dec(v___x_122_);
if (v___x_124_ == 0)
{
lean_object* v_val_125_; lean_object* v___x_127_; 
v_val_125_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1___redArg(v_buckets_x27_118_);
if (v_isShared_99_ == 0)
{
lean_ctor_set(v___x_98_, 1, v_val_125_);
lean_ctor_set(v___x_98_, 0, v_size_x27_116_);
v___x_127_ = v___x_98_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_size_x27_116_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v_val_125_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
else
{
lean_object* v___x_130_; 
if (v_isShared_99_ == 0)
{
lean_ctor_set(v___x_98_, 1, v_buckets_x27_118_);
lean_ctor_set(v___x_98_, 0, v_size_x27_116_);
v___x_130_ = v___x_98_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_size_x27_116_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_buckets_x27_118_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
}
else
{
lean_object* v___x_132_; lean_object* v_buckets_x27_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_137_; 
lean_inc(v_bkt_113_);
v___x_132_ = lean_box(0);
v_buckets_x27_133_ = lean_array_uset(v_buckets_96_, v___x_112_, v___x_132_);
v___x_134_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__2___redArg(v_a_93_, v_b_94_, v_bkt_113_);
v___x_135_ = lean_array_uset(v_buckets_x27_133_, v___x_112_, v___x_134_);
if (v_isShared_99_ == 0)
{
lean_ctor_set(v___x_98_, 1, v___x_135_);
v___x_137_ = v___x_98_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v_size_95_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v___x_135_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
}
}
}
static lean_object* _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_140_ = lean_box(0);
v___x_141_ = lean_unsigned_to_nat(16u);
v___x_142_ = lean_mk_array(v___x_141_, v___x_140_);
return v___x_142_;
}
}
static lean_object* _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__0, &l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__0_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__0);
v___x_144_ = lean_unsigned_to_nat(0u);
v___x_145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
lean_ctor_set(v___x_145_, 1, v___x_143_);
return v___x_145_;
}
}
static lean_object* _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_146_ = lean_box(0);
v___x_147_ = lean_unsigned_to_nat(0u);
v___x_148_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1);
v___x_149_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v___x_148_, v___x_147_, v___x_146_);
return v___x_149_;
}
}
static lean_object* _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_150_ = lean_box(0);
v___x_151_ = lean_unsigned_to_nat(0u);
v___x_152_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1);
v___x_153_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v___x_152_, v___x_151_, v___x_150_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg(lean_object* v_x_156_, lean_object* v_stream_157_){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_159_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__1);
v___x_160_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__2, &l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__2_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__2);
v___x_161_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__3);
v___x_162_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___closed__4));
v___x_163_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_163_, 0, v_stream_157_);
lean_ctor_set(v___x_163_, 1, v___x_160_);
lean_ctor_set(v___x_163_, 2, v___x_161_);
lean_ctor_set(v___x_163_, 3, v___x_159_);
lean_ctor_set(v___x_163_, 4, v___x_159_);
lean_ctor_set(v___x_163_, 5, v___x_159_);
lean_ctor_set(v___x_163_, 6, v___x_162_);
v___x_164_ = lean_apply_2(v_x_156_, v___x_163_, lean_box(0));
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg___boxed(lean_object* v_x_165_, lean_object* v_stream_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg(v_x_165_, v_stream_166_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run(lean_object* v_00_u03b1_169_, lean_object* v_x_170_, lean_object* v_stream_171_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg(v_x_170_, v_stream_171_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___boxed(lean_object* v_00_u03b1_174_, lean_object* v_x_175_, lean_object* v_stream_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l___private_LeanExport_Parse_0__LeanExport_Parse_M_run(v_00_u03b1_174_, v_x_175_, v_stream_176_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0(lean_object* v_00_u03b2_179_, lean_object* v_m_180_, lean_object* v_a_181_, lean_object* v_b_182_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_m_180_, v_a_181_, v_b_182_);
return v___x_183_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0(lean_object* v_00_u03b2_184_, lean_object* v_a_185_, lean_object* v_x_186_){
_start:
{
uint8_t v___x_187_; 
v___x_187_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg(v_a_185_, v_x_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___boxed(lean_object* v_00_u03b2_188_, lean_object* v_a_189_, lean_object* v_x_190_){
_start:
{
uint8_t v_res_191_; lean_object* v_r_192_; 
v_res_191_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0(v_00_u03b2_188_, v_a_189_, v_x_190_);
lean_dec(v_x_190_);
lean_dec(v_a_189_);
v_r_192_ = lean_box(v_res_191_);
return v_r_192_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1(lean_object* v_00_u03b2_193_, lean_object* v_data_194_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1___redArg(v_data_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__2(lean_object* v_00_u03b2_196_, lean_object* v_a_197_, lean_object* v_b_198_, lean_object* v_x_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__2___redArg(v_a_197_, v_b_198_, v_x_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_201_, lean_object* v_i_202_, lean_object* v_source_203_, lean_object* v_target_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2___redArg(v_i_202_, v_source_203_, v_target_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_206_, lean_object* v_x_207_, lean_object* v_x_208_){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__1_spec__2_spec__3___redArg(v_x_207_, v_x_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(lean_object* v_msg_210_){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_212_, 0, v_msg_210_);
v___x_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg___boxed(lean_object* v_msg_214_, lean_object* v_a_215_){
_start:
{
lean_object* v_res_216_; 
v_res_216_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail___redArg(v_msg_214_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail(lean_object* v_00_u03b1_217_, lean_object* v_msg_218_, lean_object* v_a_219_){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_221_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_221_, 0, v_msg_218_);
v___x_222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_222_, 0, v___x_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_fail___boxed(lean_object* v_00_u03b1_223_, lean_object* v_msg_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_LeanExport_Parse_0__LeanExport_Parse_fail(v_00_u03b1_223_, v_msg_224_, v_a_225_);
lean_dec_ref(v_a_225_);
return v_res_227_;
}
}
static lean_object* _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1(void){
_start:
{
lean_object* v___x_229_; lean_object* v___f_230_; 
v___x_229_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_230_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_230_, 0, v___x_229_);
return v___f_230_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName(lean_object* v_nidx_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_nameMap_235_; lean_object* v___f_236_; lean_object* v___f_237_; lean_object* v___x_238_; 
v_nameMap_235_ = lean_ctor_get(v_a_233_, 1);
v___f_236_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_237_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_nidx_232_);
v___x_238_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_237_, v___f_236_, v_nameMap_235_, v_nidx_232_);
if (lean_obj_tag(v___x_238_) == 1)
{
lean_object* v_val_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_247_; 
lean_dec(v_nidx_232_);
v_val_239_ = lean_ctor_get(v___x_238_, 0);
v_isSharedCheck_247_ = !lean_is_exclusive(v___x_238_);
if (v_isSharedCheck_247_ == 0)
{
v___x_241_ = v___x_238_;
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_val_239_);
lean_dec(v___x_238_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_243_, 0, v_val_239_);
lean_ctor_set(v___x_243_, 1, v_a_233_);
if (v_isShared_242_ == 0)
{
lean_ctor_set_tag(v___x_241_, 0);
lean_ctor_set(v___x_241_, 0, v___x_243_);
v___x_245_ = v___x_241_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
else
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
lean_dec(v___x_238_);
lean_dec_ref(v_a_233_);
v___x_248_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_249_ = l_Nat_reprFast(v_nidx_232_);
v___x_250_ = lean_string_append(v___x_248_, v___x_249_);
lean_dec_ref(v___x_249_);
v___x_251_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_251_, 0, v___x_250_);
v___x_252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
return v___x_252_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getName___boxed(lean_object* v_nidx_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getName(v_nidx_253_, v_a_254_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName(lean_object* v_nidx_259_, lean_object* v_n_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_stream_263_; lean_object* v_nameMap_264_; lean_object* v_levelMap_265_; lean_object* v_exprMap_266_; lean_object* v_recursorRuleMap_267_; lean_object* v_constMap_268_; lean_object* v_constOrder_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_290_; 
v_stream_263_ = lean_ctor_get(v_a_261_, 0);
v_nameMap_264_ = lean_ctor_get(v_a_261_, 1);
v_levelMap_265_ = lean_ctor_get(v_a_261_, 2);
v_exprMap_266_ = lean_ctor_get(v_a_261_, 3);
v_recursorRuleMap_267_ = lean_ctor_get(v_a_261_, 4);
v_constMap_268_ = lean_ctor_get(v_a_261_, 5);
v_constOrder_269_ = lean_ctor_get(v_a_261_, 6);
v_isSharedCheck_290_ = !lean_is_exclusive(v_a_261_);
if (v_isSharedCheck_290_ == 0)
{
v___x_271_ = v_a_261_;
v_isShared_272_ = v_isSharedCheck_290_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_constOrder_269_);
lean_inc(v_constMap_268_);
lean_inc(v_recursorRuleMap_267_);
lean_inc(v_exprMap_266_);
lean_inc(v_levelMap_265_);
lean_inc(v_nameMap_264_);
lean_inc(v_stream_263_);
lean_dec(v_a_261_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_290_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___f_273_; lean_object* v___f_274_; uint8_t v___x_275_; 
v___f_273_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_274_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_nidx_259_);
v___x_275_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_274_, v___f_273_, v_nameMap_264_, v_nidx_259_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
v___x_276_ = lean_box(0);
v___x_277_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_274_, v___f_273_, v_nameMap_264_, v_nidx_259_, v_n_260_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 1, v___x_277_);
v___x_279_ = v___x_271_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v_stream_263_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v___x_277_);
lean_ctor_set(v_reuseFailAlloc_282_, 2, v_levelMap_265_);
lean_ctor_set(v_reuseFailAlloc_282_, 3, v_exprMap_266_);
lean_ctor_set(v_reuseFailAlloc_282_, 4, v_recursorRuleMap_267_);
lean_ctor_set(v_reuseFailAlloc_282_, 5, v_constMap_268_);
lean_ctor_set(v_reuseFailAlloc_282_, 6, v_constOrder_269_);
v___x_279_ = v_reuseFailAlloc_282_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_276_);
lean_ctor_set(v___x_280_, 1, v___x_279_);
v___x_281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
return v___x_281_;
}
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
lean_del_object(v___x_271_);
lean_dec_ref(v_constOrder_269_);
lean_dec_ref(v_constMap_268_);
lean_dec_ref(v_recursorRuleMap_267_);
lean_dec_ref(v_exprMap_266_);
lean_dec_ref(v_levelMap_265_);
lean_dec_ref(v_nameMap_264_);
lean_dec_ref(v_stream_263_);
lean_dec(v_n_260_);
v___x_283_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_284_ = l_Nat_reprFast(v_nidx_259_);
v___x_285_ = lean_string_append(v___x_283_, v___x_284_);
lean_dec_ref(v___x_284_);
v___x_286_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_287_ = lean_string_append(v___x_285_, v___x_286_);
v___x_288_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
v___x_289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
return v___x_289_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addName___boxed(lean_object* v_nidx_291_, lean_object* v_n_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addName(v_nidx_291_, v_n_292_, v_a_293_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(lean_object* v_uidx_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_levelMap_300_; lean_object* v___f_301_; lean_object* v___f_302_; lean_object* v___x_303_; 
v_levelMap_300_ = lean_ctor_get(v_a_298_, 2);
v___f_301_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_302_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_uidx_297_);
v___x_303_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_302_, v___f_301_, v_levelMap_300_, v_uidx_297_);
if (lean_obj_tag(v___x_303_) == 1)
{
lean_object* v_val_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_312_; 
lean_dec(v_uidx_297_);
v_val_304_ = lean_ctor_get(v___x_303_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_312_ == 0)
{
v___x_306_ = v___x_303_;
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_val_304_);
lean_dec(v___x_303_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_310_; 
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v_val_304_);
lean_ctor_set(v___x_308_, 1, v_a_298_);
if (v_isShared_307_ == 0)
{
lean_ctor_set_tag(v___x_306_, 0);
lean_ctor_set(v___x_306_, 0, v___x_308_);
v___x_310_ = v___x_306_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_308_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
lean_dec(v___x_303_);
lean_dec_ref(v_a_298_);
v___x_313_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_314_ = l_Nat_reprFast(v_uidx_297_);
v___x_315_ = lean_string_append(v___x_313_, v___x_314_);
lean_dec_ref(v___x_314_);
v___x_316_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
v___x_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_317_, 0, v___x_316_);
return v___x_317_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___boxed(lean_object* v_uidx_318_, lean_object* v_a_319_, lean_object* v_a_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel(v_uidx_318_, v_a_319_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(lean_object* v_uidx_323_, lean_object* v_l_324_, lean_object* v_a_325_){
_start:
{
lean_object* v_stream_327_; lean_object* v_nameMap_328_; lean_object* v_levelMap_329_; lean_object* v_exprMap_330_; lean_object* v_recursorRuleMap_331_; lean_object* v_constMap_332_; lean_object* v_constOrder_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_354_; 
v_stream_327_ = lean_ctor_get(v_a_325_, 0);
v_nameMap_328_ = lean_ctor_get(v_a_325_, 1);
v_levelMap_329_ = lean_ctor_get(v_a_325_, 2);
v_exprMap_330_ = lean_ctor_get(v_a_325_, 3);
v_recursorRuleMap_331_ = lean_ctor_get(v_a_325_, 4);
v_constMap_332_ = lean_ctor_get(v_a_325_, 5);
v_constOrder_333_ = lean_ctor_get(v_a_325_, 6);
v_isSharedCheck_354_ = !lean_is_exclusive(v_a_325_);
if (v_isSharedCheck_354_ == 0)
{
v___x_335_ = v_a_325_;
v_isShared_336_ = v_isSharedCheck_354_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_constOrder_333_);
lean_inc(v_constMap_332_);
lean_inc(v_recursorRuleMap_331_);
lean_inc(v_exprMap_330_);
lean_inc(v_levelMap_329_);
lean_inc(v_nameMap_328_);
lean_inc(v_stream_327_);
lean_dec(v_a_325_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_354_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___f_337_; lean_object* v___f_338_; uint8_t v___x_339_; 
v___f_337_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_338_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_uidx_323_);
v___x_339_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_338_, v___f_337_, v_levelMap_329_, v_uidx_323_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_340_ = lean_box(0);
v___x_341_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_338_, v___f_337_, v_levelMap_329_, v_uidx_323_, v_l_324_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 2, v___x_341_);
v___x_343_ = v___x_335_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v_stream_327_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_nameMap_328_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v_exprMap_330_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v_recursorRuleMap_331_);
lean_ctor_set(v_reuseFailAlloc_346_, 5, v_constMap_332_);
lean_ctor_set(v_reuseFailAlloc_346_, 6, v_constOrder_333_);
v___x_343_ = v_reuseFailAlloc_346_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_340_);
lean_ctor_set(v___x_344_, 1, v___x_343_);
v___x_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
return v___x_345_;
}
}
else
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
lean_del_object(v___x_335_);
lean_dec_ref(v_constOrder_333_);
lean_dec_ref(v_constMap_332_);
lean_dec_ref(v_recursorRuleMap_331_);
lean_dec_ref(v_exprMap_330_);
lean_dec_ref(v_levelMap_329_);
lean_dec_ref(v_nameMap_328_);
lean_dec_ref(v_stream_327_);
lean_dec(v_l_324_);
v___x_347_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_348_ = l_Nat_reprFast(v_uidx_323_);
v___x_349_ = lean_string_append(v___x_347_, v___x_348_);
lean_dec_ref(v___x_348_);
v___x_350_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_351_ = lean_string_append(v___x_349_, v___x_350_);
v___x_352_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
v___x_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
return v___x_353_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___boxed(lean_object* v_uidx_355_, lean_object* v_l_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel(v_uidx_355_, v_l_356_, v_a_357_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(lean_object* v_eidx_361_, lean_object* v_a_362_){
_start:
{
lean_object* v_exprMap_364_; lean_object* v___f_365_; lean_object* v___f_366_; lean_object* v___x_367_; 
v_exprMap_364_ = lean_ctor_get(v_a_362_, 3);
v___f_365_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_366_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_eidx_361_);
v___x_367_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_366_, v___f_365_, v_exprMap_364_, v_eidx_361_);
if (lean_obj_tag(v___x_367_) == 1)
{
lean_object* v_val_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_376_; 
lean_dec(v_eidx_361_);
v_val_368_ = lean_ctor_get(v___x_367_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_367_);
if (v_isSharedCheck_376_ == 0)
{
v___x_370_ = v___x_367_;
v_isShared_371_ = v_isSharedCheck_376_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_val_368_);
lean_dec(v___x_367_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_376_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_372_, 0, v_val_368_);
lean_ctor_set(v___x_372_, 1, v_a_362_);
if (v_isShared_371_ == 0)
{
lean_ctor_set_tag(v___x_370_, 0);
lean_ctor_set(v___x_370_, 0, v___x_372_);
v___x_374_ = v___x_370_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_372_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
else
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
lean_dec(v___x_367_);
lean_dec_ref(v_a_362_);
v___x_377_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_378_ = l_Nat_reprFast(v_eidx_361_);
v___x_379_ = lean_string_append(v___x_377_, v___x_378_);
lean_dec_ref(v___x_378_);
v___x_380_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
v___x_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___boxed(lean_object* v_eidx_382_, lean_object* v_a_383_, lean_object* v_a_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr(v_eidx_382_, v_a_383_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(lean_object* v_eidx_387_, lean_object* v_e_388_, lean_object* v_a_389_){
_start:
{
lean_object* v_stream_391_; lean_object* v_nameMap_392_; lean_object* v_levelMap_393_; lean_object* v_exprMap_394_; lean_object* v_recursorRuleMap_395_; lean_object* v_constMap_396_; lean_object* v_constOrder_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_418_; 
v_stream_391_ = lean_ctor_get(v_a_389_, 0);
v_nameMap_392_ = lean_ctor_get(v_a_389_, 1);
v_levelMap_393_ = lean_ctor_get(v_a_389_, 2);
v_exprMap_394_ = lean_ctor_get(v_a_389_, 3);
v_recursorRuleMap_395_ = lean_ctor_get(v_a_389_, 4);
v_constMap_396_ = lean_ctor_get(v_a_389_, 5);
v_constOrder_397_ = lean_ctor_get(v_a_389_, 6);
v_isSharedCheck_418_ = !lean_is_exclusive(v_a_389_);
if (v_isSharedCheck_418_ == 0)
{
v___x_399_ = v_a_389_;
v_isShared_400_ = v_isSharedCheck_418_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_constOrder_397_);
lean_inc(v_constMap_396_);
lean_inc(v_recursorRuleMap_395_);
lean_inc(v_exprMap_394_);
lean_inc(v_levelMap_393_);
lean_inc(v_nameMap_392_);
lean_inc(v_stream_391_);
lean_dec(v_a_389_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_418_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___f_401_; lean_object* v___f_402_; uint8_t v___x_403_; 
v___f_401_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_402_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_eidx_387_);
v___x_403_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_402_, v___f_401_, v_exprMap_394_, v_eidx_387_);
if (v___x_403_ == 0)
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_404_ = lean_box(0);
v___x_405_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_402_, v___f_401_, v_exprMap_394_, v_eidx_387_, v_e_388_);
if (v_isShared_400_ == 0)
{
lean_ctor_set(v___x_399_, 3, v___x_405_);
v___x_407_ = v___x_399_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_stream_391_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_nameMap_392_);
lean_ctor_set(v_reuseFailAlloc_410_, 2, v_levelMap_393_);
lean_ctor_set(v_reuseFailAlloc_410_, 3, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_410_, 4, v_recursorRuleMap_395_);
lean_ctor_set(v_reuseFailAlloc_410_, 5, v_constMap_396_);
lean_ctor_set(v_reuseFailAlloc_410_, 6, v_constOrder_397_);
v___x_407_ = v_reuseFailAlloc_410_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_404_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
v___x_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
return v___x_409_;
}
}
else
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
lean_del_object(v___x_399_);
lean_dec_ref(v_constOrder_397_);
lean_dec_ref(v_constMap_396_);
lean_dec_ref(v_recursorRuleMap_395_);
lean_dec_ref(v_exprMap_394_);
lean_dec_ref(v_levelMap_393_);
lean_dec_ref(v_nameMap_392_);
lean_dec_ref(v_stream_391_);
lean_dec_ref(v_e_388_);
v___x_411_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_412_ = l_Nat_reprFast(v_eidx_387_);
v___x_413_ = lean_string_append(v___x_411_, v___x_412_);
lean_dec_ref(v___x_412_);
v___x_414_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_415_ = lean_string_append(v___x_413_, v___x_414_);
v___x_416_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
v___x_417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_417_, 0, v___x_416_);
return v___x_417_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___boxed(lean_object* v_eidx_419_, lean_object* v_e_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr(v_eidx_419_, v_e_420_, v_a_421_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule(lean_object* v_ridx_425_, lean_object* v_a_426_){
_start:
{
lean_object* v_recursorRuleMap_428_; lean_object* v___f_429_; lean_object* v___f_430_; lean_object* v___x_431_; 
v_recursorRuleMap_428_ = lean_ctor_get(v_a_426_, 4);
v___f_429_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_430_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_ridx_425_);
v___x_431_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_430_, v___f_429_, v_recursorRuleMap_428_, v_ridx_425_);
if (lean_obj_tag(v___x_431_) == 1)
{
lean_object* v_val_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_440_; 
lean_dec(v_ridx_425_);
v_val_432_ = lean_ctor_get(v___x_431_, 0);
v_isSharedCheck_440_ = !lean_is_exclusive(v___x_431_);
if (v_isSharedCheck_440_ == 0)
{
v___x_434_ = v___x_431_;
v_isShared_435_ = v_isSharedCheck_440_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_val_432_);
lean_dec(v___x_431_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_440_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_436_; lean_object* v___x_438_; 
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v_val_432_);
lean_ctor_set(v___x_436_, 1, v_a_426_);
if (v_isShared_435_ == 0)
{
lean_ctor_set_tag(v___x_434_, 0);
lean_ctor_set(v___x_434_, 0, v___x_436_);
v___x_438_ = v___x_434_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v___x_436_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
else
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
lean_dec(v___x_431_);
lean_dec_ref(v_a_426_);
v___x_441_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule___closed__0));
v___x_442_ = l_Nat_reprFast(v_ridx_425_);
v___x_443_ = lean_string_append(v___x_441_, v___x_442_);
lean_dec_ref(v___x_442_);
v___x_444_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_444_, 0, v___x_443_);
v___x_445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
return v___x_445_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule___boxed(lean_object* v_ridx_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getRecursorRule(v_ridx_446_, v_a_447_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule(lean_object* v_ridx_451_, lean_object* v_r_452_, lean_object* v_a_453_){
_start:
{
lean_object* v_stream_455_; lean_object* v_nameMap_456_; lean_object* v_levelMap_457_; lean_object* v_exprMap_458_; lean_object* v_recursorRuleMap_459_; lean_object* v_constMap_460_; lean_object* v_constOrder_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_482_; 
v_stream_455_ = lean_ctor_get(v_a_453_, 0);
v_nameMap_456_ = lean_ctor_get(v_a_453_, 1);
v_levelMap_457_ = lean_ctor_get(v_a_453_, 2);
v_exprMap_458_ = lean_ctor_get(v_a_453_, 3);
v_recursorRuleMap_459_ = lean_ctor_get(v_a_453_, 4);
v_constMap_460_ = lean_ctor_get(v_a_453_, 5);
v_constOrder_461_ = lean_ctor_get(v_a_453_, 6);
v_isSharedCheck_482_ = !lean_is_exclusive(v_a_453_);
if (v_isSharedCheck_482_ == 0)
{
v___x_463_ = v_a_453_;
v_isShared_464_ = v_isSharedCheck_482_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_constOrder_461_);
lean_inc(v_constMap_460_);
lean_inc(v_recursorRuleMap_459_);
lean_inc(v_exprMap_458_);
lean_inc(v_levelMap_457_);
lean_inc(v_nameMap_456_);
lean_inc(v_stream_455_);
lean_dec(v_a_453_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_482_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___f_465_; lean_object* v___f_466_; uint8_t v___x_467_; 
v___f_465_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__0));
v___f_466_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1, &l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__1);
lean_inc(v_ridx_451_);
v___x_467_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_466_, v___f_465_, v_recursorRuleMap_459_, v_ridx_451_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_471_; 
v___x_468_ = lean_box(0);
v___x_469_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_466_, v___f_465_, v_recursorRuleMap_459_, v_ridx_451_, v_r_452_);
if (v_isShared_464_ == 0)
{
lean_ctor_set(v___x_463_, 4, v___x_469_);
v___x_471_ = v___x_463_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v_stream_455_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v_nameMap_456_);
lean_ctor_set(v_reuseFailAlloc_474_, 2, v_levelMap_457_);
lean_ctor_set(v_reuseFailAlloc_474_, 3, v_exprMap_458_);
lean_ctor_set(v_reuseFailAlloc_474_, 4, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_474_, 5, v_constMap_460_);
lean_ctor_set(v_reuseFailAlloc_474_, 6, v_constOrder_461_);
v___x_471_ = v_reuseFailAlloc_474_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_468_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
v___x_473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
return v___x_473_;
}
}
else
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
lean_del_object(v___x_463_);
lean_dec_ref(v_constOrder_461_);
lean_dec_ref(v_constMap_460_);
lean_dec_ref(v_recursorRuleMap_459_);
lean_dec_ref(v_exprMap_458_);
lean_dec_ref(v_levelMap_457_);
lean_dec_ref(v_nameMap_456_);
lean_dec_ref(v_stream_455_);
lean_dec_ref(v_r_452_);
v___x_475_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule___closed__0));
v___x_476_ = l_Nat_reprFast(v_ridx_451_);
v___x_477_ = lean_string_append(v___x_475_, v___x_476_);
lean_dec_ref(v___x_476_);
v___x_478_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_479_ = lean_string_append(v___x_477_, v___x_478_);
v___x_480_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
v___x_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_481_, 0, v___x_480_);
return v___x_481_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule___boxed(lean_object* v_ridx_483_, lean_object* v_r_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addRecursorRule(v_ridx_483_, v_r_484_, v_a_485_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(lean_object* v_name_491_, lean_object* v_d_492_, lean_object* v_a_493_){
_start:
{
lean_object* v_stream_495_; lean_object* v_nameMap_496_; lean_object* v_levelMap_497_; lean_object* v_exprMap_498_; lean_object* v_recursorRuleMap_499_; lean_object* v_constMap_500_; lean_object* v_constOrder_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_521_; 
v_stream_495_ = lean_ctor_get(v_a_493_, 0);
v_nameMap_496_ = lean_ctor_get(v_a_493_, 1);
v_levelMap_497_ = lean_ctor_get(v_a_493_, 2);
v_exprMap_498_ = lean_ctor_get(v_a_493_, 3);
v_recursorRuleMap_499_ = lean_ctor_get(v_a_493_, 4);
v_constMap_500_ = lean_ctor_get(v_a_493_, 5);
v_constOrder_501_ = lean_ctor_get(v_a_493_, 6);
v_isSharedCheck_521_ = !lean_is_exclusive(v_a_493_);
if (v_isSharedCheck_521_ == 0)
{
v___x_503_ = v_a_493_;
v_isShared_504_ = v_isSharedCheck_521_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_constOrder_501_);
lean_inc(v_constMap_500_);
lean_inc(v_recursorRuleMap_499_);
lean_inc(v_exprMap_498_);
lean_inc(v_levelMap_497_);
lean_inc(v_nameMap_496_);
lean_inc(v_stream_495_);
lean_dec(v_a_493_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_521_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_505_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__0));
v___x_506_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__1));
lean_inc(v_name_491_);
v___x_507_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_505_, v___x_506_, v_constMap_500_, v_name_491_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_508_ = lean_box(0);
lean_inc(v_name_491_);
v___x_509_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_505_, v___x_506_, v_constMap_500_, v_name_491_, v_d_492_);
v___x_510_ = lean_array_push(v_constOrder_501_, v_name_491_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 6, v___x_510_);
lean_ctor_set(v___x_503_, 5, v___x_509_);
v___x_512_ = v___x_503_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v_stream_495_);
lean_ctor_set(v_reuseFailAlloc_515_, 1, v_nameMap_496_);
lean_ctor_set(v_reuseFailAlloc_515_, 2, v_levelMap_497_);
lean_ctor_set(v_reuseFailAlloc_515_, 3, v_exprMap_498_);
lean_ctor_set(v_reuseFailAlloc_515_, 4, v_recursorRuleMap_499_);
lean_ctor_set(v_reuseFailAlloc_515_, 5, v___x_509_);
lean_ctor_set(v_reuseFailAlloc_515_, 6, v___x_510_);
v___x_512_ = v_reuseFailAlloc_515_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_508_);
lean_ctor_set(v___x_513_, 1, v___x_512_);
v___x_514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
return v___x_514_;
}
}
else
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
lean_del_object(v___x_503_);
lean_dec_ref(v_constOrder_501_);
lean_dec_ref(v_constMap_500_);
lean_dec_ref(v_recursorRuleMap_499_);
lean_dec_ref(v_exprMap_498_);
lean_dec_ref(v_levelMap_497_);
lean_dec_ref(v_nameMap_496_);
lean_dec_ref(v_stream_495_);
lean_dec_ref(v_d_492_);
v___x_516_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_517_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_491_, v___x_507_);
v___x_518_ = lean_string_append(v___x_516_, v___x_517_);
lean_dec_ref(v___x_517_);
v___x_519_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
v___x_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
return v___x_520_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___boxed(lean_object* v_name_522_, lean_object* v_d_523_, lean_object* v_a_524_, lean_object* v_a_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l___private_LeanExport_Parse_0__LeanExport_Parse_addConst(v_name_522_, v_d_523_, v_a_524_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj(lean_object* v_line_531_, lean_object* v_a_532_){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = l_Lean_Json_parse(v_line_531_);
if (lean_obj_tag(v___x_534_) == 0)
{
lean_object* v_a_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_545_; 
lean_dec_ref(v_a_532_);
v_a_535_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_545_ == 0)
{
v___x_537_ = v___x_534_;
v_isShared_538_ = v_isSharedCheck_545_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_a_535_);
lean_dec(v___x_534_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_545_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_542_; 
v___x_539_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__0));
v___x_540_ = lean_string_append(v___x_539_, v_a_535_);
lean_dec(v_a_535_);
if (v_isShared_538_ == 0)
{
lean_ctor_set_tag(v___x_537_, 18);
lean_ctor_set(v___x_537_, 0, v___x_540_);
v___x_542_ = v___x_537_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v___x_540_);
v___x_542_ = v_reuseFailAlloc_544_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
lean_object* v___x_543_; 
v___x_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
return v___x_543_;
}
}
}
else
{
lean_object* v_a_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_563_; 
v_a_546_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_563_ == 0)
{
v___x_548_ = v___x_534_;
v_isShared_549_ = v_isSharedCheck_563_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_a_546_);
lean_dec(v___x_534_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_563_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
if (lean_obj_tag(v_a_546_) == 5)
{
lean_object* v_kvPairs_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_558_; 
lean_del_object(v___x_548_);
v_kvPairs_550_ = lean_ctor_get(v_a_546_, 0);
v_isSharedCheck_558_ = !lean_is_exclusive(v_a_546_);
if (v_isSharedCheck_558_ == 0)
{
v___x_552_ = v_a_546_;
v_isShared_553_ = v_isSharedCheck_558_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_kvPairs_550_);
lean_dec(v_a_546_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_558_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_554_, 0, v_kvPairs_550_);
lean_ctor_set(v___x_554_, 1, v_a_532_);
if (v_isShared_553_ == 0)
{
lean_ctor_set_tag(v___x_552_, 0);
lean_ctor_set(v___x_552_, 0, v___x_554_);
v___x_556_ = v___x_552_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v___x_554_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
else
{
lean_object* v___x_559_; lean_object* v___x_561_; 
lean_dec(v_a_546_);
lean_dec_ref(v_a_532_);
v___x_559_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__2));
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 0, v___x_559_);
v___x_561_ = v___x_548_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_559_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___boxed(lean_object* v_line_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj(v_line_564_, v_a_565_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___redArg(lean_object* v_a_568_, lean_object* v_x_569_){
_start:
{
if (lean_obj_tag(v_x_569_) == 0)
{
lean_object* v___x_570_; 
v___x_570_ = lean_box(0);
return v___x_570_;
}
else
{
lean_object* v_key_571_; lean_object* v_value_572_; lean_object* v_tail_573_; uint8_t v___x_574_; 
v_key_571_ = lean_ctor_get(v_x_569_, 0);
v_value_572_ = lean_ctor_get(v_x_569_, 1);
v_tail_573_ = lean_ctor_get(v_x_569_, 2);
v___x_574_ = lean_nat_dec_eq(v_key_571_, v_a_568_);
if (v___x_574_ == 0)
{
v_x_569_ = v_tail_573_;
goto _start;
}
else
{
lean_object* v___x_576_; 
lean_inc(v_value_572_);
v___x_576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_576_, 0, v_value_572_);
return v___x_576_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___redArg___boxed(lean_object* v_a_577_, lean_object* v_x_578_){
_start:
{
lean_object* v_res_579_; 
v_res_579_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___redArg(v_a_577_, v_x_578_);
lean_dec(v_x_578_);
lean_dec(v_a_577_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(lean_object* v_m_580_, lean_object* v_a_581_){
_start:
{
lean_object* v_buckets_582_; lean_object* v___x_583_; uint64_t v___x_584_; uint64_t v___x_585_; uint64_t v___x_586_; uint64_t v_fold_587_; uint64_t v___x_588_; uint64_t v___x_589_; uint64_t v___x_590_; size_t v___x_591_; size_t v___x_592_; size_t v___x_593_; size_t v___x_594_; size_t v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v_buckets_582_ = lean_ctor_get(v_m_580_, 1);
v___x_583_ = lean_array_get_size(v_buckets_582_);
v___x_584_ = lean_uint64_of_nat(v_a_581_);
v___x_585_ = 32ULL;
v___x_586_ = lean_uint64_shift_right(v___x_584_, v___x_585_);
v_fold_587_ = lean_uint64_xor(v___x_584_, v___x_586_);
v___x_588_ = 16ULL;
v___x_589_ = lean_uint64_shift_right(v_fold_587_, v___x_588_);
v___x_590_ = lean_uint64_xor(v_fold_587_, v___x_589_);
v___x_591_ = lean_uint64_to_usize(v___x_590_);
v___x_592_ = lean_usize_of_nat(v___x_583_);
v___x_593_ = ((size_t)1ULL);
v___x_594_ = lean_usize_sub(v___x_592_, v___x_593_);
v___x_595_ = lean_usize_land(v___x_591_, v___x_594_);
v___x_596_ = lean_array_uget_borrowed(v_buckets_582_, v___x_595_);
v___x_597_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___redArg(v_a_581_, v___x_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg___boxed(lean_object* v_m_598_, lean_object* v_a_599_){
_start:
{
lean_object* v_res_600_; 
v_res_600_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_m_598_, v_a_599_);
lean_dec(v_a_599_);
lean_dec_ref(v_m_598_);
return v_res_600_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(lean_object* v_t_601_, lean_object* v_k_602_){
_start:
{
if (lean_obj_tag(v_t_601_) == 0)
{
lean_object* v_k_603_; lean_object* v_v_604_; lean_object* v_l_605_; lean_object* v_r_606_; uint8_t v___x_607_; 
v_k_603_ = lean_ctor_get(v_t_601_, 1);
v_v_604_ = lean_ctor_get(v_t_601_, 2);
v_l_605_ = lean_ctor_get(v_t_601_, 3);
v_r_606_ = lean_ctor_get(v_t_601_, 4);
v___x_607_ = lean_string_compare(v_k_602_, v_k_603_);
switch(v___x_607_)
{
case 0:
{
v_t_601_ = v_l_605_;
goto _start;
}
case 1:
{
lean_object* v___x_609_; 
lean_inc(v_v_604_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v_v_604_);
return v___x_609_;
}
default: 
{
v_t_601_ = v_r_606_;
goto _start;
}
}
}
else
{
lean_object* v___x_611_; 
v___x_611_ = lean_box(0);
return v___x_611_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg___boxed(lean_object* v_t_612_, lean_object* v_k_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_t_612_, v_k_613_);
lean_dec_ref(v_k_613_);
lean_dec(v_t_612_);
return v_res_614_;
}
}
static lean_object* _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3(void){
_start:
{
lean_object* v_natZero_619_; lean_object* v_intZero_620_; 
v_natZero_619_ = lean_unsigned_to_nat(0u);
v_intZero_620_ = lean_nat_to_int(v_natZero_619_);
return v_intZero_620_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr(lean_object* v_json_622_, lean_object* v_a_623_){
_start:
{
if (lean_obj_tag(v_json_622_) == 5)
{
lean_object* v_kvPairs_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v_kvPairs_631_ = lean_ctor_get(v_json_622_, 0);
v___x_632_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__2));
v___x_633_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_631_, v___x_632_);
if (lean_obj_tag(v___x_633_) == 1)
{
lean_object* v_val_634_; 
v_val_634_ = lean_ctor_get(v___x_633_, 0);
lean_inc(v_val_634_);
lean_dec_ref_known(v___x_633_, 1);
if (lean_obj_tag(v_val_634_) == 2)
{
lean_object* v_n_635_; lean_object* v_mantissa_636_; lean_object* v_exponent_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_681_; 
v_n_635_ = lean_ctor_get(v_val_634_, 0);
lean_inc_ref(v_n_635_);
lean_dec_ref_known(v_val_634_, 1);
v_mantissa_636_ = lean_ctor_get(v_n_635_, 0);
v_exponent_637_ = lean_ctor_get(v_n_635_, 1);
v_isSharedCheck_681_ = !lean_is_exclusive(v_n_635_);
if (v_isSharedCheck_681_ == 0)
{
v___x_639_ = v_n_635_;
v_isShared_640_ = v_isSharedCheck_681_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_exponent_637_);
lean_inc(v_mantissa_636_);
lean_dec(v_n_635_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_681_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v_natZero_641_; lean_object* v_intZero_642_; uint8_t v_isNeg_643_; 
v_natZero_641_ = lean_unsigned_to_nat(0u);
v_intZero_642_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_643_ = lean_int_dec_lt(v_mantissa_636_, v_intZero_642_);
if (v_isNeg_643_ == 0)
{
uint8_t v___x_644_; 
v___x_644_ = lean_nat_dec_eq(v_exponent_637_, v_natZero_641_);
lean_dec(v_exponent_637_);
if (v___x_644_ == 0)
{
lean_del_object(v___x_639_);
lean_dec(v_mantissa_636_);
lean_dec_ref(v_a_623_);
goto v___jp_625_;
}
else
{
lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_645_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__4));
v___x_646_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_631_, v___x_645_);
if (lean_obj_tag(v___x_646_) == 1)
{
lean_object* v_val_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_680_; 
v_val_647_ = lean_ctor_get(v___x_646_, 0);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_646_);
if (v_isSharedCheck_680_ == 0)
{
v___x_649_ = v___x_646_;
v_isShared_650_ = v_isSharedCheck_680_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_val_647_);
lean_dec(v___x_646_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_680_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
if (lean_obj_tag(v_val_647_) == 3)
{
lean_object* v_s_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_679_; 
v_s_651_ = lean_ctor_get(v_val_647_, 0);
v_isSharedCheck_679_ = !lean_is_exclusive(v_val_647_);
if (v_isSharedCheck_679_ == 0)
{
v___x_653_ = v_val_647_;
v_isShared_654_ = v_isSharedCheck_679_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_s_651_);
lean_dec(v_val_647_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_679_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v_nameMap_655_; lean_object* v_a_656_; lean_object* v___x_657_; 
v_nameMap_655_ = lean_ctor_get(v_a_623_, 1);
v_a_656_ = lean_nat_abs(v_mantissa_636_);
lean_dec(v_mantissa_636_);
v___x_657_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_655_, v_a_656_);
if (lean_obj_tag(v___x_657_) == 1)
{
lean_object* v_val_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_669_; 
lean_dec(v_a_656_);
lean_del_object(v___x_653_);
lean_del_object(v___x_649_);
v_val_658_ = lean_ctor_get(v___x_657_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_657_);
if (v_isSharedCheck_669_ == 0)
{
v___x_660_ = v___x_657_;
v_isShared_661_ = v_isSharedCheck_669_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_val_658_);
lean_dec(v___x_657_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_669_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_662_; lean_object* v___x_664_; 
v___x_662_ = l_Lean_Name_str___override(v_val_658_, v_s_651_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 1, v_a_623_);
lean_ctor_set(v___x_639_, 0, v___x_662_);
v___x_664_ = v___x_639_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_662_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_a_623_);
v___x_664_ = v_reuseFailAlloc_668_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
lean_object* v___x_666_; 
if (v_isShared_661_ == 0)
{
lean_ctor_set_tag(v___x_660_, 0);
lean_ctor_set(v___x_660_, 0, v___x_664_);
v___x_666_ = v___x_660_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_664_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
}
}
else
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_674_; 
lean_dec(v___x_657_);
lean_dec_ref(v_s_651_);
lean_del_object(v___x_639_);
lean_dec_ref(v_a_623_);
v___x_670_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_671_ = l_Nat_reprFast(v_a_656_);
v___x_672_ = lean_string_append(v___x_670_, v___x_671_);
lean_dec_ref(v___x_671_);
if (v_isShared_654_ == 0)
{
lean_ctor_set_tag(v___x_653_, 18);
lean_ctor_set(v___x_653_, 0, v___x_672_);
v___x_674_ = v___x_653_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v___x_672_);
v___x_674_ = v_reuseFailAlloc_678_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_676_; 
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v___x_674_);
v___x_676_ = v___x_649_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_674_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
}
}
else
{
lean_del_object(v___x_649_);
lean_dec(v_val_647_);
lean_del_object(v___x_639_);
lean_dec(v_mantissa_636_);
lean_dec_ref(v_a_623_);
goto v___jp_628_;
}
}
}
else
{
lean_dec(v___x_646_);
lean_del_object(v___x_639_);
lean_dec(v_mantissa_636_);
lean_dec_ref(v_a_623_);
goto v___jp_628_;
}
}
}
else
{
lean_del_object(v___x_639_);
lean_dec(v_exponent_637_);
lean_dec(v_mantissa_636_);
lean_dec_ref(v_a_623_);
goto v___jp_625_;
}
}
}
else
{
lean_dec(v_val_634_);
lean_dec_ref(v_a_623_);
goto v___jp_625_;
}
}
else
{
lean_dec(v___x_633_);
lean_dec_ref(v_a_623_);
goto v___jp_625_;
}
}
else
{
lean_object* v___x_682_; lean_object* v___x_683_; 
lean_dec_ref(v_a_623_);
v___x_682_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__1));
v___x_683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_683_, 0, v___x_682_);
return v___x_683_;
}
v___jp_625_:
{
lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_626_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__1));
v___x_627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_627_, 0, v___x_626_);
return v___x_627_;
}
v___jp_628_:
{
lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_629_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__1));
v___x_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
return v___x_630_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___boxed(lean_object* v_json_684_, lean_object* v_a_685_, lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr(v_json_684_, v_a_685_);
lean_dec(v_json_684_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0(lean_object* v_00_u03b4_688_, lean_object* v_t_689_, lean_object* v_k_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_t_689_, v_k_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___boxed(lean_object* v_00_u03b4_692_, lean_object* v_t_693_, lean_object* v_k_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0(v_00_u03b4_692_, v_t_693_, v_k_694_);
lean_dec_ref(v_k_694_);
lean_dec(v_t_693_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1(lean_object* v_00_u03b2_696_, lean_object* v_m_697_, lean_object* v_a_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_m_697_, v_a_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___boxed(lean_object* v_00_u03b2_700_, lean_object* v_m_701_, lean_object* v_a_702_){
_start:
{
lean_object* v_res_703_; 
v_res_703_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1(v_00_u03b2_700_, v_m_701_, v_a_702_);
lean_dec(v_a_702_);
lean_dec_ref(v_m_701_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1(lean_object* v_00_u03b2_704_, lean_object* v_a_705_, lean_object* v_x_706_){
_start:
{
lean_object* v___x_707_; 
v___x_707_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___redArg(v_a_705_, v_x_706_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1___boxed(lean_object* v_00_u03b2_708_, lean_object* v_a_709_, lean_object* v_x_710_){
_start:
{
lean_object* v_res_711_; 
v_res_711_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1_spec__1(v_00_u03b2_708_, v_a_709_, v_x_710_);
lean_dec(v_x_710_);
lean_dec(v_a_709_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum(lean_object* v_json_716_, lean_object* v_a_717_){
_start:
{
if (lean_obj_tag(v_json_716_) == 5)
{
lean_object* v_kvPairs_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v_kvPairs_725_ = lean_ctor_get(v_json_716_, 0);
v___x_726_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__2));
v___x_727_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_725_, v___x_726_);
if (lean_obj_tag(v___x_727_) == 1)
{
lean_object* v_val_728_; 
v_val_728_ = lean_ctor_get(v___x_727_, 0);
lean_inc(v_val_728_);
lean_dec_ref_known(v___x_727_, 1);
if (lean_obj_tag(v_val_728_) == 2)
{
lean_object* v_n_729_; lean_object* v_mantissa_730_; lean_object* v_exponent_731_; lean_object* v_natZero_732_; lean_object* v_intZero_733_; uint8_t v_isNeg_734_; 
v_n_729_ = lean_ctor_get(v_val_728_, 0);
lean_inc_ref(v_n_729_);
lean_dec_ref_known(v_val_728_, 1);
v_mantissa_730_ = lean_ctor_get(v_n_729_, 0);
lean_inc(v_mantissa_730_);
v_exponent_731_ = lean_ctor_get(v_n_729_, 1);
lean_inc(v_exponent_731_);
lean_dec_ref(v_n_729_);
v_natZero_732_ = lean_unsigned_to_nat(0u);
v_intZero_733_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_734_ = lean_int_dec_lt(v_mantissa_730_, v_intZero_733_);
if (v_isNeg_734_ == 0)
{
uint8_t v___x_735_; 
v___x_735_ = lean_nat_dec_eq(v_exponent_731_, v_natZero_732_);
lean_dec(v_exponent_731_);
if (v___x_735_ == 0)
{
lean_dec(v_mantissa_730_);
lean_dec_ref(v_a_717_);
goto v___jp_719_;
}
else
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__2));
v___x_737_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_725_, v___x_736_);
if (lean_obj_tag(v___x_737_) == 1)
{
lean_object* v_val_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_780_; 
v_val_738_ = lean_ctor_get(v___x_737_, 0);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_737_);
if (v_isSharedCheck_780_ == 0)
{
v___x_740_ = v___x_737_;
v_isShared_741_ = v_isSharedCheck_780_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_val_738_);
lean_dec(v___x_737_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_780_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
if (lean_obj_tag(v_val_738_) == 2)
{
lean_object* v_n_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_779_; 
v_n_742_ = lean_ctor_get(v_val_738_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v_val_738_);
if (v_isSharedCheck_779_ == 0)
{
v___x_744_ = v_val_738_;
v_isShared_745_ = v_isSharedCheck_779_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_n_742_);
lean_dec(v_val_738_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_779_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v_mantissa_746_; lean_object* v_exponent_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_778_; 
v_mantissa_746_ = lean_ctor_get(v_n_742_, 0);
v_exponent_747_ = lean_ctor_get(v_n_742_, 1);
v_isSharedCheck_778_ = !lean_is_exclusive(v_n_742_);
if (v_isSharedCheck_778_ == 0)
{
v___x_749_ = v_n_742_;
v_isShared_750_ = v_isSharedCheck_778_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_exponent_747_);
lean_inc(v_mantissa_746_);
lean_dec(v_n_742_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_778_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
uint8_t v_isNeg_751_; 
v_isNeg_751_ = lean_int_dec_lt(v_mantissa_746_, v_intZero_733_);
if (v_isNeg_751_ == 0)
{
uint8_t v___x_752_; 
v___x_752_ = lean_nat_dec_eq(v_exponent_747_, v_natZero_732_);
lean_dec(v_exponent_747_);
if (v___x_752_ == 0)
{
lean_del_object(v___x_749_);
lean_dec(v_mantissa_746_);
lean_del_object(v___x_744_);
lean_del_object(v___x_740_);
lean_dec(v_mantissa_730_);
lean_dec_ref(v_a_717_);
goto v___jp_722_;
}
else
{
lean_object* v_nameMap_753_; lean_object* v_a_754_; lean_object* v___x_755_; 
v_nameMap_753_ = lean_ctor_get(v_a_717_, 1);
v_a_754_ = lean_nat_abs(v_mantissa_730_);
lean_dec(v_mantissa_730_);
v___x_755_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_753_, v_a_754_);
if (lean_obj_tag(v___x_755_) == 1)
{
lean_object* v_val_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_768_; 
lean_dec(v_a_754_);
lean_del_object(v___x_744_);
lean_del_object(v___x_740_);
v_val_756_ = lean_ctor_get(v___x_755_, 0);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_755_);
if (v_isSharedCheck_768_ == 0)
{
v___x_758_ = v___x_755_;
v_isShared_759_ = v_isSharedCheck_768_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_val_756_);
lean_dec(v___x_755_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_768_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v_a_760_; lean_object* v___x_761_; lean_object* v___x_763_; 
v_a_760_ = lean_nat_abs(v_mantissa_746_);
lean_dec(v_mantissa_746_);
v___x_761_ = l_Lean_Name_num___override(v_val_756_, v_a_760_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v_a_717_);
lean_ctor_set(v___x_749_, 0, v___x_761_);
v___x_763_ = v___x_749_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_a_717_);
v___x_763_ = v_reuseFailAlloc_767_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_765_; 
if (v_isShared_759_ == 0)
{
lean_ctor_set_tag(v___x_758_, 0);
lean_ctor_set(v___x_758_, 0, v___x_763_);
v___x_765_ = v___x_758_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_763_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
else
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_773_; 
lean_dec(v___x_755_);
lean_del_object(v___x_749_);
lean_dec(v_mantissa_746_);
lean_dec_ref(v_a_717_);
v___x_769_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_770_ = l_Nat_reprFast(v_a_754_);
v___x_771_ = lean_string_append(v___x_769_, v___x_770_);
lean_dec_ref(v___x_770_);
if (v_isShared_745_ == 0)
{
lean_ctor_set_tag(v___x_744_, 18);
lean_ctor_set(v___x_744_, 0, v___x_771_);
v___x_773_ = v___x_744_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v___x_771_);
v___x_773_ = v_reuseFailAlloc_777_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
lean_object* v___x_775_; 
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 0, v___x_773_);
v___x_775_ = v___x_740_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v___x_773_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
}
else
{
lean_del_object(v___x_749_);
lean_dec(v_exponent_747_);
lean_dec(v_mantissa_746_);
lean_del_object(v___x_744_);
lean_del_object(v___x_740_);
lean_dec(v_mantissa_730_);
lean_dec_ref(v_a_717_);
goto v___jp_722_;
}
}
}
}
else
{
lean_del_object(v___x_740_);
lean_dec(v_val_738_);
lean_dec(v_mantissa_730_);
lean_dec_ref(v_a_717_);
goto v___jp_722_;
}
}
}
else
{
lean_dec(v___x_737_);
lean_dec(v_mantissa_730_);
lean_dec_ref(v_a_717_);
goto v___jp_722_;
}
}
}
else
{
lean_dec(v_exponent_731_);
lean_dec(v_mantissa_730_);
lean_dec_ref(v_a_717_);
goto v___jp_719_;
}
}
else
{
lean_dec(v_val_728_);
lean_dec_ref(v_a_717_);
goto v___jp_719_;
}
}
else
{
lean_dec(v___x_727_);
lean_dec_ref(v_a_717_);
goto v___jp_719_;
}
}
else
{
lean_object* v___x_781_; lean_object* v___x_782_; 
lean_dec_ref(v_a_717_);
v___x_781_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__1));
v___x_782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
return v___x_782_;
}
v___jp_719_:
{
lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_720_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__1));
v___x_721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_721_, 0, v___x_720_);
return v___x_721_;
}
v___jp_722_:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___closed__1));
v___x_724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
return v___x_724_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum___boxed(lean_object* v_json_783_, lean_object* v_a_784_, lean_object* v_a_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum(v_json_783_, v_a_784_);
lean_dec(v_json_783_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc(lean_object* v_json_790_, lean_object* v_a_791_){
_start:
{
if (lean_obj_tag(v_json_790_) == 2)
{
lean_object* v_n_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_832_; 
v_n_796_ = lean_ctor_get(v_json_790_, 0);
v_isSharedCheck_832_ = !lean_is_exclusive(v_json_790_);
if (v_isSharedCheck_832_ == 0)
{
v___x_798_ = v_json_790_;
v_isShared_799_ = v_isSharedCheck_832_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_n_796_);
lean_dec(v_json_790_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_832_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v_mantissa_800_; lean_object* v_exponent_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_831_; 
v_mantissa_800_ = lean_ctor_get(v_n_796_, 0);
v_exponent_801_ = lean_ctor_get(v_n_796_, 1);
v_isSharedCheck_831_ = !lean_is_exclusive(v_n_796_);
if (v_isSharedCheck_831_ == 0)
{
v___x_803_ = v_n_796_;
v_isShared_804_ = v_isSharedCheck_831_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_exponent_801_);
lean_inc(v_mantissa_800_);
lean_dec(v_n_796_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_831_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v_natZero_805_; lean_object* v_intZero_806_; uint8_t v_isNeg_807_; 
v_natZero_805_ = lean_unsigned_to_nat(0u);
v_intZero_806_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_807_ = lean_int_dec_lt(v_mantissa_800_, v_intZero_806_);
if (v_isNeg_807_ == 0)
{
uint8_t v___x_808_; 
v___x_808_ = lean_nat_dec_eq(v_exponent_801_, v_natZero_805_);
lean_dec(v_exponent_801_);
if (v___x_808_ == 0)
{
lean_del_object(v___x_803_);
lean_dec(v_mantissa_800_);
lean_del_object(v___x_798_);
lean_dec_ref(v_a_791_);
goto v___jp_793_;
}
else
{
lean_object* v_levelMap_809_; lean_object* v_a_810_; lean_object* v___x_811_; 
v_levelMap_809_ = lean_ctor_get(v_a_791_, 2);
v_a_810_ = lean_nat_abs(v_mantissa_800_);
lean_dec(v_mantissa_800_);
v___x_811_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_levelMap_809_, v_a_810_);
if (lean_obj_tag(v___x_811_) == 1)
{
lean_object* v_val_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_823_; 
lean_dec(v_a_810_);
lean_del_object(v___x_798_);
v_val_812_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_823_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_823_ == 0)
{
v___x_814_ = v___x_811_;
v_isShared_815_ = v_isSharedCheck_823_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_val_812_);
lean_dec(v___x_811_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_823_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v___x_816_; lean_object* v___x_818_; 
v___x_816_ = l_Lean_Level_succ___override(v_val_812_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 1, v_a_791_);
lean_ctor_set(v___x_803_, 0, v___x_816_);
v___x_818_ = v___x_803_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v___x_816_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v_a_791_);
v___x_818_ = v_reuseFailAlloc_822_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
lean_object* v___x_820_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set_tag(v___x_814_, 0);
lean_ctor_set(v___x_814_, 0, v___x_818_);
v___x_820_ = v___x_814_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_818_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
return v___x_820_;
}
}
}
}
else
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_828_; 
lean_dec(v___x_811_);
lean_del_object(v___x_803_);
lean_dec_ref(v_a_791_);
v___x_824_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_825_ = l_Nat_reprFast(v_a_810_);
v___x_826_ = lean_string_append(v___x_824_, v___x_825_);
lean_dec_ref(v___x_825_);
if (v_isShared_799_ == 0)
{
lean_ctor_set_tag(v___x_798_, 18);
lean_ctor_set(v___x_798_, 0, v___x_826_);
v___x_828_ = v___x_798_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v___x_826_);
v___x_828_ = v_reuseFailAlloc_830_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
lean_object* v___x_829_; 
v___x_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
return v___x_829_;
}
}
}
}
else
{
lean_del_object(v___x_803_);
lean_dec(v_exponent_801_);
lean_dec(v_mantissa_800_);
lean_del_object(v___x_798_);
lean_dec_ref(v_a_791_);
goto v___jp_793_;
}
}
}
}
else
{
lean_dec_ref(v_a_791_);
lean_dec(v_json_790_);
goto v___jp_793_;
}
v___jp_793_:
{
lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_794_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___closed__1));
v___x_795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
return v___x_795_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc___boxed(lean_object* v_json_833_, lean_object* v_a_834_, lean_object* v_a_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc(v_json_833_, v_a_834_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax(lean_object* v_json_840_, lean_object* v_a_841_){
_start:
{
if (lean_obj_tag(v_json_840_) == 4)
{
lean_object* v_elems_846_; lean_object* v___x_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v_elems_846_ = lean_ctor_get(v_json_840_, 0);
v___x_847_ = lean_array_get_size(v_elems_846_);
v___x_848_ = lean_unsigned_to_nat(2u);
v___x_849_ = lean_nat_dec_eq(v___x_847_, v___x_848_);
if (v___x_849_ == 0)
{
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = lean_array_fget(v_elems_846_, v___x_850_);
if (lean_obj_tag(v___x_851_) == 2)
{
lean_object* v_n_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_916_; 
v_n_852_ = lean_ctor_get(v___x_851_, 0);
v_isSharedCheck_916_ = !lean_is_exclusive(v___x_851_);
if (v_isSharedCheck_916_ == 0)
{
v___x_854_ = v___x_851_;
v_isShared_855_ = v_isSharedCheck_916_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_n_852_);
lean_dec(v___x_851_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_916_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v_mantissa_856_; lean_object* v_exponent_857_; lean_object* v_intZero_858_; uint8_t v_isNeg_859_; 
v_mantissa_856_ = lean_ctor_get(v_n_852_, 0);
lean_inc(v_mantissa_856_);
v_exponent_857_ = lean_ctor_get(v_n_852_, 1);
lean_inc(v_exponent_857_);
lean_dec_ref(v_n_852_);
v_intZero_858_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_859_ = lean_int_dec_lt(v_mantissa_856_, v_intZero_858_);
if (v_isNeg_859_ == 0)
{
uint8_t v___x_860_; 
v___x_860_ = lean_nat_dec_eq(v_exponent_857_, v___x_850_);
lean_dec(v_exponent_857_);
if (v___x_860_ == 0)
{
lean_dec(v_mantissa_856_);
lean_del_object(v___x_854_);
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
else
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = lean_unsigned_to_nat(1u);
v___x_862_ = lean_array_fget(v_elems_846_, v___x_861_);
if (lean_obj_tag(v___x_862_) == 2)
{
lean_object* v_n_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_915_; 
v_n_863_ = lean_ctor_get(v___x_862_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_862_);
if (v_isSharedCheck_915_ == 0)
{
v___x_865_ = v___x_862_;
v_isShared_866_ = v_isSharedCheck_915_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_n_863_);
lean_dec(v___x_862_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_915_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v_mantissa_867_; lean_object* v_exponent_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_914_; 
v_mantissa_867_ = lean_ctor_get(v_n_863_, 0);
v_exponent_868_ = lean_ctor_get(v_n_863_, 1);
v_isSharedCheck_914_ = !lean_is_exclusive(v_n_863_);
if (v_isSharedCheck_914_ == 0)
{
v___x_870_ = v_n_863_;
v_isShared_871_ = v_isSharedCheck_914_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_exponent_868_);
lean_inc(v_mantissa_867_);
lean_dec(v_n_863_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_914_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
uint8_t v_isNeg_872_; 
v_isNeg_872_ = lean_int_dec_lt(v_mantissa_867_, v_intZero_858_);
if (v_isNeg_872_ == 0)
{
uint8_t v___x_873_; 
v___x_873_ = lean_nat_dec_eq(v_exponent_868_, v___x_850_);
lean_dec(v_exponent_868_);
if (v___x_873_ == 0)
{
lean_del_object(v___x_870_);
lean_dec(v_mantissa_867_);
lean_del_object(v___x_865_);
lean_dec(v_mantissa_856_);
lean_del_object(v___x_854_);
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
else
{
lean_object* v_levelMap_874_; lean_object* v_a_875_; lean_object* v___x_876_; 
v_levelMap_874_ = lean_ctor_get(v_a_841_, 2);
v_a_875_ = lean_nat_abs(v_mantissa_856_);
lean_dec(v_mantissa_856_);
v___x_876_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_levelMap_874_, v_a_875_);
if (lean_obj_tag(v___x_876_) == 1)
{
lean_object* v_val_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_904_; 
lean_dec(v_a_875_);
lean_del_object(v___x_854_);
v_val_877_ = lean_ctor_get(v___x_876_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_904_ == 0)
{
v___x_879_ = v___x_876_;
v_isShared_880_ = v_isSharedCheck_904_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_val_877_);
lean_dec(v___x_876_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_904_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v_a_881_; lean_object* v___x_882_; 
v_a_881_ = lean_nat_abs(v_mantissa_867_);
lean_dec(v_mantissa_867_);
v___x_882_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_levelMap_874_, v_a_881_);
if (lean_obj_tag(v___x_882_) == 1)
{
lean_object* v_val_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_894_; 
lean_dec(v_a_881_);
lean_del_object(v___x_879_);
lean_del_object(v___x_865_);
v_val_883_ = lean_ctor_get(v___x_882_, 0);
v_isSharedCheck_894_ = !lean_is_exclusive(v___x_882_);
if (v_isSharedCheck_894_ == 0)
{
v___x_885_ = v___x_882_;
v_isShared_886_ = v_isSharedCheck_894_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_val_883_);
lean_dec(v___x_882_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_894_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; lean_object* v___x_889_; 
v___x_887_ = l_Lean_Level_max___override(v_val_877_, v_val_883_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 1, v_a_841_);
lean_ctor_set(v___x_870_, 0, v___x_887_);
v___x_889_ = v___x_870_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v___x_887_);
lean_ctor_set(v_reuseFailAlloc_893_, 1, v_a_841_);
v___x_889_ = v_reuseFailAlloc_893_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_891_; 
if (v_isShared_886_ == 0)
{
lean_ctor_set_tag(v___x_885_, 0);
lean_ctor_set(v___x_885_, 0, v___x_889_);
v___x_891_ = v___x_885_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___x_889_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
}
else
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_899_; 
lean_dec(v___x_882_);
lean_dec(v_val_877_);
lean_del_object(v___x_870_);
lean_dec_ref(v_a_841_);
v___x_895_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_896_ = l_Nat_reprFast(v_a_881_);
v___x_897_ = lean_string_append(v___x_895_, v___x_896_);
lean_dec_ref(v___x_896_);
if (v_isShared_880_ == 0)
{
lean_ctor_set_tag(v___x_879_, 18);
lean_ctor_set(v___x_879_, 0, v___x_897_);
v___x_899_ = v___x_879_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_897_);
v___x_899_ = v_reuseFailAlloc_903_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
lean_object* v___x_901_; 
if (v_isShared_866_ == 0)
{
lean_ctor_set_tag(v___x_865_, 1);
lean_ctor_set(v___x_865_, 0, v___x_899_);
v___x_901_ = v___x_865_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v___x_899_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
return v___x_901_;
}
}
}
}
}
else
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_909_; 
lean_dec(v___x_876_);
lean_del_object(v___x_870_);
lean_dec(v_mantissa_867_);
lean_dec_ref(v_a_841_);
v___x_905_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_906_ = l_Nat_reprFast(v_a_875_);
v___x_907_ = lean_string_append(v___x_905_, v___x_906_);
lean_dec_ref(v___x_906_);
if (v_isShared_866_ == 0)
{
lean_ctor_set_tag(v___x_865_, 18);
lean_ctor_set(v___x_865_, 0, v___x_907_);
v___x_909_ = v___x_865_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v___x_907_);
v___x_909_ = v_reuseFailAlloc_913_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
lean_object* v___x_911_; 
if (v_isShared_855_ == 0)
{
lean_ctor_set_tag(v___x_854_, 1);
lean_ctor_set(v___x_854_, 0, v___x_909_);
v___x_911_ = v___x_854_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___x_909_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
}
}
else
{
lean_del_object(v___x_870_);
lean_dec(v_exponent_868_);
lean_dec(v_mantissa_867_);
lean_del_object(v___x_865_);
lean_dec(v_mantissa_856_);
lean_del_object(v___x_854_);
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
}
}
}
else
{
lean_dec(v___x_862_);
lean_dec(v_mantissa_856_);
lean_del_object(v___x_854_);
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
}
}
else
{
lean_dec(v_exponent_857_);
lean_dec(v_mantissa_856_);
lean_del_object(v___x_854_);
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
}
}
else
{
lean_dec(v___x_851_);
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
}
}
else
{
lean_dec_ref(v_a_841_);
goto v___jp_843_;
}
v___jp_843_:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___closed__1));
v___x_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_845_, 0, v___x_844_);
return v___x_845_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax___boxed(lean_object* v_json_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax(v_json_917_, v_a_918_);
lean_dec(v_json_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax(lean_object* v_json_924_, lean_object* v_a_925_){
_start:
{
if (lean_obj_tag(v_json_924_) == 4)
{
lean_object* v_elems_930_; lean_object* v___x_931_; lean_object* v___x_932_; uint8_t v___x_933_; 
v_elems_930_ = lean_ctor_get(v_json_924_, 0);
v___x_931_ = lean_array_get_size(v_elems_930_);
v___x_932_ = lean_unsigned_to_nat(2u);
v___x_933_ = lean_nat_dec_eq(v___x_931_, v___x_932_);
if (v___x_933_ == 0)
{
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
else
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = lean_unsigned_to_nat(0u);
v___x_935_ = lean_array_fget(v_elems_930_, v___x_934_);
if (lean_obj_tag(v___x_935_) == 2)
{
lean_object* v_n_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_1000_; 
v_n_936_ = lean_ctor_get(v___x_935_, 0);
v_isSharedCheck_1000_ = !lean_is_exclusive(v___x_935_);
if (v_isSharedCheck_1000_ == 0)
{
v___x_938_ = v___x_935_;
v_isShared_939_ = v_isSharedCheck_1000_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_n_936_);
lean_dec(v___x_935_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_1000_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v_mantissa_940_; lean_object* v_exponent_941_; lean_object* v_intZero_942_; uint8_t v_isNeg_943_; 
v_mantissa_940_ = lean_ctor_get(v_n_936_, 0);
lean_inc(v_mantissa_940_);
v_exponent_941_ = lean_ctor_get(v_n_936_, 1);
lean_inc(v_exponent_941_);
lean_dec_ref(v_n_936_);
v_intZero_942_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_943_ = lean_int_dec_lt(v_mantissa_940_, v_intZero_942_);
if (v_isNeg_943_ == 0)
{
uint8_t v___x_944_; 
v___x_944_ = lean_nat_dec_eq(v_exponent_941_, v___x_934_);
lean_dec(v_exponent_941_);
if (v___x_944_ == 0)
{
lean_dec(v_mantissa_940_);
lean_del_object(v___x_938_);
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
else
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = lean_unsigned_to_nat(1u);
v___x_946_ = lean_array_fget(v_elems_930_, v___x_945_);
if (lean_obj_tag(v___x_946_) == 2)
{
lean_object* v_n_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_999_; 
v_n_947_ = lean_ctor_get(v___x_946_, 0);
v_isSharedCheck_999_ = !lean_is_exclusive(v___x_946_);
if (v_isSharedCheck_999_ == 0)
{
v___x_949_ = v___x_946_;
v_isShared_950_ = v_isSharedCheck_999_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_n_947_);
lean_dec(v___x_946_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_999_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
lean_object* v_mantissa_951_; lean_object* v_exponent_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_998_; 
v_mantissa_951_ = lean_ctor_get(v_n_947_, 0);
v_exponent_952_ = lean_ctor_get(v_n_947_, 1);
v_isSharedCheck_998_ = !lean_is_exclusive(v_n_947_);
if (v_isSharedCheck_998_ == 0)
{
v___x_954_ = v_n_947_;
v_isShared_955_ = v_isSharedCheck_998_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_exponent_952_);
lean_inc(v_mantissa_951_);
lean_dec(v_n_947_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_998_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
uint8_t v_isNeg_956_; 
v_isNeg_956_ = lean_int_dec_lt(v_mantissa_951_, v_intZero_942_);
if (v_isNeg_956_ == 0)
{
uint8_t v___x_957_; 
v___x_957_ = lean_nat_dec_eq(v_exponent_952_, v___x_934_);
lean_dec(v_exponent_952_);
if (v___x_957_ == 0)
{
lean_del_object(v___x_954_);
lean_dec(v_mantissa_951_);
lean_del_object(v___x_949_);
lean_dec(v_mantissa_940_);
lean_del_object(v___x_938_);
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
else
{
lean_object* v_levelMap_958_; lean_object* v_a_959_; lean_object* v___x_960_; 
v_levelMap_958_ = lean_ctor_get(v_a_925_, 2);
v_a_959_ = lean_nat_abs(v_mantissa_940_);
lean_dec(v_mantissa_940_);
v___x_960_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_levelMap_958_, v_a_959_);
if (lean_obj_tag(v___x_960_) == 1)
{
lean_object* v_val_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_988_; 
lean_dec(v_a_959_);
lean_del_object(v___x_938_);
v_val_961_ = lean_ctor_get(v___x_960_, 0);
v_isSharedCheck_988_ = !lean_is_exclusive(v___x_960_);
if (v_isSharedCheck_988_ == 0)
{
v___x_963_ = v___x_960_;
v_isShared_964_ = v_isSharedCheck_988_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_val_961_);
lean_dec(v___x_960_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_988_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v_a_965_; lean_object* v___x_966_; 
v_a_965_ = lean_nat_abs(v_mantissa_951_);
lean_dec(v_mantissa_951_);
v___x_966_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_levelMap_958_, v_a_965_);
if (lean_obj_tag(v___x_966_) == 1)
{
lean_object* v_val_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_978_; 
lean_dec(v_a_965_);
lean_del_object(v___x_963_);
lean_del_object(v___x_949_);
v_val_967_ = lean_ctor_get(v___x_966_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v___x_966_);
if (v_isSharedCheck_978_ == 0)
{
v___x_969_ = v___x_966_;
v_isShared_970_ = v_isSharedCheck_978_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_val_967_);
lean_dec(v___x_966_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_978_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_971_; lean_object* v___x_973_; 
v___x_971_ = l_Lean_Level_imax___override(v_val_961_, v_val_967_);
if (v_isShared_955_ == 0)
{
lean_ctor_set(v___x_954_, 1, v_a_925_);
lean_ctor_set(v___x_954_, 0, v___x_971_);
v___x_973_ = v___x_954_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_971_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_a_925_);
v___x_973_ = v_reuseFailAlloc_977_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
lean_object* v___x_975_; 
if (v_isShared_970_ == 0)
{
lean_ctor_set_tag(v___x_969_, 0);
lean_ctor_set(v___x_969_, 0, v___x_973_);
v___x_975_ = v___x_969_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_973_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
else
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_983_; 
lean_dec(v___x_966_);
lean_dec(v_val_961_);
lean_del_object(v___x_954_);
lean_dec_ref(v_a_925_);
v___x_979_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_980_ = l_Nat_reprFast(v_a_965_);
v___x_981_ = lean_string_append(v___x_979_, v___x_980_);
lean_dec_ref(v___x_980_);
if (v_isShared_964_ == 0)
{
lean_ctor_set_tag(v___x_963_, 18);
lean_ctor_set(v___x_963_, 0, v___x_981_);
v___x_983_ = v___x_963_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v___x_981_);
v___x_983_ = v_reuseFailAlloc_987_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
lean_object* v___x_985_; 
if (v_isShared_950_ == 0)
{
lean_ctor_set_tag(v___x_949_, 1);
lean_ctor_set(v___x_949_, 0, v___x_983_);
v___x_985_ = v___x_949_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_983_);
v___x_985_ = v_reuseFailAlloc_986_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
return v___x_985_;
}
}
}
}
}
else
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_993_; 
lean_dec(v___x_960_);
lean_del_object(v___x_954_);
lean_dec(v_mantissa_951_);
lean_dec_ref(v_a_925_);
v___x_989_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_990_ = l_Nat_reprFast(v_a_959_);
v___x_991_ = lean_string_append(v___x_989_, v___x_990_);
lean_dec_ref(v___x_990_);
if (v_isShared_950_ == 0)
{
lean_ctor_set_tag(v___x_949_, 18);
lean_ctor_set(v___x_949_, 0, v___x_991_);
v___x_993_ = v___x_949_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v___x_991_);
v___x_993_ = v_reuseFailAlloc_997_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
lean_object* v___x_995_; 
if (v_isShared_939_ == 0)
{
lean_ctor_set_tag(v___x_938_, 1);
lean_ctor_set(v___x_938_, 0, v___x_993_);
v___x_995_ = v___x_938_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_993_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
}
}
else
{
lean_del_object(v___x_954_);
lean_dec(v_exponent_952_);
lean_dec(v_mantissa_951_);
lean_del_object(v___x_949_);
lean_dec(v_mantissa_940_);
lean_del_object(v___x_938_);
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
}
}
}
else
{
lean_dec(v___x_946_);
lean_dec(v_mantissa_940_);
lean_del_object(v___x_938_);
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
}
}
else
{
lean_dec(v_exponent_941_);
lean_dec(v_mantissa_940_);
lean_del_object(v___x_938_);
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
}
}
else
{
lean_dec(v___x_935_);
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
}
}
else
{
lean_dec_ref(v_a_925_);
goto v___jp_927_;
}
v___jp_927_:
{
lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_928_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___closed__1));
v___x_929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
return v___x_929_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax___boxed(lean_object* v_json_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax(v_json_1001_, v_a_1002_);
lean_dec(v_json_1001_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam(lean_object* v_json_1008_, lean_object* v_a_1009_){
_start:
{
if (lean_obj_tag(v_json_1008_) == 2)
{
lean_object* v_n_1014_; lean_object* v___x_1016_; uint8_t v_isShared_1017_; uint8_t v_isSharedCheck_1050_; 
v_n_1014_ = lean_ctor_get(v_json_1008_, 0);
v_isSharedCheck_1050_ = !lean_is_exclusive(v_json_1008_);
if (v_isSharedCheck_1050_ == 0)
{
v___x_1016_ = v_json_1008_;
v_isShared_1017_ = v_isSharedCheck_1050_;
goto v_resetjp_1015_;
}
else
{
lean_inc(v_n_1014_);
lean_dec(v_json_1008_);
v___x_1016_ = lean_box(0);
v_isShared_1017_ = v_isSharedCheck_1050_;
goto v_resetjp_1015_;
}
v_resetjp_1015_:
{
lean_object* v_mantissa_1018_; lean_object* v_exponent_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1049_; 
v_mantissa_1018_ = lean_ctor_get(v_n_1014_, 0);
v_exponent_1019_ = lean_ctor_get(v_n_1014_, 1);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_n_1014_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1021_ = v_n_1014_;
v_isShared_1022_ = v_isSharedCheck_1049_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_exponent_1019_);
lean_inc(v_mantissa_1018_);
lean_dec(v_n_1014_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1049_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v_natZero_1023_; lean_object* v_intZero_1024_; uint8_t v_isNeg_1025_; 
v_natZero_1023_ = lean_unsigned_to_nat(0u);
v_intZero_1024_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1025_ = lean_int_dec_lt(v_mantissa_1018_, v_intZero_1024_);
if (v_isNeg_1025_ == 0)
{
uint8_t v___x_1026_; 
v___x_1026_ = lean_nat_dec_eq(v_exponent_1019_, v_natZero_1023_);
lean_dec(v_exponent_1019_);
if (v___x_1026_ == 0)
{
lean_del_object(v___x_1021_);
lean_dec(v_mantissa_1018_);
lean_del_object(v___x_1016_);
lean_dec_ref(v_a_1009_);
goto v___jp_1011_;
}
else
{
lean_object* v_nameMap_1027_; lean_object* v_a_1028_; lean_object* v___x_1029_; 
v_nameMap_1027_ = lean_ctor_get(v_a_1009_, 1);
v_a_1028_ = lean_nat_abs(v_mantissa_1018_);
lean_dec(v_mantissa_1018_);
v___x_1029_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_1027_, v_a_1028_);
if (lean_obj_tag(v___x_1029_) == 1)
{
lean_object* v_val_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1041_; 
lean_dec(v_a_1028_);
lean_del_object(v___x_1016_);
v_val_1030_ = lean_ctor_get(v___x_1029_, 0);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___x_1029_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1032_ = v___x_1029_;
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_val_1030_);
lean_dec(v___x_1029_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1034_; lean_object* v___x_1036_; 
v___x_1034_ = l_Lean_Level_param___override(v_val_1030_);
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 1, v_a_1009_);
lean_ctor_set(v___x_1021_, 0, v___x_1034_);
v___x_1036_ = v___x_1021_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_a_1009_);
v___x_1036_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1038_; 
if (v_isShared_1033_ == 0)
{
lean_ctor_set_tag(v___x_1032_, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1036_);
v___x_1038_ = v___x_1032_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1036_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
else
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1046_; 
lean_dec(v___x_1029_);
lean_del_object(v___x_1021_);
lean_dec_ref(v_a_1009_);
v___x_1042_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_1043_ = l_Nat_reprFast(v_a_1028_);
v___x_1044_ = lean_string_append(v___x_1042_, v___x_1043_);
lean_dec_ref(v___x_1043_);
if (v_isShared_1017_ == 0)
{
lean_ctor_set_tag(v___x_1016_, 18);
lean_ctor_set(v___x_1016_, 0, v___x_1044_);
v___x_1046_ = v___x_1016_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1044_);
v___x_1046_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
lean_object* v___x_1047_; 
v___x_1047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1046_);
return v___x_1047_;
}
}
}
}
else
{
lean_del_object(v___x_1021_);
lean_dec(v_exponent_1019_);
lean_dec(v_mantissa_1018_);
lean_del_object(v___x_1016_);
lean_dec_ref(v_a_1009_);
goto v___jp_1011_;
}
}
}
}
else
{
lean_dec_ref(v_a_1009_);
lean_dec(v_json_1008_);
goto v___jp_1011_;
}
v___jp_1011_:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1012_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___closed__1));
v___x_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
return v___x_1013_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam___boxed(lean_object* v_json_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam(v_json_1051_, v_a_1052_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar(lean_object* v_json_1058_, lean_object* v_a_1059_){
_start:
{
if (lean_obj_tag(v_json_1058_) == 2)
{
lean_object* v_n_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1086_; 
v_n_1064_ = lean_ctor_get(v_json_1058_, 0);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_json_1058_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1066_ = v_json_1058_;
v_isShared_1067_ = v_isSharedCheck_1086_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_n_1064_);
lean_dec(v_json_1058_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1086_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v_mantissa_1068_; lean_object* v_exponent_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1085_; 
v_mantissa_1068_ = lean_ctor_get(v_n_1064_, 0);
v_exponent_1069_ = lean_ctor_get(v_n_1064_, 1);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_n_1064_);
if (v_isSharedCheck_1085_ == 0)
{
v___x_1071_ = v_n_1064_;
v_isShared_1072_ = v_isSharedCheck_1085_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_exponent_1069_);
lean_inc(v_mantissa_1068_);
lean_dec(v_n_1064_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1085_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v_natZero_1073_; lean_object* v_intZero_1074_; uint8_t v_isNeg_1075_; 
v_natZero_1073_ = lean_unsigned_to_nat(0u);
v_intZero_1074_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1075_ = lean_int_dec_lt(v_mantissa_1068_, v_intZero_1074_);
if (v_isNeg_1075_ == 0)
{
uint8_t v___x_1076_; 
v___x_1076_ = lean_nat_dec_eq(v_exponent_1069_, v_natZero_1073_);
lean_dec(v_exponent_1069_);
if (v___x_1076_ == 0)
{
lean_del_object(v___x_1071_);
lean_dec(v_mantissa_1068_);
lean_del_object(v___x_1066_);
lean_dec_ref(v_a_1059_);
goto v___jp_1061_;
}
else
{
lean_object* v_a_1077_; lean_object* v___x_1078_; lean_object* v___x_1080_; 
v_a_1077_ = lean_nat_abs(v_mantissa_1068_);
lean_dec(v_mantissa_1068_);
v___x_1078_ = l_Lean_Expr_bvar___override(v_a_1077_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 1, v_a_1059_);
lean_ctor_set(v___x_1071_, 0, v___x_1078_);
v___x_1080_ = v___x_1071_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1078_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_a_1059_);
v___x_1080_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1082_; 
if (v_isShared_1067_ == 0)
{
lean_ctor_set_tag(v___x_1066_, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1080_);
v___x_1082_ = v___x_1066_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1080_);
v___x_1082_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
return v___x_1082_;
}
}
}
}
else
{
lean_del_object(v___x_1071_);
lean_dec(v_exponent_1069_);
lean_dec(v_mantissa_1068_);
lean_del_object(v___x_1066_);
lean_dec_ref(v_a_1059_);
goto v___jp_1061_;
}
}
}
}
else
{
lean_dec_ref(v_a_1059_);
lean_dec(v_json_1058_);
goto v___jp_1061_;
}
v___jp_1061_:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___closed__1));
v___x_1063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
return v___x_1063_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar___boxed(lean_object* v_json_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar(v_json_1087_, v_a_1088_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort(lean_object* v_json_1094_, lean_object* v_a_1095_){
_start:
{
if (lean_obj_tag(v_json_1094_) == 2)
{
lean_object* v_n_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1136_; 
v_n_1100_ = lean_ctor_get(v_json_1094_, 0);
v_isSharedCheck_1136_ = !lean_is_exclusive(v_json_1094_);
if (v_isSharedCheck_1136_ == 0)
{
v___x_1102_ = v_json_1094_;
v_isShared_1103_ = v_isSharedCheck_1136_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_n_1100_);
lean_dec(v_json_1094_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1136_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
lean_object* v_mantissa_1104_; lean_object* v_exponent_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1135_; 
v_mantissa_1104_ = lean_ctor_get(v_n_1100_, 0);
v_exponent_1105_ = lean_ctor_get(v_n_1100_, 1);
v_isSharedCheck_1135_ = !lean_is_exclusive(v_n_1100_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1107_ = v_n_1100_;
v_isShared_1108_ = v_isSharedCheck_1135_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_exponent_1105_);
lean_inc(v_mantissa_1104_);
lean_dec(v_n_1100_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1135_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v_natZero_1109_; lean_object* v_intZero_1110_; uint8_t v_isNeg_1111_; 
v_natZero_1109_ = lean_unsigned_to_nat(0u);
v_intZero_1110_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1111_ = lean_int_dec_lt(v_mantissa_1104_, v_intZero_1110_);
if (v_isNeg_1111_ == 0)
{
uint8_t v___x_1112_; 
v___x_1112_ = lean_nat_dec_eq(v_exponent_1105_, v_natZero_1109_);
lean_dec(v_exponent_1105_);
if (v___x_1112_ == 0)
{
lean_del_object(v___x_1107_);
lean_dec(v_mantissa_1104_);
lean_del_object(v___x_1102_);
lean_dec_ref(v_a_1095_);
goto v___jp_1097_;
}
else
{
lean_object* v_levelMap_1113_; lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_levelMap_1113_ = lean_ctor_get(v_a_1095_, 2);
v_a_1114_ = lean_nat_abs(v_mantissa_1104_);
lean_dec(v_mantissa_1104_);
v___x_1115_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_levelMap_1113_, v_a_1114_);
if (lean_obj_tag(v___x_1115_) == 1)
{
lean_object* v_val_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1127_; 
lean_dec(v_a_1114_);
lean_del_object(v___x_1102_);
v_val_1116_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1127_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1118_ = v___x_1115_;
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_val_1116_);
lean_dec(v___x_1115_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1120_; lean_object* v___x_1122_; 
v___x_1120_ = l_Lean_Expr_sort___override(v_val_1116_);
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 1, v_a_1095_);
lean_ctor_set(v___x_1107_, 0, v___x_1120_);
v___x_1122_ = v___x_1107_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v_a_1095_);
v___x_1122_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
lean_object* v___x_1124_; 
if (v_isShared_1119_ == 0)
{
lean_ctor_set_tag(v___x_1118_, 0);
lean_ctor_set(v___x_1118_, 0, v___x_1122_);
v___x_1124_ = v___x_1118_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1122_);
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
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
lean_dec(v___x_1115_);
lean_del_object(v___x_1107_);
lean_dec_ref(v_a_1095_);
v___x_1128_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_1129_ = l_Nat_reprFast(v_a_1114_);
v___x_1130_ = lean_string_append(v___x_1128_, v___x_1129_);
lean_dec_ref(v___x_1129_);
if (v_isShared_1103_ == 0)
{
lean_ctor_set_tag(v___x_1102_, 18);
lean_ctor_set(v___x_1102_, 0, v___x_1130_);
v___x_1132_ = v___x_1102_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1130_);
v___x_1132_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
return v___x_1133_;
}
}
}
}
else
{
lean_del_object(v___x_1107_);
lean_dec(v_exponent_1105_);
lean_dec(v_mantissa_1104_);
lean_del_object(v___x_1102_);
lean_dec_ref(v_a_1095_);
goto v___jp_1097_;
}
}
}
}
else
{
lean_dec_ref(v_a_1095_);
lean_dec(v_json_1094_);
goto v___jp_1097_;
}
v___jp_1097_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___closed__1));
v___x_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
return v___x_1099_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort___boxed(lean_object* v_json_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort(v_json_1137_, v_a_1138_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0(size_t v_sz_1144_, size_t v_i_1145_, lean_object* v_bs_1146_, lean_object* v___y_1147_){
_start:
{
uint8_t v___x_1152_; 
v___x_1152_ = lean_usize_dec_lt(v_i_1145_, v_sz_1144_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1153_, 0, v_bs_1146_);
lean_ctor_set(v___x_1153_, 1, v___y_1147_);
v___x_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
return v___x_1154_;
}
else
{
lean_object* v_v_1155_; 
v_v_1155_ = lean_array_uget(v_bs_1146_, v_i_1145_);
if (lean_obj_tag(v_v_1155_) == 2)
{
lean_object* v_n_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1182_; 
v_n_1156_ = lean_ctor_get(v_v_1155_, 0);
v_isSharedCheck_1182_ = !lean_is_exclusive(v_v_1155_);
if (v_isSharedCheck_1182_ == 0)
{
v___x_1158_ = v_v_1155_;
v_isShared_1159_ = v_isSharedCheck_1182_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_n_1156_);
lean_dec(v_v_1155_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1182_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v_mantissa_1160_; lean_object* v_exponent_1161_; lean_object* v_natZero_1162_; lean_object* v_intZero_1163_; uint8_t v_isNeg_1164_; 
v_mantissa_1160_ = lean_ctor_get(v_n_1156_, 0);
lean_inc(v_mantissa_1160_);
v_exponent_1161_ = lean_ctor_get(v_n_1156_, 1);
lean_inc(v_exponent_1161_);
lean_dec_ref(v_n_1156_);
v_natZero_1162_ = lean_unsigned_to_nat(0u);
v_intZero_1163_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1164_ = lean_int_dec_lt(v_mantissa_1160_, v_intZero_1163_);
if (v_isNeg_1164_ == 0)
{
uint8_t v___x_1165_; 
v___x_1165_ = lean_nat_dec_eq(v_exponent_1161_, v_natZero_1162_);
lean_dec(v_exponent_1161_);
if (v___x_1165_ == 0)
{
lean_dec(v_mantissa_1160_);
lean_del_object(v___x_1158_);
lean_dec_ref(v___y_1147_);
lean_dec_ref(v_bs_1146_);
goto v___jp_1149_;
}
else
{
lean_object* v_levelMap_1166_; lean_object* v_a_1167_; lean_object* v___x_1168_; 
v_levelMap_1166_ = lean_ctor_get(v___y_1147_, 2);
v_a_1167_ = lean_nat_abs(v_mantissa_1160_);
lean_dec(v_mantissa_1160_);
v___x_1168_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_levelMap_1166_, v_a_1167_);
if (lean_obj_tag(v___x_1168_) == 1)
{
lean_object* v_val_1169_; lean_object* v_bs_x27_1170_; size_t v___x_1171_; size_t v___x_1172_; lean_object* v___x_1173_; 
lean_dec(v_a_1167_);
lean_del_object(v___x_1158_);
v_val_1169_ = lean_ctor_get(v___x_1168_, 0);
lean_inc(v_val_1169_);
lean_dec_ref_known(v___x_1168_, 1);
v_bs_x27_1170_ = lean_array_uset(v_bs_1146_, v_i_1145_, v_natZero_1162_);
v___x_1171_ = ((size_t)1ULL);
v___x_1172_ = lean_usize_add(v_i_1145_, v___x_1171_);
v___x_1173_ = lean_array_uset(v_bs_x27_1170_, v_i_1145_, v_val_1169_);
v_i_1145_ = v___x_1172_;
v_bs_1146_ = v___x_1173_;
goto _start;
}
else
{
lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1179_; 
lean_dec(v___x_1168_);
lean_dec_ref(v___y_1147_);
lean_dec_ref(v_bs_1146_);
v___x_1175_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getLevel___closed__0));
v___x_1176_ = l_Nat_reprFast(v_a_1167_);
v___x_1177_ = lean_string_append(v___x_1175_, v___x_1176_);
lean_dec_ref(v___x_1176_);
if (v_isShared_1159_ == 0)
{
lean_ctor_set_tag(v___x_1158_, 18);
lean_ctor_set(v___x_1158_, 0, v___x_1177_);
v___x_1179_ = v___x_1158_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1177_);
v___x_1179_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
return v___x_1180_;
}
}
}
}
else
{
lean_dec(v_exponent_1161_);
lean_dec(v_mantissa_1160_);
lean_del_object(v___x_1158_);
lean_dec_ref(v___y_1147_);
lean_dec_ref(v_bs_1146_);
goto v___jp_1149_;
}
}
}
else
{
lean_dec(v_v_1155_);
lean_dec_ref(v___y_1147_);
lean_dec_ref(v_bs_1146_);
goto v___jp_1149_;
}
}
v___jp_1149_:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__1));
v___x_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
return v___x_1151_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___boxed(lean_object* v_sz_1183_, lean_object* v_i_1184_, lean_object* v_bs_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
size_t v_sz_boxed_1188_; size_t v_i_boxed_1189_; lean_object* v_res_1190_; 
v_sz_boxed_1188_ = lean_unbox_usize(v_sz_1183_);
lean_dec(v_sz_1183_);
v_i_boxed_1189_ = lean_unbox_usize(v_i_1184_);
lean_dec(v_i_1184_);
v_res_1190_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0(v_sz_boxed_1188_, v_i_boxed_1189_, v_bs_1185_, v___y_1186_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst(lean_object* v_json_1193_, lean_object* v_a_1194_){
_start:
{
if (lean_obj_tag(v_json_1193_) == 5)
{
lean_object* v_kvPairs_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v_kvPairs_1202_ = lean_ctor_get(v_json_1193_, 0);
v___x_1203_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_1204_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1202_, v___x_1203_);
if (lean_obj_tag(v___x_1204_) == 1)
{
lean_object* v_val_1205_; 
v_val_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc(v_val_1205_);
lean_dec_ref_known(v___x_1204_, 1);
if (lean_obj_tag(v_val_1205_) == 2)
{
lean_object* v_n_1206_; lean_object* v_mantissa_1207_; lean_object* v_exponent_1208_; lean_object* v_natZero_1209_; lean_object* v_intZero_1210_; uint8_t v_isNeg_1211_; 
v_n_1206_ = lean_ctor_get(v_val_1205_, 0);
lean_inc_ref(v_n_1206_);
lean_dec_ref_known(v_val_1205_, 1);
v_mantissa_1207_ = lean_ctor_get(v_n_1206_, 0);
lean_inc(v_mantissa_1207_);
v_exponent_1208_ = lean_ctor_get(v_n_1206_, 1);
lean_inc(v_exponent_1208_);
lean_dec_ref(v_n_1206_);
v_natZero_1209_ = lean_unsigned_to_nat(0u);
v_intZero_1210_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1211_ = lean_int_dec_lt(v_mantissa_1207_, v_intZero_1210_);
if (v_isNeg_1211_ == 0)
{
uint8_t v___x_1212_; 
v___x_1212_ = lean_nat_dec_eq(v_exponent_1208_, v_natZero_1209_);
lean_dec(v_exponent_1208_);
if (v___x_1212_ == 0)
{
lean_dec(v_mantissa_1207_);
lean_dec_ref(v_a_1194_);
goto v___jp_1196_;
}
else
{
lean_object* v___x_1213_; lean_object* v___x_1214_; 
v___x_1213_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__1));
v___x_1214_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1202_, v___x_1213_);
if (lean_obj_tag(v___x_1214_) == 1)
{
lean_object* v_val_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1267_; 
v_val_1215_ = lean_ctor_get(v___x_1214_, 0);
v_isSharedCheck_1267_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1267_ == 0)
{
v___x_1217_ = v___x_1214_;
v_isShared_1218_ = v_isSharedCheck_1267_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_val_1215_);
lean_dec(v___x_1214_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1267_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
if (lean_obj_tag(v_val_1215_) == 4)
{
lean_object* v_elems_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1266_; 
v_elems_1219_ = lean_ctor_get(v_val_1215_, 0);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_val_1215_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1221_ = v_val_1215_;
v_isShared_1222_ = v_isSharedCheck_1266_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_elems_1219_);
lean_dec(v_val_1215_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1266_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v_nameMap_1223_; lean_object* v_a_1224_; lean_object* v___x_1225_; 
v_nameMap_1223_ = lean_ctor_get(v_a_1194_, 1);
v_a_1224_ = lean_nat_abs(v_mantissa_1207_);
lean_dec(v_mantissa_1207_);
v___x_1225_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_1223_, v_a_1224_);
if (lean_obj_tag(v___x_1225_) == 1)
{
lean_object* v_val_1226_; size_t v_sz_1227_; size_t v___x_1228_; lean_object* v___x_1229_; 
lean_dec(v_a_1224_);
lean_del_object(v___x_1221_);
lean_del_object(v___x_1217_);
v_val_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc(v_val_1226_);
lean_dec_ref_known(v___x_1225_, 1);
v_sz_1227_ = lean_array_size(v_elems_1219_);
v___x_1228_ = ((size_t)0ULL);
v___x_1229_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0(v_sz_1227_, v___x_1228_, v_elems_1219_, v_a_1194_);
if (lean_obj_tag(v___x_1229_) == 0)
{
lean_object* v_a_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1248_; 
v_a_1230_ = lean_ctor_get(v___x_1229_, 0);
v_isSharedCheck_1248_ = !lean_is_exclusive(v___x_1229_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_1232_ = v___x_1229_;
v_isShared_1233_ = v_isSharedCheck_1248_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_a_1230_);
lean_dec(v___x_1229_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1248_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v_fst_1234_; lean_object* v_snd_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1247_; 
v_fst_1234_ = lean_ctor_get(v_a_1230_, 0);
v_snd_1235_ = lean_ctor_get(v_a_1230_, 1);
v_isSharedCheck_1247_ = !lean_is_exclusive(v_a_1230_);
if (v_isSharedCheck_1247_ == 0)
{
v___x_1237_ = v_a_1230_;
v_isShared_1238_ = v_isSharedCheck_1247_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_snd_1235_);
lean_inc(v_fst_1234_);
lean_dec(v_a_1230_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1247_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1242_; 
v___x_1239_ = lean_array_to_list(v_fst_1234_);
v___x_1240_ = l_Lean_Expr_const___override(v_val_1226_, v___x_1239_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 0, v___x_1240_);
v___x_1242_ = v___x_1237_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v___x_1240_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v_snd_1235_);
v___x_1242_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
lean_object* v___x_1244_; 
if (v_isShared_1233_ == 0)
{
lean_ctor_set(v___x_1232_, 0, v___x_1242_);
v___x_1244_ = v___x_1232_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v___x_1242_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
return v___x_1244_;
}
}
}
}
}
else
{
lean_object* v_a_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1256_; 
lean_dec(v_val_1226_);
v_a_1249_ = lean_ctor_get(v___x_1229_, 0);
v_isSharedCheck_1256_ = !lean_is_exclusive(v___x_1229_);
if (v_isSharedCheck_1256_ == 0)
{
v___x_1251_ = v___x_1229_;
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_a_1249_);
lean_dec(v___x_1229_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v___x_1254_; 
if (v_isShared_1252_ == 0)
{
v___x_1254_ = v___x_1251_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_a_1249_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
}
}
else
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1261_; 
lean_dec(v___x_1225_);
lean_dec_ref(v_elems_1219_);
lean_dec_ref(v_a_1194_);
v___x_1257_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_1258_ = l_Nat_reprFast(v_a_1224_);
v___x_1259_ = lean_string_append(v___x_1257_, v___x_1258_);
lean_dec_ref(v___x_1258_);
if (v_isShared_1222_ == 0)
{
lean_ctor_set_tag(v___x_1221_, 18);
lean_ctor_set(v___x_1221_, 0, v___x_1259_);
v___x_1261_ = v___x_1221_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1259_);
v___x_1261_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
lean_object* v___x_1263_; 
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 0, v___x_1261_);
v___x_1263_ = v___x_1217_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v___x_1261_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
}
}
else
{
lean_del_object(v___x_1217_);
lean_dec(v_val_1215_);
lean_dec(v_mantissa_1207_);
lean_dec_ref(v_a_1194_);
goto v___jp_1199_;
}
}
}
else
{
lean_dec(v___x_1214_);
lean_dec(v_mantissa_1207_);
lean_dec_ref(v_a_1194_);
goto v___jp_1199_;
}
}
}
else
{
lean_dec(v_exponent_1208_);
lean_dec(v_mantissa_1207_);
lean_dec_ref(v_a_1194_);
goto v___jp_1196_;
}
}
else
{
lean_dec(v_val_1205_);
lean_dec_ref(v_a_1194_);
goto v___jp_1196_;
}
}
else
{
lean_dec(v___x_1204_);
lean_dec_ref(v_a_1194_);
goto v___jp_1196_;
}
}
else
{
lean_object* v___x_1268_; lean_object* v___x_1269_; 
lean_dec_ref(v_a_1194_);
v___x_1268_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__1));
v___x_1269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1268_);
return v___x_1269_;
}
v___jp_1196_:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__1));
v___x_1198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1197_);
return v___x_1198_;
}
v___jp_1199_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst_spec__0___closed__1));
v___x_1201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1200_);
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___boxed(lean_object* v_json_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_){
_start:
{
lean_object* v_res_1273_; 
v_res_1273_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst(v_json_1270_, v_a_1271_);
lean_dec(v_json_1270_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp(lean_object* v_json_1279_, lean_object* v_a_1280_){
_start:
{
if (lean_obj_tag(v_json_1279_) == 5)
{
lean_object* v_kvPairs_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v_kvPairs_1288_ = lean_ctor_get(v_json_1279_, 0);
v___x_1289_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__2));
v___x_1290_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1288_, v___x_1289_);
if (lean_obj_tag(v___x_1290_) == 1)
{
lean_object* v_val_1291_; 
v_val_1291_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_val_1291_);
lean_dec_ref_known(v___x_1290_, 1);
if (lean_obj_tag(v_val_1291_) == 2)
{
lean_object* v_n_1292_; lean_object* v_mantissa_1293_; lean_object* v_exponent_1294_; lean_object* v_natZero_1295_; lean_object* v_intZero_1296_; uint8_t v_isNeg_1297_; 
v_n_1292_ = lean_ctor_get(v_val_1291_, 0);
lean_inc_ref(v_n_1292_);
lean_dec_ref_known(v_val_1291_, 1);
v_mantissa_1293_ = lean_ctor_get(v_n_1292_, 0);
lean_inc(v_mantissa_1293_);
v_exponent_1294_ = lean_ctor_get(v_n_1292_, 1);
lean_inc(v_exponent_1294_);
lean_dec_ref(v_n_1292_);
v_natZero_1295_ = lean_unsigned_to_nat(0u);
v_intZero_1296_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1297_ = lean_int_dec_lt(v_mantissa_1293_, v_intZero_1296_);
if (v_isNeg_1297_ == 0)
{
uint8_t v___x_1298_; 
v___x_1298_ = lean_nat_dec_eq(v_exponent_1294_, v_natZero_1295_);
lean_dec(v_exponent_1294_);
if (v___x_1298_ == 0)
{
lean_dec(v_mantissa_1293_);
lean_dec_ref(v_a_1280_);
goto v___jp_1282_;
}
else
{
lean_object* v___x_1299_; lean_object* v___x_1300_; 
v___x_1299_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__3));
v___x_1300_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1288_, v___x_1299_);
if (lean_obj_tag(v___x_1300_) == 1)
{
lean_object* v_val_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1358_; 
v_val_1301_ = lean_ctor_get(v___x_1300_, 0);
v_isSharedCheck_1358_ = !lean_is_exclusive(v___x_1300_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1303_ = v___x_1300_;
v_isShared_1304_ = v_isSharedCheck_1358_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_val_1301_);
lean_dec(v___x_1300_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1358_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
if (lean_obj_tag(v_val_1301_) == 2)
{
lean_object* v_n_1305_; lean_object* v___x_1307_; uint8_t v_isShared_1308_; uint8_t v_isSharedCheck_1357_; 
v_n_1305_ = lean_ctor_get(v_val_1301_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_val_1301_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1307_ = v_val_1301_;
v_isShared_1308_ = v_isSharedCheck_1357_;
goto v_resetjp_1306_;
}
else
{
lean_inc(v_n_1305_);
lean_dec(v_val_1301_);
v___x_1307_ = lean_box(0);
v_isShared_1308_ = v_isSharedCheck_1357_;
goto v_resetjp_1306_;
}
v_resetjp_1306_:
{
lean_object* v_mantissa_1309_; lean_object* v_exponent_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1356_; 
v_mantissa_1309_ = lean_ctor_get(v_n_1305_, 0);
v_exponent_1310_ = lean_ctor_get(v_n_1305_, 1);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_n_1305_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1312_ = v_n_1305_;
v_isShared_1313_ = v_isSharedCheck_1356_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_exponent_1310_);
lean_inc(v_mantissa_1309_);
lean_dec(v_n_1305_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1356_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
uint8_t v_isNeg_1314_; 
v_isNeg_1314_ = lean_int_dec_lt(v_mantissa_1309_, v_intZero_1296_);
if (v_isNeg_1314_ == 0)
{
uint8_t v___x_1315_; 
v___x_1315_ = lean_nat_dec_eq(v_exponent_1310_, v_natZero_1295_);
lean_dec(v_exponent_1310_);
if (v___x_1315_ == 0)
{
lean_del_object(v___x_1312_);
lean_dec(v_mantissa_1309_);
lean_del_object(v___x_1307_);
lean_del_object(v___x_1303_);
lean_dec(v_mantissa_1293_);
lean_dec_ref(v_a_1280_);
goto v___jp_1285_;
}
else
{
lean_object* v_exprMap_1316_; lean_object* v_a_1317_; lean_object* v___x_1318_; 
v_exprMap_1316_ = lean_ctor_get(v_a_1280_, 3);
v_a_1317_ = lean_nat_abs(v_mantissa_1293_);
lean_dec(v_mantissa_1293_);
v___x_1318_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1316_, v_a_1317_);
if (lean_obj_tag(v___x_1318_) == 1)
{
lean_object* v_val_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1346_; 
lean_dec(v_a_1317_);
lean_del_object(v___x_1303_);
v_val_1319_ = lean_ctor_get(v___x_1318_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___x_1318_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1321_ = v___x_1318_;
v_isShared_1322_ = v_isSharedCheck_1346_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_val_1319_);
lean_dec(v___x_1318_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1346_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v_a_1323_; lean_object* v___x_1324_; 
v_a_1323_ = lean_nat_abs(v_mantissa_1309_);
lean_dec(v_mantissa_1309_);
v___x_1324_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1316_, v_a_1323_);
if (lean_obj_tag(v___x_1324_) == 1)
{
lean_object* v_val_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1336_; 
lean_dec(v_a_1323_);
lean_del_object(v___x_1321_);
lean_del_object(v___x_1307_);
v_val_1325_ = lean_ctor_get(v___x_1324_, 0);
v_isSharedCheck_1336_ = !lean_is_exclusive(v___x_1324_);
if (v_isSharedCheck_1336_ == 0)
{
v___x_1327_ = v___x_1324_;
v_isShared_1328_ = v_isSharedCheck_1336_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_val_1325_);
lean_dec(v___x_1324_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1336_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v___x_1329_; lean_object* v___x_1331_; 
v___x_1329_ = l_Lean_Expr_app___override(v_val_1319_, v_val_1325_);
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 1, v_a_1280_);
lean_ctor_set(v___x_1312_, 0, v___x_1329_);
v___x_1331_ = v___x_1312_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v___x_1329_);
lean_ctor_set(v_reuseFailAlloc_1335_, 1, v_a_1280_);
v___x_1331_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
lean_object* v___x_1333_; 
if (v_isShared_1328_ == 0)
{
lean_ctor_set_tag(v___x_1327_, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1331_);
v___x_1333_ = v___x_1327_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v___x_1331_);
v___x_1333_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
return v___x_1333_;
}
}
}
}
else
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1341_; 
lean_dec(v___x_1324_);
lean_dec(v_val_1319_);
lean_del_object(v___x_1312_);
lean_dec_ref(v_a_1280_);
v___x_1337_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1338_ = l_Nat_reprFast(v_a_1323_);
v___x_1339_ = lean_string_append(v___x_1337_, v___x_1338_);
lean_dec_ref(v___x_1338_);
if (v_isShared_1322_ == 0)
{
lean_ctor_set_tag(v___x_1321_, 18);
lean_ctor_set(v___x_1321_, 0, v___x_1339_);
v___x_1341_ = v___x_1321_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1339_);
v___x_1341_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1343_; 
if (v_isShared_1308_ == 0)
{
lean_ctor_set_tag(v___x_1307_, 1);
lean_ctor_set(v___x_1307_, 0, v___x_1341_);
v___x_1343_ = v___x_1307_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
return v___x_1343_;
}
}
}
}
}
else
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1351_; 
lean_dec(v___x_1318_);
lean_del_object(v___x_1312_);
lean_dec(v_mantissa_1309_);
lean_dec_ref(v_a_1280_);
v___x_1347_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1348_ = l_Nat_reprFast(v_a_1317_);
v___x_1349_ = lean_string_append(v___x_1347_, v___x_1348_);
lean_dec_ref(v___x_1348_);
if (v_isShared_1308_ == 0)
{
lean_ctor_set_tag(v___x_1307_, 18);
lean_ctor_set(v___x_1307_, 0, v___x_1349_);
v___x_1351_ = v___x_1307_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1349_);
v___x_1351_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
lean_object* v___x_1353_; 
if (v_isShared_1304_ == 0)
{
lean_ctor_set(v___x_1303_, 0, v___x_1351_);
v___x_1353_ = v___x_1303_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
}
}
else
{
lean_del_object(v___x_1312_);
lean_dec(v_exponent_1310_);
lean_dec(v_mantissa_1309_);
lean_del_object(v___x_1307_);
lean_del_object(v___x_1303_);
lean_dec(v_mantissa_1293_);
lean_dec_ref(v_a_1280_);
goto v___jp_1285_;
}
}
}
}
else
{
lean_del_object(v___x_1303_);
lean_dec(v_val_1301_);
lean_dec(v_mantissa_1293_);
lean_dec_ref(v_a_1280_);
goto v___jp_1285_;
}
}
}
else
{
lean_dec(v___x_1300_);
lean_dec(v_mantissa_1293_);
lean_dec_ref(v_a_1280_);
goto v___jp_1285_;
}
}
}
else
{
lean_dec(v_exponent_1294_);
lean_dec(v_mantissa_1293_);
lean_dec_ref(v_a_1280_);
goto v___jp_1282_;
}
}
else
{
lean_dec(v_val_1291_);
lean_dec_ref(v_a_1280_);
goto v___jp_1282_;
}
}
else
{
lean_dec(v___x_1290_);
lean_dec_ref(v_a_1280_);
goto v___jp_1282_;
}
}
else
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
lean_dec_ref(v_a_1280_);
v___x_1359_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__1));
v___x_1360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1359_);
return v___x_1360_;
}
v___jp_1282_:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__1));
v___x_1284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
return v___x_1284_;
}
v___jp_1285_:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___closed__1));
v___x_1287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp___boxed(lean_object* v_json_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp(v_json_1361_, v_a_1362_);
lean_dec(v_json_1361_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo(lean_object* v_info_1370_, lean_object* v_a_1371_){
_start:
{
lean_object* v___x_1373_; uint8_t v___x_1374_; 
v___x_1373_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__0));
v___x_1374_ = lean_string_dec_eq(v_info_1370_, v___x_1373_);
if (v___x_1374_ == 0)
{
lean_object* v___x_1375_; uint8_t v___x_1376_; 
v___x_1375_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__1));
v___x_1376_ = lean_string_dec_eq(v_info_1370_, v___x_1375_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; uint8_t v___x_1378_; 
v___x_1377_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__2));
v___x_1378_ = lean_string_dec_eq(v_info_1370_, v___x_1377_);
if (v___x_1378_ == 0)
{
lean_object* v___x_1379_; uint8_t v___x_1380_; 
v___x_1379_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__3));
v___x_1380_ = lean_string_dec_eq(v_info_1370_, v___x_1379_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec_ref(v_a_1371_);
v___x_1381_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___closed__4));
v___x_1382_ = lean_string_append(v___x_1381_, v_info_1370_);
v___x_1383_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1382_);
v___x_1384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1383_);
return v___x_1384_;
}
else
{
uint8_t v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1385_ = 3;
v___x_1386_ = lean_box(v___x_1385_);
v___x_1387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1386_);
lean_ctor_set(v___x_1387_, 1, v_a_1371_);
v___x_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
return v___x_1388_;
}
}
else
{
uint8_t v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1389_ = 2;
v___x_1390_ = lean_box(v___x_1389_);
v___x_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1390_);
lean_ctor_set(v___x_1391_, 1, v_a_1371_);
v___x_1392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1391_);
return v___x_1392_;
}
}
else
{
uint8_t v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; 
v___x_1393_ = 1;
v___x_1394_ = lean_box(v___x_1393_);
v___x_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
lean_ctor_set(v___x_1395_, 1, v_a_1371_);
v___x_1396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1395_);
return v___x_1396_;
}
}
else
{
uint8_t v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1397_ = 0;
v___x_1398_ = lean_box(v___x_1397_);
v___x_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1398_);
lean_ctor_set(v___x_1399_, 1, v_a_1371_);
v___x_1400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
return v___x_1400_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo___boxed(lean_object* v_info_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_){
_start:
{
lean_object* v_res_1404_; 
v_res_1404_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo(v_info_1401_, v_a_1402_);
lean_dec_ref(v_info_1401_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam(lean_object* v_json_1411_, lean_object* v_a_1412_){
_start:
{
if (lean_obj_tag(v_json_1411_) == 5)
{
lean_object* v_kvPairs_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v_kvPairs_1426_ = lean_ctor_get(v_json_1411_, 0);
v___x_1427_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_1428_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1426_, v___x_1427_);
if (lean_obj_tag(v___x_1428_) == 1)
{
lean_object* v_val_1429_; 
v_val_1429_ = lean_ctor_get(v___x_1428_, 0);
lean_inc(v_val_1429_);
lean_dec_ref_known(v___x_1428_, 1);
if (lean_obj_tag(v_val_1429_) == 2)
{
lean_object* v_n_1430_; lean_object* v_mantissa_1431_; lean_object* v_exponent_1432_; lean_object* v_natZero_1433_; lean_object* v_intZero_1434_; uint8_t v_isNeg_1435_; 
v_n_1430_ = lean_ctor_get(v_val_1429_, 0);
lean_inc_ref(v_n_1430_);
lean_dec_ref_known(v_val_1429_, 1);
v_mantissa_1431_ = lean_ctor_get(v_n_1430_, 0);
lean_inc(v_mantissa_1431_);
v_exponent_1432_ = lean_ctor_get(v_n_1430_, 1);
lean_inc(v_exponent_1432_);
lean_dec_ref(v_n_1430_);
v_natZero_1433_ = lean_unsigned_to_nat(0u);
v_intZero_1434_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1435_ = lean_int_dec_lt(v_mantissa_1431_, v_intZero_1434_);
if (v_isNeg_1435_ == 0)
{
uint8_t v___x_1436_; 
v___x_1436_ = lean_nat_dec_eq(v_exponent_1432_, v_natZero_1433_);
lean_dec(v_exponent_1432_);
if (v___x_1436_ == 0)
{
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1414_;
}
else
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_1438_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1426_, v___x_1437_);
if (lean_obj_tag(v___x_1438_) == 1)
{
lean_object* v_val_1439_; 
v_val_1439_ = lean_ctor_get(v___x_1438_, 0);
lean_inc(v_val_1439_);
lean_dec_ref_known(v___x_1438_, 1);
if (lean_obj_tag(v_val_1439_) == 2)
{
lean_object* v_n_1440_; lean_object* v_mantissa_1441_; lean_object* v_exponent_1442_; uint8_t v_isNeg_1443_; 
v_n_1440_ = lean_ctor_get(v_val_1439_, 0);
lean_inc_ref(v_n_1440_);
lean_dec_ref_known(v_val_1439_, 1);
v_mantissa_1441_ = lean_ctor_get(v_n_1440_, 0);
lean_inc(v_mantissa_1441_);
v_exponent_1442_ = lean_ctor_get(v_n_1440_, 1);
lean_inc(v_exponent_1442_);
lean_dec_ref(v_n_1440_);
v_isNeg_1443_ = lean_int_dec_lt(v_mantissa_1441_, v_intZero_1434_);
if (v_isNeg_1443_ == 0)
{
uint8_t v___x_1444_; 
v___x_1444_ = lean_nat_dec_eq(v_exponent_1442_, v_natZero_1433_);
lean_dec(v_exponent_1442_);
if (v___x_1444_ == 0)
{
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1417_;
}
else
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1445_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__3));
v___x_1446_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1426_, v___x_1445_);
if (lean_obj_tag(v___x_1446_) == 1)
{
lean_object* v_val_1447_; 
v_val_1447_ = lean_ctor_get(v___x_1446_, 0);
lean_inc(v_val_1447_);
lean_dec_ref_known(v___x_1446_, 1);
if (lean_obj_tag(v_val_1447_) == 2)
{
lean_object* v_n_1448_; lean_object* v_mantissa_1449_; lean_object* v_exponent_1450_; uint8_t v_isNeg_1451_; 
v_n_1448_ = lean_ctor_get(v_val_1447_, 0);
lean_inc_ref(v_n_1448_);
lean_dec_ref_known(v_val_1447_, 1);
v_mantissa_1449_ = lean_ctor_get(v_n_1448_, 0);
lean_inc(v_mantissa_1449_);
v_exponent_1450_ = lean_ctor_get(v_n_1448_, 1);
lean_inc(v_exponent_1450_);
lean_dec_ref(v_n_1448_);
v_isNeg_1451_ = lean_int_dec_lt(v_mantissa_1449_, v_intZero_1434_);
if (v_isNeg_1451_ == 0)
{
uint8_t v___x_1452_; 
v___x_1452_ = lean_nat_dec_eq(v_exponent_1450_, v_natZero_1433_);
lean_dec(v_exponent_1450_);
if (v___x_1452_ == 0)
{
lean_dec(v_mantissa_1449_);
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1420_;
}
else
{
lean_object* v___x_1453_; lean_object* v___x_1454_; 
v___x_1453_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__4));
v___x_1454_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1426_, v___x_1453_);
if (lean_obj_tag(v___x_1454_) == 1)
{
lean_object* v_val_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1538_; 
v_val_1455_ = lean_ctor_get(v___x_1454_, 0);
v_isSharedCheck_1538_ = !lean_is_exclusive(v___x_1454_);
if (v_isSharedCheck_1538_ == 0)
{
v___x_1457_ = v___x_1454_;
v_isShared_1458_ = v_isSharedCheck_1538_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_val_1455_);
lean_dec(v___x_1454_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1538_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
if (lean_obj_tag(v_val_1455_) == 3)
{
lean_object* v_s_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1537_; 
v_s_1459_ = lean_ctor_get(v_val_1455_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v_val_1455_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1461_ = v_val_1455_;
v_isShared_1462_ = v_isSharedCheck_1537_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_s_1459_);
lean_dec(v_val_1455_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1537_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v_nameMap_1463_; lean_object* v_exprMap_1464_; lean_object* v_a_1465_; lean_object* v___x_1466_; 
v_nameMap_1463_ = lean_ctor_get(v_a_1412_, 1);
v_exprMap_1464_ = lean_ctor_get(v_a_1412_, 3);
v_a_1465_ = lean_nat_abs(v_mantissa_1431_);
lean_dec(v_mantissa_1431_);
v___x_1466_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_1463_, v_a_1465_);
if (lean_obj_tag(v___x_1466_) == 1)
{
lean_object* v_val_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1527_; 
lean_dec(v_a_1465_);
lean_del_object(v___x_1457_);
v_val_1467_ = lean_ctor_get(v___x_1466_, 0);
v_isSharedCheck_1527_ = !lean_is_exclusive(v___x_1466_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1469_ = v___x_1466_;
v_isShared_1470_ = v_isSharedCheck_1527_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_val_1467_);
lean_dec(v___x_1466_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1527_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v_a_1471_; lean_object* v___x_1472_; 
v_a_1471_ = lean_nat_abs(v_mantissa_1441_);
lean_dec(v_mantissa_1441_);
v___x_1472_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1464_, v_a_1471_);
if (lean_obj_tag(v___x_1472_) == 1)
{
lean_object* v_val_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1517_; 
lean_dec(v_a_1471_);
lean_del_object(v___x_1461_);
v_val_1473_ = lean_ctor_get(v___x_1472_, 0);
v_isSharedCheck_1517_ = !lean_is_exclusive(v___x_1472_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1475_ = v___x_1472_;
v_isShared_1476_ = v_isSharedCheck_1517_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_val_1473_);
lean_dec(v___x_1472_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1517_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v_a_1477_; lean_object* v___x_1478_; 
v_a_1477_ = lean_nat_abs(v_mantissa_1449_);
lean_dec(v_mantissa_1449_);
v___x_1478_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1464_, v_a_1477_);
if (lean_obj_tag(v___x_1478_) == 1)
{
lean_object* v_val_1479_; lean_object* v___x_1480_; 
lean_dec(v_a_1477_);
lean_del_object(v___x_1475_);
lean_del_object(v___x_1469_);
v_val_1479_ = lean_ctor_get(v___x_1478_, 0);
lean_inc(v_val_1479_);
lean_dec_ref_known(v___x_1478_, 1);
v___x_1480_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo(v_s_1459_, v_a_1412_);
lean_dec_ref(v_s_1459_);
if (lean_obj_tag(v___x_1480_) == 0)
{
lean_object* v_a_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1499_; 
v_a_1481_ = lean_ctor_get(v___x_1480_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1480_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1483_ = v___x_1480_;
v_isShared_1484_ = v_isSharedCheck_1499_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_a_1481_);
lean_dec(v___x_1480_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1499_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v_fst_1485_; lean_object* v_snd_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1498_; 
v_fst_1485_ = lean_ctor_get(v_a_1481_, 0);
v_snd_1486_ = lean_ctor_get(v_a_1481_, 1);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_a_1481_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1488_ = v_a_1481_;
v_isShared_1489_ = v_isSharedCheck_1498_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_snd_1486_);
lean_inc(v_fst_1485_);
lean_dec(v_a_1481_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1498_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
uint8_t v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1493_; 
v___x_1490_ = lean_unbox(v_fst_1485_);
lean_dec(v_fst_1485_);
v___x_1491_ = l_Lean_Expr_lam___override(v_val_1467_, v_val_1473_, v_val_1479_, v___x_1490_);
if (v_isShared_1489_ == 0)
{
lean_ctor_set(v___x_1488_, 0, v___x_1491_);
v___x_1493_ = v___x_1488_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1491_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_snd_1486_);
v___x_1493_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
lean_object* v___x_1495_; 
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 0, v___x_1493_);
v___x_1495_ = v___x_1483_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1493_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
}
else
{
lean_object* v_a_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1507_; 
lean_dec(v_val_1479_);
lean_dec(v_val_1473_);
lean_dec(v_val_1467_);
v_a_1500_ = lean_ctor_get(v___x_1480_, 0);
v_isSharedCheck_1507_ = !lean_is_exclusive(v___x_1480_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1502_ = v___x_1480_;
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_a_1500_);
lean_dec(v___x_1480_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1505_; 
if (v_isShared_1503_ == 0)
{
v___x_1505_ = v___x_1502_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v_a_1500_);
v___x_1505_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
return v___x_1505_;
}
}
}
}
else
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1512_; 
lean_dec(v___x_1478_);
lean_dec(v_val_1473_);
lean_dec(v_val_1467_);
lean_dec_ref(v_s_1459_);
lean_dec_ref(v_a_1412_);
v___x_1508_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1509_ = l_Nat_reprFast(v_a_1477_);
v___x_1510_ = lean_string_append(v___x_1508_, v___x_1509_);
lean_dec_ref(v___x_1509_);
if (v_isShared_1476_ == 0)
{
lean_ctor_set_tag(v___x_1475_, 18);
lean_ctor_set(v___x_1475_, 0, v___x_1510_);
v___x_1512_ = v___x_1475_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1510_);
v___x_1512_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
lean_object* v___x_1514_; 
if (v_isShared_1470_ == 0)
{
lean_ctor_set(v___x_1469_, 0, v___x_1512_);
v___x_1514_ = v___x_1469_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1512_);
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
else
{
lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1522_; 
lean_dec(v___x_1472_);
lean_dec(v_val_1467_);
lean_dec_ref(v_s_1459_);
lean_dec(v_mantissa_1449_);
lean_dec_ref(v_a_1412_);
v___x_1518_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1519_ = l_Nat_reprFast(v_a_1471_);
v___x_1520_ = lean_string_append(v___x_1518_, v___x_1519_);
lean_dec_ref(v___x_1519_);
if (v_isShared_1470_ == 0)
{
lean_ctor_set_tag(v___x_1469_, 18);
lean_ctor_set(v___x_1469_, 0, v___x_1520_);
v___x_1522_ = v___x_1469_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v___x_1520_);
v___x_1522_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
lean_object* v___x_1524_; 
if (v_isShared_1462_ == 0)
{
lean_ctor_set_tag(v___x_1461_, 1);
lean_ctor_set(v___x_1461_, 0, v___x_1522_);
v___x_1524_ = v___x_1461_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v___x_1522_);
v___x_1524_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
return v___x_1524_;
}
}
}
}
}
else
{
lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1532_; 
lean_dec(v___x_1466_);
lean_dec_ref(v_s_1459_);
lean_dec(v_mantissa_1449_);
lean_dec(v_mantissa_1441_);
lean_dec_ref(v_a_1412_);
v___x_1528_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_1529_ = l_Nat_reprFast(v_a_1465_);
v___x_1530_ = lean_string_append(v___x_1528_, v___x_1529_);
lean_dec_ref(v___x_1529_);
if (v_isShared_1462_ == 0)
{
lean_ctor_set_tag(v___x_1461_, 18);
lean_ctor_set(v___x_1461_, 0, v___x_1530_);
v___x_1532_ = v___x_1461_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v___x_1530_);
v___x_1532_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
lean_object* v___x_1534_; 
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 0, v___x_1532_);
v___x_1534_ = v___x_1457_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v___x_1532_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
}
}
}
else
{
lean_del_object(v___x_1457_);
lean_dec(v_val_1455_);
lean_dec(v_mantissa_1449_);
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1423_;
}
}
}
else
{
lean_dec(v___x_1454_);
lean_dec(v_mantissa_1449_);
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1423_;
}
}
}
else
{
lean_dec(v_exponent_1450_);
lean_dec(v_mantissa_1449_);
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1420_;
}
}
else
{
lean_dec(v_val_1447_);
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1420_;
}
}
else
{
lean_dec(v___x_1446_);
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1420_;
}
}
}
else
{
lean_dec(v_exponent_1442_);
lean_dec(v_mantissa_1441_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1417_;
}
}
else
{
lean_dec(v_val_1439_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1417_;
}
}
else
{
lean_dec(v___x_1438_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1417_;
}
}
}
else
{
lean_dec(v_exponent_1432_);
lean_dec(v_mantissa_1431_);
lean_dec_ref(v_a_1412_);
goto v___jp_1414_;
}
}
else
{
lean_dec(v_val_1429_);
lean_dec_ref(v_a_1412_);
goto v___jp_1414_;
}
}
else
{
lean_dec(v___x_1428_);
lean_dec_ref(v_a_1412_);
goto v___jp_1414_;
}
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
lean_dec_ref(v_a_1412_);
v___x_1539_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1));
v___x_1540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1539_);
return v___x_1540_;
}
v___jp_1414_:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1));
v___x_1416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
return v___x_1416_;
}
v___jp_1417_:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1));
v___x_1419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1418_);
return v___x_1419_;
}
v___jp_1420_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1));
v___x_1422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1421_);
return v___x_1422_;
}
v___jp_1423_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1424_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__1));
v___x_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
return v___x_1425_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___boxed(lean_object* v_json_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_){
_start:
{
lean_object* v_res_1544_; 
v_res_1544_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam(v_json_1541_, v_a_1542_);
lean_dec(v_json_1541_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE(lean_object* v_json_1548_, lean_object* v_a_1549_){
_start:
{
if (lean_obj_tag(v_json_1548_) == 5)
{
lean_object* v_kvPairs_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v_kvPairs_1563_ = lean_ctor_get(v_json_1548_, 0);
v___x_1564_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_1565_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1563_, v___x_1564_);
if (lean_obj_tag(v___x_1565_) == 1)
{
lean_object* v_val_1566_; 
v_val_1566_ = lean_ctor_get(v___x_1565_, 0);
lean_inc(v_val_1566_);
lean_dec_ref_known(v___x_1565_, 1);
if (lean_obj_tag(v_val_1566_) == 2)
{
lean_object* v_n_1567_; lean_object* v_mantissa_1568_; lean_object* v_exponent_1569_; lean_object* v_natZero_1570_; lean_object* v_intZero_1571_; uint8_t v_isNeg_1572_; 
v_n_1567_ = lean_ctor_get(v_val_1566_, 0);
lean_inc_ref(v_n_1567_);
lean_dec_ref_known(v_val_1566_, 1);
v_mantissa_1568_ = lean_ctor_get(v_n_1567_, 0);
lean_inc(v_mantissa_1568_);
v_exponent_1569_ = lean_ctor_get(v_n_1567_, 1);
lean_inc(v_exponent_1569_);
lean_dec_ref(v_n_1567_);
v_natZero_1570_ = lean_unsigned_to_nat(0u);
v_intZero_1571_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1572_ = lean_int_dec_lt(v_mantissa_1568_, v_intZero_1571_);
if (v_isNeg_1572_ == 0)
{
uint8_t v___x_1573_; 
v___x_1573_ = lean_nat_dec_eq(v_exponent_1569_, v_natZero_1570_);
lean_dec(v_exponent_1569_);
if (v___x_1573_ == 0)
{
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1551_;
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_1575_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1563_, v___x_1574_);
if (lean_obj_tag(v___x_1575_) == 1)
{
lean_object* v_val_1576_; 
v_val_1576_ = lean_ctor_get(v___x_1575_, 0);
lean_inc(v_val_1576_);
lean_dec_ref_known(v___x_1575_, 1);
if (lean_obj_tag(v_val_1576_) == 2)
{
lean_object* v_n_1577_; lean_object* v_mantissa_1578_; lean_object* v_exponent_1579_; uint8_t v_isNeg_1580_; 
v_n_1577_ = lean_ctor_get(v_val_1576_, 0);
lean_inc_ref(v_n_1577_);
lean_dec_ref_known(v_val_1576_, 1);
v_mantissa_1578_ = lean_ctor_get(v_n_1577_, 0);
lean_inc(v_mantissa_1578_);
v_exponent_1579_ = lean_ctor_get(v_n_1577_, 1);
lean_inc(v_exponent_1579_);
lean_dec_ref(v_n_1577_);
v_isNeg_1580_ = lean_int_dec_lt(v_mantissa_1578_, v_intZero_1571_);
if (v_isNeg_1580_ == 0)
{
uint8_t v___x_1581_; 
v___x_1581_ = lean_nat_dec_eq(v_exponent_1579_, v_natZero_1570_);
lean_dec(v_exponent_1579_);
if (v___x_1581_ == 0)
{
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1554_;
}
else
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__3));
v___x_1583_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1563_, v___x_1582_);
if (lean_obj_tag(v___x_1583_) == 1)
{
lean_object* v_val_1584_; 
v_val_1584_ = lean_ctor_get(v___x_1583_, 0);
lean_inc(v_val_1584_);
lean_dec_ref_known(v___x_1583_, 1);
if (lean_obj_tag(v_val_1584_) == 2)
{
lean_object* v_n_1585_; lean_object* v_mantissa_1586_; lean_object* v_exponent_1587_; uint8_t v_isNeg_1588_; 
v_n_1585_ = lean_ctor_get(v_val_1584_, 0);
lean_inc_ref(v_n_1585_);
lean_dec_ref_known(v_val_1584_, 1);
v_mantissa_1586_ = lean_ctor_get(v_n_1585_, 0);
lean_inc(v_mantissa_1586_);
v_exponent_1587_ = lean_ctor_get(v_n_1585_, 1);
lean_inc(v_exponent_1587_);
lean_dec_ref(v_n_1585_);
v_isNeg_1588_ = lean_int_dec_lt(v_mantissa_1586_, v_intZero_1571_);
if (v_isNeg_1588_ == 0)
{
uint8_t v___x_1589_; 
v___x_1589_ = lean_nat_dec_eq(v_exponent_1587_, v_natZero_1570_);
lean_dec(v_exponent_1587_);
if (v___x_1589_ == 0)
{
lean_dec(v_mantissa_1586_);
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1557_;
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__4));
v___x_1591_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1563_, v___x_1590_);
if (lean_obj_tag(v___x_1591_) == 1)
{
lean_object* v_val_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1675_; 
v_val_1592_ = lean_ctor_get(v___x_1591_, 0);
v_isSharedCheck_1675_ = !lean_is_exclusive(v___x_1591_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1594_ = v___x_1591_;
v_isShared_1595_ = v_isSharedCheck_1675_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_val_1592_);
lean_dec(v___x_1591_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1675_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
if (lean_obj_tag(v_val_1592_) == 3)
{
lean_object* v_s_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1674_; 
v_s_1596_ = lean_ctor_get(v_val_1592_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v_val_1592_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1598_ = v_val_1592_;
v_isShared_1599_ = v_isSharedCheck_1674_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_s_1596_);
lean_dec(v_val_1592_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1674_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v_nameMap_1600_; lean_object* v_exprMap_1601_; lean_object* v_a_1602_; lean_object* v___x_1603_; 
v_nameMap_1600_ = lean_ctor_get(v_a_1549_, 1);
v_exprMap_1601_ = lean_ctor_get(v_a_1549_, 3);
v_a_1602_ = lean_nat_abs(v_mantissa_1568_);
lean_dec(v_mantissa_1568_);
v___x_1603_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_1600_, v_a_1602_);
if (lean_obj_tag(v___x_1603_) == 1)
{
lean_object* v_val_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1664_; 
lean_dec(v_a_1602_);
lean_del_object(v___x_1594_);
v_val_1604_ = lean_ctor_get(v___x_1603_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1603_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1606_ = v___x_1603_;
v_isShared_1607_ = v_isSharedCheck_1664_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_val_1604_);
lean_dec(v___x_1603_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1664_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v_a_1608_; lean_object* v___x_1609_; 
v_a_1608_ = lean_nat_abs(v_mantissa_1578_);
lean_dec(v_mantissa_1578_);
v___x_1609_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1601_, v_a_1608_);
if (lean_obj_tag(v___x_1609_) == 1)
{
lean_object* v_val_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1654_; 
lean_dec(v_a_1608_);
lean_del_object(v___x_1598_);
v_val_1610_ = lean_ctor_get(v___x_1609_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v___x_1609_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1612_ = v___x_1609_;
v_isShared_1613_ = v_isSharedCheck_1654_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_val_1610_);
lean_dec(v___x_1609_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1654_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v_a_1614_; lean_object* v___x_1615_; 
v_a_1614_ = lean_nat_abs(v_mantissa_1586_);
lean_dec(v_mantissa_1586_);
v___x_1615_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1601_, v_a_1614_);
if (lean_obj_tag(v___x_1615_) == 1)
{
lean_object* v_val_1616_; lean_object* v___x_1617_; 
lean_dec(v_a_1614_);
lean_del_object(v___x_1612_);
lean_del_object(v___x_1606_);
v_val_1616_ = lean_ctor_get(v___x_1615_, 0);
lean_inc(v_val_1616_);
lean_dec_ref_known(v___x_1615_, 1);
v___x_1617_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseBinderInfo(v_s_1596_, v_a_1549_);
lean_dec_ref(v_s_1596_);
if (lean_obj_tag(v___x_1617_) == 0)
{
lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1636_; 
v_a_1618_ = lean_ctor_get(v___x_1617_, 0);
v_isSharedCheck_1636_ = !lean_is_exclusive(v___x_1617_);
if (v_isSharedCheck_1636_ == 0)
{
v___x_1620_ = v___x_1617_;
v_isShared_1621_ = v_isSharedCheck_1636_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v___x_1617_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1636_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v_fst_1622_; lean_object* v_snd_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1635_; 
v_fst_1622_ = lean_ctor_get(v_a_1618_, 0);
v_snd_1623_ = lean_ctor_get(v_a_1618_, 1);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_a_1618_);
if (v_isSharedCheck_1635_ == 0)
{
v___x_1625_ = v_a_1618_;
v_isShared_1626_ = v_isSharedCheck_1635_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_snd_1623_);
lean_inc(v_fst_1622_);
lean_dec(v_a_1618_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1635_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
uint8_t v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1630_; 
v___x_1627_ = lean_unbox(v_fst_1622_);
lean_dec(v_fst_1622_);
v___x_1628_ = l_Lean_Expr_forallE___override(v_val_1604_, v_val_1610_, v_val_1616_, v___x_1627_);
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 0, v___x_1628_);
v___x_1630_ = v___x_1625_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v___x_1628_);
lean_ctor_set(v_reuseFailAlloc_1634_, 1, v_snd_1623_);
v___x_1630_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
lean_object* v___x_1632_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1630_);
v___x_1632_ = v___x_1620_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1630_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
}
}
else
{
lean_object* v_a_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1644_; 
lean_dec(v_val_1616_);
lean_dec(v_val_1610_);
lean_dec(v_val_1604_);
v_a_1637_ = lean_ctor_get(v___x_1617_, 0);
v_isSharedCheck_1644_ = !lean_is_exclusive(v___x_1617_);
if (v_isSharedCheck_1644_ == 0)
{
v___x_1639_ = v___x_1617_;
v_isShared_1640_ = v_isSharedCheck_1644_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_a_1637_);
lean_dec(v___x_1617_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1644_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v___x_1642_; 
if (v_isShared_1640_ == 0)
{
v___x_1642_ = v___x_1639_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v_a_1637_);
v___x_1642_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
return v___x_1642_;
}
}
}
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1649_; 
lean_dec(v___x_1615_);
lean_dec(v_val_1610_);
lean_dec(v_val_1604_);
lean_dec_ref(v_s_1596_);
lean_dec_ref(v_a_1549_);
v___x_1645_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1646_ = l_Nat_reprFast(v_a_1614_);
v___x_1647_ = lean_string_append(v___x_1645_, v___x_1646_);
lean_dec_ref(v___x_1646_);
if (v_isShared_1613_ == 0)
{
lean_ctor_set_tag(v___x_1612_, 18);
lean_ctor_set(v___x_1612_, 0, v___x_1647_);
v___x_1649_ = v___x_1612_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1647_);
v___x_1649_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v___x_1651_; 
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1649_);
v___x_1651_ = v___x_1606_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1649_);
v___x_1651_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
return v___x_1651_;
}
}
}
}
}
else
{
lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1659_; 
lean_dec(v___x_1609_);
lean_dec(v_val_1604_);
lean_dec_ref(v_s_1596_);
lean_dec(v_mantissa_1586_);
lean_dec_ref(v_a_1549_);
v___x_1655_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1656_ = l_Nat_reprFast(v_a_1608_);
v___x_1657_ = lean_string_append(v___x_1655_, v___x_1656_);
lean_dec_ref(v___x_1656_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set_tag(v___x_1606_, 18);
lean_ctor_set(v___x_1606_, 0, v___x_1657_);
v___x_1659_ = v___x_1606_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1657_);
v___x_1659_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v___x_1661_; 
if (v_isShared_1599_ == 0)
{
lean_ctor_set_tag(v___x_1598_, 1);
lean_ctor_set(v___x_1598_, 0, v___x_1659_);
v___x_1661_ = v___x_1598_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1659_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
}
}
else
{
lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1669_; 
lean_dec(v___x_1603_);
lean_dec_ref(v_s_1596_);
lean_dec(v_mantissa_1586_);
lean_dec(v_mantissa_1578_);
lean_dec_ref(v_a_1549_);
v___x_1665_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_1666_ = l_Nat_reprFast(v_a_1602_);
v___x_1667_ = lean_string_append(v___x_1665_, v___x_1666_);
lean_dec_ref(v___x_1666_);
if (v_isShared_1599_ == 0)
{
lean_ctor_set_tag(v___x_1598_, 18);
lean_ctor_set(v___x_1598_, 0, v___x_1667_);
v___x_1669_ = v___x_1598_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v___x_1667_);
v___x_1669_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1671_; 
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v___x_1669_);
v___x_1671_ = v___x_1594_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1669_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
return v___x_1671_;
}
}
}
}
}
else
{
lean_del_object(v___x_1594_);
lean_dec(v_val_1592_);
lean_dec(v_mantissa_1586_);
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1560_;
}
}
}
else
{
lean_dec(v___x_1591_);
lean_dec(v_mantissa_1586_);
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1560_;
}
}
}
else
{
lean_dec(v_exponent_1587_);
lean_dec(v_mantissa_1586_);
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1557_;
}
}
else
{
lean_dec(v_val_1584_);
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1557_;
}
}
else
{
lean_dec(v___x_1583_);
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1557_;
}
}
}
else
{
lean_dec(v_exponent_1579_);
lean_dec(v_mantissa_1578_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1554_;
}
}
else
{
lean_dec(v_val_1576_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1554_;
}
}
else
{
lean_dec(v___x_1575_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1554_;
}
}
}
else
{
lean_dec(v_exponent_1569_);
lean_dec(v_mantissa_1568_);
lean_dec_ref(v_a_1549_);
goto v___jp_1551_;
}
}
else
{
lean_dec(v_val_1566_);
lean_dec_ref(v_a_1549_);
goto v___jp_1551_;
}
}
else
{
lean_dec(v___x_1565_);
lean_dec_ref(v_a_1549_);
goto v___jp_1551_;
}
}
else
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
lean_dec_ref(v_a_1549_);
v___x_1676_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1));
v___x_1677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1676_);
return v___x_1677_;
}
v___jp_1551_:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1));
v___x_1553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
return v___x_1553_;
}
v___jp_1554_:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1));
v___x_1556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1555_);
return v___x_1556_;
}
v___jp_1557_:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1558_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1));
v___x_1559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1558_);
return v___x_1559_;
}
v___jp_1560_:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1561_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___closed__1));
v___x_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1561_);
return v___x_1562_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE___boxed(lean_object* v_json_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_){
_start:
{
lean_object* v_res_1681_; 
v_res_1681_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE(v_json_1678_, v_a_1679_);
lean_dec(v_json_1678_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE(lean_object* v_json_1687_, lean_object* v_a_1688_){
_start:
{
if (lean_obj_tag(v_json_1687_) == 5)
{
lean_object* v_kvPairs_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v_kvPairs_1705_ = lean_ctor_get(v_json_1687_, 0);
v___x_1706_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_1707_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1705_, v___x_1706_);
if (lean_obj_tag(v___x_1707_) == 1)
{
lean_object* v_val_1708_; 
v_val_1708_ = lean_ctor_get(v___x_1707_, 0);
lean_inc(v_val_1708_);
lean_dec_ref_known(v___x_1707_, 1);
if (lean_obj_tag(v_val_1708_) == 2)
{
lean_object* v_n_1709_; lean_object* v_mantissa_1710_; lean_object* v_exponent_1711_; lean_object* v_natZero_1712_; lean_object* v_intZero_1713_; uint8_t v_isNeg_1714_; 
v_n_1709_ = lean_ctor_get(v_val_1708_, 0);
lean_inc_ref(v_n_1709_);
lean_dec_ref_known(v_val_1708_, 1);
v_mantissa_1710_ = lean_ctor_get(v_n_1709_, 0);
lean_inc(v_mantissa_1710_);
v_exponent_1711_ = lean_ctor_get(v_n_1709_, 1);
lean_inc(v_exponent_1711_);
lean_dec_ref(v_n_1709_);
v_natZero_1712_ = lean_unsigned_to_nat(0u);
v_intZero_1713_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1714_ = lean_int_dec_lt(v_mantissa_1710_, v_intZero_1713_);
if (v_isNeg_1714_ == 0)
{
uint8_t v___x_1715_; 
v___x_1715_ = lean_nat_dec_eq(v_exponent_1711_, v_natZero_1712_);
lean_dec(v_exponent_1711_);
if (v___x_1715_ == 0)
{
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1690_;
}
else
{
lean_object* v___x_1716_; lean_object* v___x_1717_; 
v___x_1716_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_1717_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1705_, v___x_1716_);
if (lean_obj_tag(v___x_1717_) == 1)
{
lean_object* v_val_1718_; 
v_val_1718_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_val_1718_);
lean_dec_ref_known(v___x_1717_, 1);
if (lean_obj_tag(v_val_1718_) == 2)
{
lean_object* v_n_1719_; lean_object* v_mantissa_1720_; lean_object* v_exponent_1721_; uint8_t v_isNeg_1722_; 
v_n_1719_ = lean_ctor_get(v_val_1718_, 0);
lean_inc_ref(v_n_1719_);
lean_dec_ref_known(v_val_1718_, 1);
v_mantissa_1720_ = lean_ctor_get(v_n_1719_, 0);
lean_inc(v_mantissa_1720_);
v_exponent_1721_ = lean_ctor_get(v_n_1719_, 1);
lean_inc(v_exponent_1721_);
lean_dec_ref(v_n_1719_);
v_isNeg_1722_ = lean_int_dec_lt(v_mantissa_1720_, v_intZero_1713_);
if (v_isNeg_1722_ == 0)
{
uint8_t v___x_1723_; 
v___x_1723_ = lean_nat_dec_eq(v_exponent_1721_, v_natZero_1712_);
lean_dec(v_exponent_1721_);
if (v___x_1723_ == 0)
{
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1693_;
}
else
{
lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1724_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__2));
v___x_1725_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1705_, v___x_1724_);
if (lean_obj_tag(v___x_1725_) == 1)
{
lean_object* v_val_1726_; 
v_val_1726_ = lean_ctor_get(v___x_1725_, 0);
lean_inc(v_val_1726_);
lean_dec_ref_known(v___x_1725_, 1);
if (lean_obj_tag(v_val_1726_) == 2)
{
lean_object* v_n_1727_; lean_object* v_mantissa_1728_; lean_object* v_exponent_1729_; uint8_t v_isNeg_1730_; 
v_n_1727_ = lean_ctor_get(v_val_1726_, 0);
lean_inc_ref(v_n_1727_);
lean_dec_ref_known(v_val_1726_, 1);
v_mantissa_1728_ = lean_ctor_get(v_n_1727_, 0);
lean_inc(v_mantissa_1728_);
v_exponent_1729_ = lean_ctor_get(v_n_1727_, 1);
lean_inc(v_exponent_1729_);
lean_dec_ref(v_n_1727_);
v_isNeg_1730_ = lean_int_dec_lt(v_mantissa_1728_, v_intZero_1713_);
if (v_isNeg_1730_ == 0)
{
uint8_t v___x_1731_; 
v___x_1731_ = lean_nat_dec_eq(v_exponent_1729_, v_natZero_1712_);
lean_dec(v_exponent_1729_);
if (v___x_1731_ == 0)
{
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1696_;
}
else
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1732_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__3));
v___x_1733_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1705_, v___x_1732_);
if (lean_obj_tag(v___x_1733_) == 1)
{
lean_object* v_val_1734_; 
v_val_1734_ = lean_ctor_get(v___x_1733_, 0);
lean_inc(v_val_1734_);
lean_dec_ref_known(v___x_1733_, 1);
if (lean_obj_tag(v_val_1734_) == 2)
{
lean_object* v_n_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1828_; 
v_n_1735_ = lean_ctor_get(v_val_1734_, 0);
v_isSharedCheck_1828_ = !lean_is_exclusive(v_val_1734_);
if (v_isSharedCheck_1828_ == 0)
{
v___x_1737_ = v_val_1734_;
v_isShared_1738_ = v_isSharedCheck_1828_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_n_1735_);
lean_dec(v_val_1734_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1828_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v_mantissa_1739_; lean_object* v_exponent_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1827_; 
v_mantissa_1739_ = lean_ctor_get(v_n_1735_, 0);
v_exponent_1740_ = lean_ctor_get(v_n_1735_, 1);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_n_1735_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1742_ = v_n_1735_;
v_isShared_1743_ = v_isSharedCheck_1827_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_exponent_1740_);
lean_inc(v_mantissa_1739_);
lean_dec(v_n_1735_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1827_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
uint8_t v_isNeg_1744_; 
v_isNeg_1744_ = lean_int_dec_lt(v_mantissa_1739_, v_intZero_1713_);
if (v_isNeg_1744_ == 0)
{
uint8_t v___x_1745_; 
v___x_1745_ = lean_nat_dec_eq(v_exponent_1740_, v_natZero_1712_);
lean_dec(v_exponent_1740_);
if (v___x_1745_ == 0)
{
lean_del_object(v___x_1742_);
lean_dec(v_mantissa_1739_);
lean_del_object(v___x_1737_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1699_;
}
else
{
lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1746_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__3));
v___x_1747_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1705_, v___x_1746_);
if (lean_obj_tag(v___x_1747_) == 1)
{
lean_object* v_val_1748_; lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1826_; 
v_val_1748_ = lean_ctor_get(v___x_1747_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1747_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1750_ = v___x_1747_;
v_isShared_1751_ = v_isSharedCheck_1826_;
goto v_resetjp_1749_;
}
else
{
lean_inc(v_val_1748_);
lean_dec(v___x_1747_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1826_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
if (lean_obj_tag(v_val_1748_) == 1)
{
uint8_t v_b_1752_; lean_object* v_nameMap_1753_; lean_object* v_exprMap_1754_; lean_object* v_a_1755_; lean_object* v___x_1756_; 
v_b_1752_ = lean_ctor_get_uint8(v_val_1748_, 0);
lean_dec_ref_known(v_val_1748_, 0);
v_nameMap_1753_ = lean_ctor_get(v_a_1688_, 1);
v_exprMap_1754_ = lean_ctor_get(v_a_1688_, 3);
v_a_1755_ = lean_nat_abs(v_mantissa_1710_);
lean_dec(v_mantissa_1710_);
v___x_1756_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_1753_, v_a_1755_);
if (lean_obj_tag(v___x_1756_) == 1)
{
lean_object* v_val_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1816_; 
lean_dec(v_a_1755_);
lean_del_object(v___x_1737_);
v_val_1757_ = lean_ctor_get(v___x_1756_, 0);
v_isSharedCheck_1816_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1759_ = v___x_1756_;
v_isShared_1760_ = v_isSharedCheck_1816_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_val_1757_);
lean_dec(v___x_1756_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1816_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v_a_1761_; lean_object* v___x_1762_; 
v_a_1761_ = lean_nat_abs(v_mantissa_1720_);
lean_dec(v_mantissa_1720_);
v___x_1762_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1754_, v_a_1761_);
if (lean_obj_tag(v___x_1762_) == 1)
{
lean_object* v_val_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1806_; 
lean_dec(v_a_1761_);
lean_del_object(v___x_1750_);
v_val_1763_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1806_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1765_ = v___x_1762_;
v_isShared_1766_ = v_isSharedCheck_1806_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_val_1763_);
lean_dec(v___x_1762_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1806_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v_a_1767_; lean_object* v___x_1768_; 
v_a_1767_ = lean_nat_abs(v_mantissa_1728_);
lean_dec(v_mantissa_1728_);
v___x_1768_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1754_, v_a_1767_);
if (lean_obj_tag(v___x_1768_) == 1)
{
lean_object* v_val_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1796_; 
lean_dec(v_a_1767_);
lean_del_object(v___x_1759_);
v_val_1769_ = lean_ctor_get(v___x_1768_, 0);
v_isSharedCheck_1796_ = !lean_is_exclusive(v___x_1768_);
if (v_isSharedCheck_1796_ == 0)
{
v___x_1771_ = v___x_1768_;
v_isShared_1772_ = v_isSharedCheck_1796_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_val_1769_);
lean_dec(v___x_1768_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1796_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v_a_1773_; lean_object* v___x_1774_; 
v_a_1773_ = lean_nat_abs(v_mantissa_1739_);
lean_dec(v_mantissa_1739_);
v___x_1774_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1754_, v_a_1773_);
if (lean_obj_tag(v___x_1774_) == 1)
{
lean_object* v_val_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1786_; 
lean_dec(v_a_1773_);
lean_del_object(v___x_1771_);
lean_del_object(v___x_1765_);
v_val_1775_ = lean_ctor_get(v___x_1774_, 0);
v_isSharedCheck_1786_ = !lean_is_exclusive(v___x_1774_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1777_ = v___x_1774_;
v_isShared_1778_ = v_isSharedCheck_1786_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_val_1775_);
lean_dec(v___x_1774_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1786_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1779_ = l_Lean_Expr_letE___override(v_val_1757_, v_val_1763_, v_val_1769_, v_val_1775_, v_b_1752_);
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 1, v_a_1688_);
lean_ctor_set(v___x_1742_, 0, v___x_1779_);
v___x_1781_ = v___x_1742_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v___x_1779_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_a_1688_);
v___x_1781_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1783_; 
if (v_isShared_1778_ == 0)
{
lean_ctor_set_tag(v___x_1777_, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1781_);
v___x_1783_ = v___x_1777_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___x_1781_);
v___x_1783_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
return v___x_1783_;
}
}
}
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1791_; 
lean_dec(v___x_1774_);
lean_dec(v_val_1769_);
lean_dec(v_val_1763_);
lean_dec(v_val_1757_);
lean_del_object(v___x_1742_);
lean_dec_ref(v_a_1688_);
v___x_1787_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1788_ = l_Nat_reprFast(v_a_1773_);
v___x_1789_ = lean_string_append(v___x_1787_, v___x_1788_);
lean_dec_ref(v___x_1788_);
if (v_isShared_1772_ == 0)
{
lean_ctor_set_tag(v___x_1771_, 18);
lean_ctor_set(v___x_1771_, 0, v___x_1789_);
v___x_1791_ = v___x_1771_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v___x_1789_);
v___x_1791_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
lean_object* v___x_1793_; 
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 0, v___x_1791_);
v___x_1793_ = v___x_1765_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v___x_1791_);
v___x_1793_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
return v___x_1793_;
}
}
}
}
}
else
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1801_; 
lean_dec(v___x_1768_);
lean_dec(v_val_1763_);
lean_dec(v_val_1757_);
lean_del_object(v___x_1742_);
lean_dec(v_mantissa_1739_);
lean_dec_ref(v_a_1688_);
v___x_1797_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1798_ = l_Nat_reprFast(v_a_1767_);
v___x_1799_ = lean_string_append(v___x_1797_, v___x_1798_);
lean_dec_ref(v___x_1798_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set_tag(v___x_1765_, 18);
lean_ctor_set(v___x_1765_, 0, v___x_1799_);
v___x_1801_ = v___x_1765_;
goto v_reusejp_1800_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v___x_1799_);
v___x_1801_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1800_;
}
v_reusejp_1800_:
{
lean_object* v___x_1803_; 
if (v_isShared_1760_ == 0)
{
lean_ctor_set(v___x_1759_, 0, v___x_1801_);
v___x_1803_ = v___x_1759_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v___x_1801_);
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
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1811_; 
lean_dec(v___x_1762_);
lean_dec(v_val_1757_);
lean_del_object(v___x_1742_);
lean_dec(v_mantissa_1739_);
lean_dec(v_mantissa_1728_);
lean_dec_ref(v_a_1688_);
v___x_1807_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1808_ = l_Nat_reprFast(v_a_1761_);
v___x_1809_ = lean_string_append(v___x_1807_, v___x_1808_);
lean_dec_ref(v___x_1808_);
if (v_isShared_1760_ == 0)
{
lean_ctor_set_tag(v___x_1759_, 18);
lean_ctor_set(v___x_1759_, 0, v___x_1809_);
v___x_1811_ = v___x_1759_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v___x_1809_);
v___x_1811_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
lean_object* v___x_1813_; 
if (v_isShared_1751_ == 0)
{
lean_ctor_set(v___x_1750_, 0, v___x_1811_);
v___x_1813_ = v___x_1750_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1814_; 
v_reuseFailAlloc_1814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1814_, 0, v___x_1811_);
v___x_1813_ = v_reuseFailAlloc_1814_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
return v___x_1813_;
}
}
}
}
}
else
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1821_; 
lean_dec(v___x_1756_);
lean_del_object(v___x_1742_);
lean_dec(v_mantissa_1739_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec_ref(v_a_1688_);
v___x_1817_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_1818_ = l_Nat_reprFast(v_a_1755_);
v___x_1819_ = lean_string_append(v___x_1817_, v___x_1818_);
lean_dec_ref(v___x_1818_);
if (v_isShared_1751_ == 0)
{
lean_ctor_set_tag(v___x_1750_, 18);
lean_ctor_set(v___x_1750_, 0, v___x_1819_);
v___x_1821_ = v___x_1750_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1819_);
v___x_1821_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1820_;
}
v_reusejp_1820_:
{
lean_object* v___x_1823_; 
if (v_isShared_1738_ == 0)
{
lean_ctor_set_tag(v___x_1737_, 1);
lean_ctor_set(v___x_1737_, 0, v___x_1821_);
v___x_1823_ = v___x_1737_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1821_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
}
}
else
{
lean_del_object(v___x_1750_);
lean_dec(v_val_1748_);
lean_del_object(v___x_1742_);
lean_dec(v_mantissa_1739_);
lean_del_object(v___x_1737_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1702_;
}
}
}
else
{
lean_dec(v___x_1747_);
lean_del_object(v___x_1742_);
lean_dec(v_mantissa_1739_);
lean_del_object(v___x_1737_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1702_;
}
}
}
else
{
lean_del_object(v___x_1742_);
lean_dec(v_exponent_1740_);
lean_dec(v_mantissa_1739_);
lean_del_object(v___x_1737_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1699_;
}
}
}
}
else
{
lean_dec(v_val_1734_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1699_;
}
}
else
{
lean_dec(v___x_1733_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1699_;
}
}
}
else
{
lean_dec(v_exponent_1729_);
lean_dec(v_mantissa_1728_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1696_;
}
}
else
{
lean_dec(v_val_1726_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1696_;
}
}
else
{
lean_dec(v___x_1725_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1696_;
}
}
}
else
{
lean_dec(v_exponent_1721_);
lean_dec(v_mantissa_1720_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1693_;
}
}
else
{
lean_dec(v_val_1718_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1693_;
}
}
else
{
lean_dec(v___x_1717_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1693_;
}
}
}
else
{
lean_dec(v_exponent_1711_);
lean_dec(v_mantissa_1710_);
lean_dec_ref(v_a_1688_);
goto v___jp_1690_;
}
}
else
{
lean_dec(v_val_1708_);
lean_dec_ref(v_a_1688_);
goto v___jp_1690_;
}
}
else
{
lean_dec(v___x_1707_);
lean_dec_ref(v_a_1688_);
goto v___jp_1690_;
}
}
else
{
lean_object* v___x_1829_; lean_object* v___x_1830_; 
lean_dec_ref(v_a_1688_);
v___x_1829_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1));
v___x_1830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1829_);
return v___x_1830_;
}
v___jp_1690_:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1691_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1));
v___x_1692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1691_);
return v___x_1692_;
}
v___jp_1693_:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1));
v___x_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1694_);
return v___x_1695_;
}
v___jp_1696_:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1697_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1));
v___x_1698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1697_);
return v___x_1698_;
}
v___jp_1699_:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1));
v___x_1701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1701_, 0, v___x_1700_);
return v___x_1701_;
}
v___jp_1702_:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__1));
v___x_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1704_, 0, v___x_1703_);
return v___x_1704_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___boxed(lean_object* v_json_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE(v_json_1831_, v_a_1832_);
lean_dec(v_json_1831_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj(lean_object* v_json_1841_, lean_object* v_a_1842_){
_start:
{
if (lean_obj_tag(v_json_1841_) == 5)
{
lean_object* v_kvPairs_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v_kvPairs_1853_ = lean_ctor_get(v_json_1841_, 0);
v___x_1854_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__2));
v___x_1855_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1853_, v___x_1854_);
if (lean_obj_tag(v___x_1855_) == 1)
{
lean_object* v_val_1856_; 
v_val_1856_ = lean_ctor_get(v___x_1855_, 0);
lean_inc(v_val_1856_);
lean_dec_ref_known(v___x_1855_, 1);
if (lean_obj_tag(v_val_1856_) == 2)
{
lean_object* v_n_1857_; lean_object* v_mantissa_1858_; lean_object* v_exponent_1859_; lean_object* v_natZero_1860_; lean_object* v_intZero_1861_; uint8_t v_isNeg_1862_; 
v_n_1857_ = lean_ctor_get(v_val_1856_, 0);
lean_inc_ref(v_n_1857_);
lean_dec_ref_known(v_val_1856_, 1);
v_mantissa_1858_ = lean_ctor_get(v_n_1857_, 0);
lean_inc(v_mantissa_1858_);
v_exponent_1859_ = lean_ctor_get(v_n_1857_, 1);
lean_inc(v_exponent_1859_);
lean_dec_ref(v_n_1857_);
v_natZero_1860_ = lean_unsigned_to_nat(0u);
v_intZero_1861_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_1862_ = lean_int_dec_lt(v_mantissa_1858_, v_intZero_1861_);
if (v_isNeg_1862_ == 0)
{
uint8_t v___x_1863_; 
v___x_1863_ = lean_nat_dec_eq(v_exponent_1859_, v_natZero_1860_);
lean_dec(v_exponent_1859_);
if (v___x_1863_ == 0)
{
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1844_;
}
else
{
lean_object* v___x_1864_; lean_object* v___x_1865_; 
v___x_1864_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__3));
v___x_1865_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1853_, v___x_1864_);
if (lean_obj_tag(v___x_1865_) == 1)
{
lean_object* v_val_1866_; 
v_val_1866_ = lean_ctor_get(v___x_1865_, 0);
lean_inc(v_val_1866_);
lean_dec_ref_known(v___x_1865_, 1);
if (lean_obj_tag(v_val_1866_) == 2)
{
lean_object* v_n_1867_; lean_object* v_mantissa_1868_; lean_object* v_exponent_1869_; uint8_t v_isNeg_1870_; 
v_n_1867_ = lean_ctor_get(v_val_1866_, 0);
lean_inc_ref(v_n_1867_);
lean_dec_ref_known(v_val_1866_, 1);
v_mantissa_1868_ = lean_ctor_get(v_n_1867_, 0);
lean_inc(v_mantissa_1868_);
v_exponent_1869_ = lean_ctor_get(v_n_1867_, 1);
lean_inc(v_exponent_1869_);
lean_dec_ref(v_n_1867_);
v_isNeg_1870_ = lean_int_dec_lt(v_mantissa_1868_, v_intZero_1861_);
if (v_isNeg_1870_ == 0)
{
uint8_t v___x_1871_; 
v___x_1871_ = lean_nat_dec_eq(v_exponent_1869_, v_natZero_1860_);
lean_dec(v_exponent_1869_);
if (v___x_1871_ == 0)
{
lean_dec(v_mantissa_1868_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1847_;
}
else
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__4));
v___x_1873_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_1853_, v___x_1872_);
if (lean_obj_tag(v___x_1873_) == 1)
{
lean_object* v_val_1874_; lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1933_; 
v_val_1874_ = lean_ctor_get(v___x_1873_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1873_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1876_ = v___x_1873_;
v_isShared_1877_ = v_isSharedCheck_1933_;
goto v_resetjp_1875_;
}
else
{
lean_inc(v_val_1874_);
lean_dec(v___x_1873_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1933_;
goto v_resetjp_1875_;
}
v_resetjp_1875_:
{
if (lean_obj_tag(v_val_1874_) == 2)
{
lean_object* v_n_1878_; lean_object* v___x_1880_; uint8_t v_isShared_1881_; uint8_t v_isSharedCheck_1932_; 
v_n_1878_ = lean_ctor_get(v_val_1874_, 0);
v_isSharedCheck_1932_ = !lean_is_exclusive(v_val_1874_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1880_ = v_val_1874_;
v_isShared_1881_ = v_isSharedCheck_1932_;
goto v_resetjp_1879_;
}
else
{
lean_inc(v_n_1878_);
lean_dec(v_val_1874_);
v___x_1880_ = lean_box(0);
v_isShared_1881_ = v_isSharedCheck_1932_;
goto v_resetjp_1879_;
}
v_resetjp_1879_:
{
lean_object* v_mantissa_1882_; lean_object* v_exponent_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1931_; 
v_mantissa_1882_ = lean_ctor_get(v_n_1878_, 0);
v_exponent_1883_ = lean_ctor_get(v_n_1878_, 1);
v_isSharedCheck_1931_ = !lean_is_exclusive(v_n_1878_);
if (v_isSharedCheck_1931_ == 0)
{
v___x_1885_ = v_n_1878_;
v_isShared_1886_ = v_isSharedCheck_1931_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_exponent_1883_);
lean_inc(v_mantissa_1882_);
lean_dec(v_n_1878_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1931_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
uint8_t v_isNeg_1887_; 
v_isNeg_1887_ = lean_int_dec_lt(v_mantissa_1882_, v_intZero_1861_);
if (v_isNeg_1887_ == 0)
{
uint8_t v___x_1888_; 
v___x_1888_ = lean_nat_dec_eq(v_exponent_1883_, v_natZero_1860_);
lean_dec(v_exponent_1883_);
if (v___x_1888_ == 0)
{
lean_del_object(v___x_1885_);
lean_dec(v_mantissa_1882_);
lean_del_object(v___x_1880_);
lean_del_object(v___x_1876_);
lean_dec(v_mantissa_1868_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1850_;
}
else
{
lean_object* v_nameMap_1889_; lean_object* v_exprMap_1890_; lean_object* v_a_1891_; lean_object* v___x_1892_; 
v_nameMap_1889_ = lean_ctor_get(v_a_1842_, 1);
v_exprMap_1890_ = lean_ctor_get(v_a_1842_, 3);
v_a_1891_ = lean_nat_abs(v_mantissa_1858_);
lean_dec(v_mantissa_1858_);
v___x_1892_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_1889_, v_a_1891_);
if (lean_obj_tag(v___x_1892_) == 1)
{
lean_object* v_val_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1921_; 
lean_dec(v_a_1891_);
lean_del_object(v___x_1876_);
v_val_1893_ = lean_ctor_get(v___x_1892_, 0);
v_isSharedCheck_1921_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1895_ = v___x_1892_;
v_isShared_1896_ = v_isSharedCheck_1921_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_val_1893_);
lean_dec(v___x_1892_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1921_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v_a_1897_; lean_object* v___x_1898_; 
v_a_1897_ = lean_nat_abs(v_mantissa_1882_);
lean_dec(v_mantissa_1882_);
v___x_1898_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_1890_, v_a_1897_);
if (lean_obj_tag(v___x_1898_) == 1)
{
lean_object* v_val_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1911_; 
lean_dec(v_a_1897_);
lean_del_object(v___x_1895_);
lean_del_object(v___x_1880_);
v_val_1899_ = lean_ctor_get(v___x_1898_, 0);
v_isSharedCheck_1911_ = !lean_is_exclusive(v___x_1898_);
if (v_isSharedCheck_1911_ == 0)
{
v___x_1901_ = v___x_1898_;
v_isShared_1902_ = v_isSharedCheck_1911_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_val_1899_);
lean_dec(v___x_1898_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1911_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v_a_1903_; lean_object* v___x_1904_; lean_object* v___x_1906_; 
v_a_1903_ = lean_nat_abs(v_mantissa_1868_);
lean_dec(v_mantissa_1868_);
v___x_1904_ = l_Lean_Expr_proj___override(v_val_1893_, v_a_1903_, v_val_1899_);
if (v_isShared_1886_ == 0)
{
lean_ctor_set(v___x_1885_, 1, v_a_1842_);
lean_ctor_set(v___x_1885_, 0, v___x_1904_);
v___x_1906_ = v___x_1885_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1910_; 
v_reuseFailAlloc_1910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1910_, 0, v___x_1904_);
lean_ctor_set(v_reuseFailAlloc_1910_, 1, v_a_1842_);
v___x_1906_ = v_reuseFailAlloc_1910_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
lean_object* v___x_1908_; 
if (v_isShared_1902_ == 0)
{
lean_ctor_set_tag(v___x_1901_, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1906_);
v___x_1908_ = v___x_1901_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1906_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
}
}
else
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1916_; 
lean_dec(v___x_1898_);
lean_dec(v_val_1893_);
lean_del_object(v___x_1885_);
lean_dec(v_mantissa_1868_);
lean_dec_ref(v_a_1842_);
v___x_1912_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_1913_ = l_Nat_reprFast(v_a_1897_);
v___x_1914_ = lean_string_append(v___x_1912_, v___x_1913_);
lean_dec_ref(v___x_1913_);
if (v_isShared_1896_ == 0)
{
lean_ctor_set_tag(v___x_1895_, 18);
lean_ctor_set(v___x_1895_, 0, v___x_1914_);
v___x_1916_ = v___x_1895_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1914_);
v___x_1916_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1918_; 
if (v_isShared_1881_ == 0)
{
lean_ctor_set_tag(v___x_1880_, 1);
lean_ctor_set(v___x_1880_, 0, v___x_1916_);
v___x_1918_ = v___x_1880_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___x_1916_);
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
else
{
lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1926_; 
lean_dec(v___x_1892_);
lean_del_object(v___x_1885_);
lean_dec(v_mantissa_1882_);
lean_dec(v_mantissa_1868_);
lean_dec_ref(v_a_1842_);
v___x_1922_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_1923_ = l_Nat_reprFast(v_a_1891_);
v___x_1924_ = lean_string_append(v___x_1922_, v___x_1923_);
lean_dec_ref(v___x_1923_);
if (v_isShared_1881_ == 0)
{
lean_ctor_set_tag(v___x_1880_, 18);
lean_ctor_set(v___x_1880_, 0, v___x_1924_);
v___x_1926_ = v___x_1880_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v___x_1924_);
v___x_1926_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
lean_object* v___x_1928_; 
if (v_isShared_1877_ == 0)
{
lean_ctor_set(v___x_1876_, 0, v___x_1926_);
v___x_1928_ = v___x_1876_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v___x_1926_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
}
}
}
else
{
lean_del_object(v___x_1885_);
lean_dec(v_exponent_1883_);
lean_dec(v_mantissa_1882_);
lean_del_object(v___x_1880_);
lean_del_object(v___x_1876_);
lean_dec(v_mantissa_1868_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1850_;
}
}
}
}
else
{
lean_del_object(v___x_1876_);
lean_dec(v_val_1874_);
lean_dec(v_mantissa_1868_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1850_;
}
}
}
else
{
lean_dec(v___x_1873_);
lean_dec(v_mantissa_1868_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1850_;
}
}
}
else
{
lean_dec(v_exponent_1869_);
lean_dec(v_mantissa_1868_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1847_;
}
}
else
{
lean_dec(v_val_1866_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1847_;
}
}
else
{
lean_dec(v___x_1865_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1847_;
}
}
}
else
{
lean_dec(v_exponent_1859_);
lean_dec(v_mantissa_1858_);
lean_dec_ref(v_a_1842_);
goto v___jp_1844_;
}
}
else
{
lean_dec(v_val_1856_);
lean_dec_ref(v_a_1842_);
goto v___jp_1844_;
}
}
else
{
lean_dec(v___x_1855_);
lean_dec_ref(v_a_1842_);
goto v___jp_1844_;
}
}
else
{
lean_object* v___x_1934_; lean_object* v___x_1935_; 
lean_dec_ref(v_a_1842_);
v___x_1934_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__1));
v___x_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
return v___x_1935_;
}
v___jp_1844_:
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1845_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__1));
v___x_1846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1845_);
return v___x_1846_;
}
v___jp_1847_:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__1));
v___x_1849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1848_);
return v___x_1849_;
}
v___jp_1850_:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1851_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___closed__1));
v___x_1852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1852_, 0, v___x_1851_);
return v___x_1852_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj___boxed(lean_object* v_json_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
lean_object* v_res_1939_; 
v_res_1939_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj(v_json_1936_, v_a_1937_);
lean_dec(v_json_1936_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit(lean_object* v_json_1943_, lean_object* v_a_1944_){
_start:
{
if (lean_obj_tag(v_json_1943_) == 3)
{
lean_object* v_s_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1971_; 
v_s_1946_ = lean_ctor_get(v_json_1943_, 0);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_json_1943_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1948_ = v_json_1943_;
v_isShared_1949_ = v_isSharedCheck_1971_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_s_1946_);
lean_dec(v_json_1943_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1971_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; 
v___x_1950_ = lean_unsigned_to_nat(0u);
v___x_1951_ = lean_string_utf8_byte_size(v_s_1946_);
v___x_1952_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1952_, 0, v_s_1946_);
lean_ctor_set(v___x_1952_, 1, v___x_1950_);
lean_ctor_set(v___x_1952_, 2, v___x_1951_);
v___x_1953_ = l_String_Slice_toNat_x3f(v___x_1952_);
lean_dec_ref_known(v___x_1952_, 3);
if (lean_obj_tag(v___x_1953_) == 1)
{
lean_object* v_val_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1966_; 
v_val_1954_ = lean_ctor_get(v___x_1953_, 0);
v_isSharedCheck_1966_ = !lean_is_exclusive(v___x_1953_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1956_ = v___x_1953_;
v_isShared_1957_ = v_isSharedCheck_1966_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_val_1954_);
lean_dec(v___x_1953_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1966_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1959_; 
if (v_isShared_1957_ == 0)
{
lean_ctor_set_tag(v___x_1956_, 0);
v___x_1959_ = v___x_1956_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v_val_1954_);
v___x_1959_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1963_; 
v___x_1960_ = l_Lean_Expr_lit___override(v___x_1959_);
v___x_1961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
lean_ctor_set(v___x_1961_, 1, v_a_1944_);
if (v_isShared_1949_ == 0)
{
lean_ctor_set_tag(v___x_1948_, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1961_);
v___x_1963_ = v___x_1948_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v___x_1961_);
v___x_1963_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
return v___x_1963_;
}
}
}
}
else
{
lean_object* v___x_1967_; lean_object* v___x_1969_; 
lean_dec(v___x_1953_);
lean_dec_ref(v_a_1944_);
v___x_1967_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__1));
if (v_isShared_1949_ == 0)
{
lean_ctor_set_tag(v___x_1948_, 1);
lean_ctor_set(v___x_1948_, 0, v___x_1967_);
v___x_1969_ = v___x_1948_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1967_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
else
{
lean_object* v___x_1972_; lean_object* v___x_1973_; 
lean_dec_ref(v_a_1944_);
lean_dec(v_json_1943_);
v___x_1972_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___closed__1));
v___x_1973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
return v___x_1973_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit___boxed(lean_object* v_json_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_){
_start:
{
lean_object* v_res_1977_; 
v_res_1977_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit(v_json_1974_, v_a_1975_);
return v_res_1977_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit(lean_object* v_json_1981_, lean_object* v_a_1982_){
_start:
{
if (lean_obj_tag(v_json_1981_) == 3)
{
lean_object* v_s_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1994_; 
v_s_1984_ = lean_ctor_get(v_json_1981_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v_json_1981_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1986_ = v_json_1981_;
v_isShared_1987_ = v_isSharedCheck_1994_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_s_1984_);
lean_dec(v_json_1981_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1994_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1989_; 
if (v_isShared_1987_ == 0)
{
lean_ctor_set_tag(v___x_1986_, 1);
v___x_1989_ = v___x_1986_;
goto v_reusejp_1988_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_s_1984_);
v___x_1989_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1988_;
}
v_reusejp_1988_:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1990_ = l_Lean_Expr_lit___override(v___x_1989_);
v___x_1991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
lean_ctor_set(v___x_1991_, 1, v_a_1982_);
v___x_1992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1991_);
return v___x_1992_;
}
}
}
else
{
lean_object* v___x_1995_; lean_object* v___x_1996_; 
lean_dec_ref(v_a_1982_);
lean_dec(v_json_1981_);
v___x_1995_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___closed__1));
v___x_1996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1996_, 0, v___x_1995_);
return v___x_1996_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit___boxed(lean_object* v_json_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_){
_start:
{
lean_object* v_res_2000_; 
v_res_2000_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit(v_json_1997_, v_a_1998_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata(lean_object* v_json_2006_, lean_object* v_a_2007_){
_start:
{
if (lean_obj_tag(v_json_2006_) == 5)
{
lean_object* v_kvPairs_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v_kvPairs_2015_ = lean_ctor_get(v_json_2006_, 0);
v___x_2016_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__2));
v___x_2017_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_2015_, v___x_2016_);
if (lean_obj_tag(v___x_2017_) == 1)
{
lean_object* v_val_2018_; 
v_val_2018_ = lean_ctor_get(v___x_2017_, 0);
lean_inc(v_val_2018_);
lean_dec_ref_known(v___x_2017_, 1);
if (lean_obj_tag(v_val_2018_) == 2)
{
lean_object* v_n_2019_; lean_object* v_mantissa_2020_; lean_object* v_exponent_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2066_; 
v_n_2019_ = lean_ctor_get(v_val_2018_, 0);
lean_inc_ref(v_n_2019_);
lean_dec_ref_known(v_val_2018_, 1);
v_mantissa_2020_ = lean_ctor_get(v_n_2019_, 0);
v_exponent_2021_ = lean_ctor_get(v_n_2019_, 1);
v_isSharedCheck_2066_ = !lean_is_exclusive(v_n_2019_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2023_ = v_n_2019_;
v_isShared_2024_ = v_isSharedCheck_2066_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_exponent_2021_);
lean_inc(v_mantissa_2020_);
lean_dec(v_n_2019_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2066_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v_natZero_2025_; lean_object* v_intZero_2026_; uint8_t v_isNeg_2027_; 
v_natZero_2025_ = lean_unsigned_to_nat(0u);
v_intZero_2026_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_2027_ = lean_int_dec_lt(v_mantissa_2020_, v_intZero_2026_);
if (v_isNeg_2027_ == 0)
{
uint8_t v___x_2028_; 
v___x_2028_ = lean_nat_dec_eq(v_exponent_2021_, v_natZero_2025_);
lean_dec(v_exponent_2021_);
if (v___x_2028_ == 0)
{
lean_del_object(v___x_2023_);
lean_dec(v_mantissa_2020_);
lean_dec_ref(v_a_2007_);
goto v___jp_2009_;
}
else
{
lean_object* v___x_2029_; lean_object* v___x_2030_; 
v___x_2029_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__3));
v___x_2030_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_2015_, v___x_2029_);
if (lean_obj_tag(v___x_2030_) == 1)
{
lean_object* v_val_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2065_; 
v_val_2031_ = lean_ctor_get(v___x_2030_, 0);
v_isSharedCheck_2065_ = !lean_is_exclusive(v___x_2030_);
if (v_isSharedCheck_2065_ == 0)
{
v___x_2033_ = v___x_2030_;
v_isShared_2034_ = v_isSharedCheck_2065_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_val_2031_);
lean_dec(v___x_2030_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2065_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
if (lean_obj_tag(v_val_2031_) == 5)
{
lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2063_; 
v_isSharedCheck_2063_ = !lean_is_exclusive(v_val_2031_);
if (v_isSharedCheck_2063_ == 0)
{
lean_object* v_unused_2064_; 
v_unused_2064_ = lean_ctor_get(v_val_2031_, 0);
lean_dec(v_unused_2064_);
v___x_2036_ = v_val_2031_;
v_isShared_2037_ = v_isSharedCheck_2063_;
goto v_resetjp_2035_;
}
else
{
lean_dec(v_val_2031_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2063_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v_exprMap_2038_; lean_object* v_a_2039_; lean_object* v___x_2040_; 
v_exprMap_2038_ = lean_ctor_get(v_a_2007_, 3);
v_a_2039_ = lean_nat_abs(v_mantissa_2020_);
lean_dec(v_mantissa_2020_);
v___x_2040_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_2038_, v_a_2039_);
if (lean_obj_tag(v___x_2040_) == 1)
{
lean_object* v_val_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2053_; 
lean_dec(v_a_2039_);
lean_del_object(v___x_2036_);
lean_del_object(v___x_2033_);
v_val_2041_ = lean_ctor_get(v___x_2040_, 0);
v_isSharedCheck_2053_ = !lean_is_exclusive(v___x_2040_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_2043_ = v___x_2040_;
v_isShared_2044_ = v_isSharedCheck_2053_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_val_2041_);
lean_dec(v___x_2040_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2053_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2048_; 
v___x_2045_ = lean_box(0);
v___x_2046_ = l_Lean_Expr_mdata___override(v___x_2045_, v_val_2041_);
if (v_isShared_2024_ == 0)
{
lean_ctor_set(v___x_2023_, 1, v_a_2007_);
lean_ctor_set(v___x_2023_, 0, v___x_2046_);
v___x_2048_ = v___x_2023_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v___x_2046_);
lean_ctor_set(v_reuseFailAlloc_2052_, 1, v_a_2007_);
v___x_2048_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
lean_object* v___x_2050_; 
if (v_isShared_2044_ == 0)
{
lean_ctor_set_tag(v___x_2043_, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2048_);
v___x_2050_ = v___x_2043_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v___x_2048_);
v___x_2050_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
return v___x_2050_;
}
}
}
}
else
{
lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2058_; 
lean_dec(v___x_2040_);
lean_del_object(v___x_2023_);
lean_dec_ref(v_a_2007_);
v___x_2054_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_2055_ = l_Nat_reprFast(v_a_2039_);
v___x_2056_ = lean_string_append(v___x_2054_, v___x_2055_);
lean_dec_ref(v___x_2055_);
if (v_isShared_2037_ == 0)
{
lean_ctor_set_tag(v___x_2036_, 18);
lean_ctor_set(v___x_2036_, 0, v___x_2056_);
v___x_2058_ = v___x_2036_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v___x_2056_);
v___x_2058_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
lean_object* v___x_2060_; 
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 0, v___x_2058_);
v___x_2060_ = v___x_2033_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v___x_2058_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
}
}
}
else
{
lean_del_object(v___x_2033_);
lean_dec(v_val_2031_);
lean_del_object(v___x_2023_);
lean_dec(v_mantissa_2020_);
lean_dec_ref(v_a_2007_);
goto v___jp_2012_;
}
}
}
else
{
lean_dec(v___x_2030_);
lean_del_object(v___x_2023_);
lean_dec(v_mantissa_2020_);
lean_dec_ref(v_a_2007_);
goto v___jp_2012_;
}
}
}
else
{
lean_del_object(v___x_2023_);
lean_dec(v_exponent_2021_);
lean_dec(v_mantissa_2020_);
lean_dec_ref(v_a_2007_);
goto v___jp_2009_;
}
}
}
else
{
lean_dec(v_val_2018_);
lean_dec_ref(v_a_2007_);
goto v___jp_2009_;
}
}
else
{
lean_dec(v___x_2017_);
lean_dec_ref(v_a_2007_);
goto v___jp_2009_;
}
}
else
{
lean_object* v___x_2067_; lean_object* v___x_2068_; 
lean_dec_ref(v_a_2007_);
v___x_2067_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__1));
v___x_2068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2067_);
return v___x_2068_;
}
v___jp_2009_:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2010_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__1));
v___x_2011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
return v___x_2011_;
}
v___jp_2012_:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___closed__1));
v___x_2014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2013_);
return v___x_2014_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata___boxed(lean_object* v_json_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_){
_start:
{
lean_object* v_res_2072_; 
v_res_2072_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata(v_json_2069_, v_a_2070_);
lean_dec(v_json_2069_);
return v_res_2072_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0(lean_object* v_x_2076_, lean_object* v_x_2077_, lean_object* v___y_2078_){
_start:
{
if (lean_obj_tag(v_x_2076_) == 0)
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
v___x_2083_ = l_List_reverse___redArg(v_x_2077_);
v___x_2084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2083_);
lean_ctor_set(v___x_2084_, 1, v___y_2078_);
v___x_2085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2085_, 0, v___x_2084_);
return v___x_2085_;
}
else
{
lean_object* v_head_2086_; 
v_head_2086_ = lean_ctor_get(v_x_2076_, 0);
lean_inc(v_head_2086_);
if (lean_obj_tag(v_head_2086_) == 2)
{
lean_object* v_n_2087_; lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2118_; 
v_n_2087_ = lean_ctor_get(v_head_2086_, 0);
v_isSharedCheck_2118_ = !lean_is_exclusive(v_head_2086_);
if (v_isSharedCheck_2118_ == 0)
{
v___x_2089_ = v_head_2086_;
v_isShared_2090_ = v_isSharedCheck_2118_;
goto v_resetjp_2088_;
}
else
{
lean_inc(v_n_2087_);
lean_dec(v_head_2086_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2118_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v_tail_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2116_; 
v_tail_2091_ = lean_ctor_get(v_x_2076_, 1);
v_isSharedCheck_2116_ = !lean_is_exclusive(v_x_2076_);
if (v_isSharedCheck_2116_ == 0)
{
lean_object* v_unused_2117_; 
v_unused_2117_ = lean_ctor_get(v_x_2076_, 0);
lean_dec(v_unused_2117_);
v___x_2093_ = v_x_2076_;
v_isShared_2094_ = v_isSharedCheck_2116_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_tail_2091_);
lean_dec(v_x_2076_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2116_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v_mantissa_2095_; lean_object* v_exponent_2096_; lean_object* v_natZero_2097_; lean_object* v_intZero_2098_; uint8_t v_isNeg_2099_; 
v_mantissa_2095_ = lean_ctor_get(v_n_2087_, 0);
lean_inc(v_mantissa_2095_);
v_exponent_2096_ = lean_ctor_get(v_n_2087_, 1);
lean_inc(v_exponent_2096_);
lean_dec_ref(v_n_2087_);
v_natZero_2097_ = lean_unsigned_to_nat(0u);
v_intZero_2098_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_2099_ = lean_int_dec_lt(v_mantissa_2095_, v_intZero_2098_);
if (v_isNeg_2099_ == 0)
{
uint8_t v___x_2100_; 
v___x_2100_ = lean_nat_dec_eq(v_exponent_2096_, v_natZero_2097_);
lean_dec(v_exponent_2096_);
if (v___x_2100_ == 0)
{
lean_dec(v_mantissa_2095_);
lean_del_object(v___x_2093_);
lean_dec(v_tail_2091_);
lean_del_object(v___x_2089_);
lean_dec_ref(v___y_2078_);
lean_dec(v_x_2077_);
goto v___jp_2080_;
}
else
{
lean_object* v_nameMap_2101_; lean_object* v_a_2102_; lean_object* v___x_2103_; 
v_nameMap_2101_ = lean_ctor_get(v___y_2078_, 1);
v_a_2102_ = lean_nat_abs(v_mantissa_2095_);
lean_dec(v_mantissa_2095_);
v___x_2103_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_2101_, v_a_2102_);
if (lean_obj_tag(v___x_2103_) == 1)
{
lean_object* v_val_2104_; lean_object* v___x_2106_; 
lean_dec(v_a_2102_);
lean_del_object(v___x_2089_);
v_val_2104_ = lean_ctor_get(v___x_2103_, 0);
lean_inc(v_val_2104_);
lean_dec_ref_known(v___x_2103_, 1);
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 1, v_x_2077_);
lean_ctor_set(v___x_2093_, 0, v_val_2104_);
v___x_2106_ = v___x_2093_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v_val_2104_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_x_2077_);
v___x_2106_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
v_x_2076_ = v_tail_2091_;
v_x_2077_ = v___x_2106_;
goto _start;
}
}
else
{
lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2113_; 
lean_dec(v___x_2103_);
lean_del_object(v___x_2093_);
lean_dec(v_tail_2091_);
lean_dec_ref(v___y_2078_);
lean_dec(v_x_2077_);
v___x_2109_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_2110_ = l_Nat_reprFast(v_a_2102_);
v___x_2111_ = lean_string_append(v___x_2109_, v___x_2110_);
lean_dec_ref(v___x_2110_);
if (v_isShared_2090_ == 0)
{
lean_ctor_set_tag(v___x_2089_, 18);
lean_ctor_set(v___x_2089_, 0, v___x_2111_);
v___x_2113_ = v___x_2089_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v___x_2111_);
v___x_2113_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
lean_object* v___x_2114_; 
v___x_2114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2113_);
return v___x_2114_;
}
}
}
}
else
{
lean_dec(v_exponent_2096_);
lean_dec(v_mantissa_2095_);
lean_del_object(v___x_2093_);
lean_dec(v_tail_2091_);
lean_del_object(v___x_2089_);
lean_dec_ref(v___y_2078_);
lean_dec(v_x_2077_);
goto v___jp_2080_;
}
}
}
}
else
{
lean_dec(v_head_2086_);
lean_dec_ref_known(v_x_2076_, 2);
lean_dec_ref(v___y_2078_);
lean_dec(v_x_2077_);
goto v___jp_2080_;
}
}
v___jp_2080_:
{
lean_object* v___x_2081_; lean_object* v___x_2082_; 
v___x_2081_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___closed__1));
v___x_2082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
return v___x_2082_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0___boxed(lean_object* v_x_2119_, lean_object* v_x_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v_res_2123_; 
v_res_2123_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0(v_x_2119_, v_x_2120_, v___y_2121_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(lean_object* v_idxs_2124_, lean_object* v_a_2125_){
_start:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2127_ = lean_array_to_list(v_idxs_2124_);
v___x_2128_ = lean_box(0);
v___x_2129_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_getNameList_spec__0(v___x_2127_, v___x_2128_, v_a_2125_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList___boxed(lean_object* v_idxs_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_idxs_2130_, v_a_2131_);
return v_res_2133_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg(lean_object* v_a_2134_, lean_object* v_x_2135_){
_start:
{
if (lean_obj_tag(v_x_2135_) == 0)
{
uint8_t v___x_2136_; 
v___x_2136_ = 0;
return v___x_2136_;
}
else
{
lean_object* v_key_2137_; lean_object* v_tail_2138_; uint8_t v___x_2139_; 
v_key_2137_ = lean_ctor_get(v_x_2135_, 0);
v_tail_2138_ = lean_ctor_get(v_x_2135_, 2);
v___x_2139_ = lean_name_eq(v_key_2137_, v_a_2134_);
if (v___x_2139_ == 0)
{
v_x_2135_ = v_tail_2138_;
goto _start;
}
else
{
return v___x_2139_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg___boxed(lean_object* v_a_2141_, lean_object* v_x_2142_){
_start:
{
uint8_t v_res_2143_; lean_object* v_r_2144_; 
v_res_2143_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg(v_a_2141_, v_x_2142_);
lean_dec(v_x_2142_);
lean_dec(v_a_2141_);
v_r_2144_ = lean_box(v_res_2143_);
return v_r_2144_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(lean_object* v_m_2145_, lean_object* v_a_2146_){
_start:
{
lean_object* v_buckets_2147_; lean_object* v___x_2148_; uint64_t v___y_2150_; 
v_buckets_2147_ = lean_ctor_get(v_m_2145_, 1);
v___x_2148_ = lean_array_get_size(v_buckets_2147_);
if (lean_obj_tag(v_a_2146_) == 0)
{
uint64_t v___x_2164_; 
v___x_2164_ = 1723ULL;
v___y_2150_ = v___x_2164_;
goto v___jp_2149_;
}
else
{
uint64_t v_hash_2165_; 
v_hash_2165_ = lean_ctor_get_uint64(v_a_2146_, sizeof(void*)*2);
v___y_2150_ = v_hash_2165_;
goto v___jp_2149_;
}
v___jp_2149_:
{
uint64_t v___x_2151_; uint64_t v___x_2152_; uint64_t v_fold_2153_; uint64_t v___x_2154_; uint64_t v___x_2155_; uint64_t v___x_2156_; size_t v___x_2157_; size_t v___x_2158_; size_t v___x_2159_; size_t v___x_2160_; size_t v___x_2161_; lean_object* v___x_2162_; uint8_t v___x_2163_; 
v___x_2151_ = 32ULL;
v___x_2152_ = lean_uint64_shift_right(v___y_2150_, v___x_2151_);
v_fold_2153_ = lean_uint64_xor(v___y_2150_, v___x_2152_);
v___x_2154_ = 16ULL;
v___x_2155_ = lean_uint64_shift_right(v_fold_2153_, v___x_2154_);
v___x_2156_ = lean_uint64_xor(v_fold_2153_, v___x_2155_);
v___x_2157_ = lean_uint64_to_usize(v___x_2156_);
v___x_2158_ = lean_usize_of_nat(v___x_2148_);
v___x_2159_ = ((size_t)1ULL);
v___x_2160_ = lean_usize_sub(v___x_2158_, v___x_2159_);
v___x_2161_ = lean_usize_land(v___x_2157_, v___x_2160_);
v___x_2162_ = lean_array_uget_borrowed(v_buckets_2147_, v___x_2161_);
v___x_2163_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg(v_a_2146_, v___x_2162_);
return v___x_2163_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg___boxed(lean_object* v_m_2166_, lean_object* v_a_2167_){
_start:
{
uint8_t v_res_2168_; lean_object* v_r_2169_; 
v_res_2168_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_m_2166_, v_a_2167_);
lean_dec(v_a_2167_);
lean_dec_ref(v_m_2166_);
v_r_2169_ = lean_box(v_res_2168_);
return v_r_2169_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_2170_, lean_object* v_x_2171_){
_start:
{
if (lean_obj_tag(v_x_2171_) == 0)
{
return v_x_2170_;
}
else
{
lean_object* v_key_2172_; lean_object* v_value_2173_; lean_object* v_tail_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2200_; 
v_key_2172_ = lean_ctor_get(v_x_2171_, 0);
v_value_2173_ = lean_ctor_get(v_x_2171_, 1);
v_tail_2174_ = lean_ctor_get(v_x_2171_, 2);
v_isSharedCheck_2200_ = !lean_is_exclusive(v_x_2171_);
if (v_isSharedCheck_2200_ == 0)
{
v___x_2176_ = v_x_2171_;
v_isShared_2177_ = v_isSharedCheck_2200_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_tail_2174_);
lean_inc(v_value_2173_);
lean_inc(v_key_2172_);
lean_dec(v_x_2171_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2200_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2178_; uint64_t v___y_2180_; 
v___x_2178_ = lean_array_get_size(v_x_2170_);
if (lean_obj_tag(v_key_2172_) == 0)
{
uint64_t v___x_2198_; 
v___x_2198_ = 1723ULL;
v___y_2180_ = v___x_2198_;
goto v___jp_2179_;
}
else
{
uint64_t v_hash_2199_; 
v_hash_2199_ = lean_ctor_get_uint64(v_key_2172_, sizeof(void*)*2);
v___y_2180_ = v_hash_2199_;
goto v___jp_2179_;
}
v___jp_2179_:
{
uint64_t v___x_2181_; uint64_t v___x_2182_; uint64_t v_fold_2183_; uint64_t v___x_2184_; uint64_t v___x_2185_; uint64_t v___x_2186_; size_t v___x_2187_; size_t v___x_2188_; size_t v___x_2189_; size_t v___x_2190_; size_t v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2194_; 
v___x_2181_ = 32ULL;
v___x_2182_ = lean_uint64_shift_right(v___y_2180_, v___x_2181_);
v_fold_2183_ = lean_uint64_xor(v___y_2180_, v___x_2182_);
v___x_2184_ = 16ULL;
v___x_2185_ = lean_uint64_shift_right(v_fold_2183_, v___x_2184_);
v___x_2186_ = lean_uint64_xor(v_fold_2183_, v___x_2185_);
v___x_2187_ = lean_uint64_to_usize(v___x_2186_);
v___x_2188_ = lean_usize_of_nat(v___x_2178_);
v___x_2189_ = ((size_t)1ULL);
v___x_2190_ = lean_usize_sub(v___x_2188_, v___x_2189_);
v___x_2191_ = lean_usize_land(v___x_2187_, v___x_2190_);
v___x_2192_ = lean_array_uget_borrowed(v_x_2170_, v___x_2191_);
lean_inc(v___x_2192_);
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 2, v___x_2192_);
v___x_2194_ = v___x_2176_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v_key_2172_);
lean_ctor_set(v_reuseFailAlloc_2197_, 1, v_value_2173_);
lean_ctor_set(v_reuseFailAlloc_2197_, 2, v___x_2192_);
v___x_2194_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
lean_object* v___x_2195_; 
v___x_2195_ = lean_array_uset(v_x_2170_, v___x_2191_, v___x_2194_);
v_x_2170_ = v___x_2195_;
v_x_2171_ = v_tail_2174_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3___redArg(lean_object* v_i_2201_, lean_object* v_source_2202_, lean_object* v_target_2203_){
_start:
{
lean_object* v___x_2204_; uint8_t v___x_2205_; 
v___x_2204_ = lean_array_get_size(v_source_2202_);
v___x_2205_ = lean_nat_dec_lt(v_i_2201_, v___x_2204_);
if (v___x_2205_ == 0)
{
lean_dec_ref(v_source_2202_);
lean_dec(v_i_2201_);
return v_target_2203_;
}
else
{
lean_object* v_es_2206_; lean_object* v___x_2207_; lean_object* v_source_2208_; lean_object* v_target_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v_es_2206_ = lean_array_fget(v_source_2202_, v_i_2201_);
v___x_2207_ = lean_box(0);
v_source_2208_ = lean_array_fset(v_source_2202_, v_i_2201_, v___x_2207_);
v_target_2209_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3_spec__4___redArg(v_target_2203_, v_es_2206_);
v___x_2210_ = lean_unsigned_to_nat(1u);
v___x_2211_ = lean_nat_add(v_i_2201_, v___x_2210_);
lean_dec(v_i_2201_);
v_i_2201_ = v___x_2211_;
v_source_2202_ = v_source_2208_;
v_target_2203_ = v_target_2209_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2___redArg(lean_object* v_data_2213_){
_start:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v_nbuckets_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2214_ = lean_array_get_size(v_data_2213_);
v___x_2215_ = lean_unsigned_to_nat(2u);
v_nbuckets_2216_ = lean_nat_mul(v___x_2214_, v___x_2215_);
v___x_2217_ = lean_unsigned_to_nat(0u);
v___x_2218_ = lean_box(0);
v___x_2219_ = lean_mk_array(v_nbuckets_2216_, v___x_2218_);
v___x_2220_ = lean_array_propagate_mark(v_data_2213_, v___x_2219_);
v___x_2221_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3___redArg(v___x_2217_, v_data_2213_, v___x_2220_);
return v___x_2221_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__3___redArg(lean_object* v_a_2222_, lean_object* v_b_2223_, lean_object* v_x_2224_){
_start:
{
if (lean_obj_tag(v_x_2224_) == 0)
{
lean_dec(v_b_2223_);
lean_dec(v_a_2222_);
return v_x_2224_;
}
else
{
lean_object* v_key_2225_; lean_object* v_value_2226_; lean_object* v_tail_2227_; lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2239_; 
v_key_2225_ = lean_ctor_get(v_x_2224_, 0);
v_value_2226_ = lean_ctor_get(v_x_2224_, 1);
v_tail_2227_ = lean_ctor_get(v_x_2224_, 2);
v_isSharedCheck_2239_ = !lean_is_exclusive(v_x_2224_);
if (v_isSharedCheck_2239_ == 0)
{
v___x_2229_ = v_x_2224_;
v_isShared_2230_ = v_isSharedCheck_2239_;
goto v_resetjp_2228_;
}
else
{
lean_inc(v_tail_2227_);
lean_inc(v_value_2226_);
lean_inc(v_key_2225_);
lean_dec(v_x_2224_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2239_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
uint8_t v___x_2231_; 
v___x_2231_ = lean_name_eq(v_key_2225_, v_a_2222_);
if (v___x_2231_ == 0)
{
lean_object* v___x_2232_; lean_object* v___x_2234_; 
v___x_2232_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__3___redArg(v_a_2222_, v_b_2223_, v_tail_2227_);
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 2, v___x_2232_);
v___x_2234_ = v___x_2229_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v_key_2225_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v_value_2226_);
lean_ctor_set(v_reuseFailAlloc_2235_, 2, v___x_2232_);
v___x_2234_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
return v___x_2234_;
}
}
else
{
lean_object* v___x_2237_; 
lean_dec(v_value_2226_);
lean_dec(v_key_2225_);
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 1, v_b_2223_);
lean_ctor_set(v___x_2229_, 0, v_a_2222_);
v___x_2237_ = v___x_2229_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v_a_2222_);
lean_ctor_set(v_reuseFailAlloc_2238_, 1, v_b_2223_);
lean_ctor_set(v_reuseFailAlloc_2238_, 2, v_tail_2227_);
v___x_2237_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
return v___x_2237_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(lean_object* v_m_2240_, lean_object* v_a_2241_, lean_object* v_b_2242_){
_start:
{
lean_object* v_size_2243_; lean_object* v_buckets_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2290_; 
v_size_2243_ = lean_ctor_get(v_m_2240_, 0);
v_buckets_2244_ = lean_ctor_get(v_m_2240_, 1);
v_isSharedCheck_2290_ = !lean_is_exclusive(v_m_2240_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2246_ = v_m_2240_;
v_isShared_2247_ = v_isSharedCheck_2290_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_buckets_2244_);
lean_inc(v_size_2243_);
lean_dec(v_m_2240_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2290_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2248_; uint64_t v___y_2250_; 
v___x_2248_ = lean_array_get_size(v_buckets_2244_);
if (lean_obj_tag(v_a_2241_) == 0)
{
uint64_t v___x_2288_; 
v___x_2288_ = 1723ULL;
v___y_2250_ = v___x_2288_;
goto v___jp_2249_;
}
else
{
uint64_t v_hash_2289_; 
v_hash_2289_ = lean_ctor_get_uint64(v_a_2241_, sizeof(void*)*2);
v___y_2250_ = v_hash_2289_;
goto v___jp_2249_;
}
v___jp_2249_:
{
uint64_t v___x_2251_; uint64_t v___x_2252_; uint64_t v_fold_2253_; uint64_t v___x_2254_; uint64_t v___x_2255_; uint64_t v___x_2256_; size_t v___x_2257_; size_t v___x_2258_; size_t v___x_2259_; size_t v___x_2260_; size_t v___x_2261_; lean_object* v_bkt_2262_; uint8_t v___x_2263_; 
v___x_2251_ = 32ULL;
v___x_2252_ = lean_uint64_shift_right(v___y_2250_, v___x_2251_);
v_fold_2253_ = lean_uint64_xor(v___y_2250_, v___x_2252_);
v___x_2254_ = 16ULL;
v___x_2255_ = lean_uint64_shift_right(v_fold_2253_, v___x_2254_);
v___x_2256_ = lean_uint64_xor(v_fold_2253_, v___x_2255_);
v___x_2257_ = lean_uint64_to_usize(v___x_2256_);
v___x_2258_ = lean_usize_of_nat(v___x_2248_);
v___x_2259_ = ((size_t)1ULL);
v___x_2260_ = lean_usize_sub(v___x_2258_, v___x_2259_);
v___x_2261_ = lean_usize_land(v___x_2257_, v___x_2260_);
v_bkt_2262_ = lean_array_uget_borrowed(v_buckets_2244_, v___x_2261_);
v___x_2263_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg(v_a_2241_, v_bkt_2262_);
if (v___x_2263_ == 0)
{
lean_object* v___x_2264_; lean_object* v_size_x27_2265_; lean_object* v___x_2266_; lean_object* v_buckets_x27_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; uint8_t v___x_2273_; 
v___x_2264_ = lean_unsigned_to_nat(1u);
v_size_x27_2265_ = lean_nat_add(v_size_2243_, v___x_2264_);
lean_dec(v_size_2243_);
lean_inc(v_bkt_2262_);
v___x_2266_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2266_, 0, v_a_2241_);
lean_ctor_set(v___x_2266_, 1, v_b_2242_);
lean_ctor_set(v___x_2266_, 2, v_bkt_2262_);
v_buckets_x27_2267_ = lean_array_uset(v_buckets_2244_, v___x_2261_, v___x_2266_);
v___x_2268_ = lean_unsigned_to_nat(4u);
v___x_2269_ = lean_nat_mul(v_size_x27_2265_, v___x_2268_);
v___x_2270_ = lean_unsigned_to_nat(3u);
v___x_2271_ = lean_nat_div(v___x_2269_, v___x_2270_);
lean_dec(v___x_2269_);
v___x_2272_ = lean_array_get_size(v_buckets_x27_2267_);
v___x_2273_ = lean_nat_dec_le(v___x_2271_, v___x_2272_);
lean_dec(v___x_2271_);
if (v___x_2273_ == 0)
{
lean_object* v_val_2274_; lean_object* v___x_2276_; 
v_val_2274_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2___redArg(v_buckets_x27_2267_);
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 1, v_val_2274_);
lean_ctor_set(v___x_2246_, 0, v_size_x27_2265_);
v___x_2276_ = v___x_2246_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2277_; 
v_reuseFailAlloc_2277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2277_, 0, v_size_x27_2265_);
lean_ctor_set(v_reuseFailAlloc_2277_, 1, v_val_2274_);
v___x_2276_ = v_reuseFailAlloc_2277_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
return v___x_2276_;
}
}
else
{
lean_object* v___x_2279_; 
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 1, v_buckets_x27_2267_);
lean_ctor_set(v___x_2246_, 0, v_size_x27_2265_);
v___x_2279_ = v___x_2246_;
goto v_reusejp_2278_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v_size_x27_2265_);
lean_ctor_set(v_reuseFailAlloc_2280_, 1, v_buckets_x27_2267_);
v___x_2279_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2278_;
}
v_reusejp_2278_:
{
return v___x_2279_;
}
}
}
else
{
lean_object* v___x_2281_; lean_object* v_buckets_x27_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2286_; 
lean_inc(v_bkt_2262_);
v___x_2281_ = lean_box(0);
v_buckets_x27_2282_ = lean_array_uset(v_buckets_2244_, v___x_2261_, v___x_2281_);
v___x_2283_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__3___redArg(v_a_2241_, v_b_2242_, v_bkt_2262_);
v___x_2284_ = lean_array_uset(v_buckets_x27_2282_, v___x_2261_, v___x_2283_);
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 1, v___x_2284_);
v___x_2286_ = v___x_2246_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v_size_2243_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v___x_2284_);
v___x_2286_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
return v___x_2286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo(lean_object* v_data_2296_, lean_object* v_a_2297_){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_2312_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2296_, v___x_2311_);
if (lean_obj_tag(v___x_2312_) == 1)
{
lean_object* v_val_2313_; 
v_val_2313_ = lean_ctor_get(v___x_2312_, 0);
lean_inc(v_val_2313_);
lean_dec_ref_known(v___x_2312_, 1);
if (lean_obj_tag(v_val_2313_) == 2)
{
lean_object* v_n_2314_; lean_object* v_mantissa_2315_; lean_object* v_exponent_2316_; lean_object* v_natZero_2317_; lean_object* v_intZero_2318_; uint8_t v_isNeg_2319_; 
v_n_2314_ = lean_ctor_get(v_val_2313_, 0);
lean_inc_ref(v_n_2314_);
lean_dec_ref_known(v_val_2313_, 1);
v_mantissa_2315_ = lean_ctor_get(v_n_2314_, 0);
lean_inc(v_mantissa_2315_);
v_exponent_2316_ = lean_ctor_get(v_n_2314_, 1);
lean_inc(v_exponent_2316_);
lean_dec_ref(v_n_2314_);
v_natZero_2317_ = lean_unsigned_to_nat(0u);
v_intZero_2318_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_2319_ = lean_int_dec_lt(v_mantissa_2315_, v_intZero_2318_);
if (v_isNeg_2319_ == 0)
{
uint8_t v___x_2320_; 
v___x_2320_ = lean_nat_dec_eq(v_exponent_2316_, v_natZero_2317_);
lean_dec(v_exponent_2316_);
if (v___x_2320_ == 0)
{
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2299_;
}
else
{
lean_object* v___x_2321_; lean_object* v___x_2322_; 
v___x_2321_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_2322_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2296_, v___x_2321_);
if (lean_obj_tag(v___x_2322_) == 1)
{
lean_object* v_val_2323_; 
v_val_2323_ = lean_ctor_get(v___x_2322_, 0);
lean_inc(v_val_2323_);
lean_dec_ref_known(v___x_2322_, 1);
if (lean_obj_tag(v_val_2323_) == 4)
{
lean_object* v_elems_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; 
v_elems_2324_ = lean_ctor_get(v_val_2323_, 0);
lean_inc_ref(v_elems_2324_);
lean_dec_ref_known(v_val_2323_, 1);
v___x_2325_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_2326_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2296_, v___x_2325_);
if (lean_obj_tag(v___x_2326_) == 1)
{
lean_object* v_val_2327_; 
v_val_2327_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_val_2327_);
lean_dec_ref_known(v___x_2326_, 1);
if (lean_obj_tag(v_val_2327_) == 2)
{
lean_object* v_n_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2435_; 
v_n_2328_ = lean_ctor_get(v_val_2327_, 0);
v_isSharedCheck_2435_ = !lean_is_exclusive(v_val_2327_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2330_ = v_val_2327_;
v_isShared_2331_ = v_isSharedCheck_2435_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_n_2328_);
lean_dec(v_val_2327_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2435_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v_mantissa_2332_; lean_object* v_exponent_2333_; uint8_t v_isNeg_2334_; 
v_mantissa_2332_ = lean_ctor_get(v_n_2328_, 0);
lean_inc(v_mantissa_2332_);
v_exponent_2333_ = lean_ctor_get(v_n_2328_, 1);
lean_inc(v_exponent_2333_);
lean_dec_ref(v_n_2328_);
v_isNeg_2334_ = lean_int_dec_lt(v_mantissa_2332_, v_intZero_2318_);
if (v_isNeg_2334_ == 0)
{
uint8_t v___x_2335_; 
v___x_2335_ = lean_nat_dec_eq(v_exponent_2333_, v_natZero_2317_);
lean_dec(v_exponent_2333_);
if (v___x_2335_ == 0)
{
lean_dec(v_mantissa_2332_);
lean_del_object(v___x_2330_);
lean_dec_ref(v_elems_2324_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2305_;
}
else
{
lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2336_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3));
v___x_2337_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2296_, v___x_2336_);
if (lean_obj_tag(v___x_2337_) == 1)
{
lean_object* v_val_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2434_; 
v_val_2338_ = lean_ctor_get(v___x_2337_, 0);
v_isSharedCheck_2434_ = !lean_is_exclusive(v___x_2337_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2340_ = v___x_2337_;
v_isShared_2341_ = v_isSharedCheck_2434_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_val_2338_);
lean_dec(v___x_2337_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2434_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
if (lean_obj_tag(v_val_2338_) == 1)
{
uint8_t v_b_2342_; lean_object* v_nameMap_2343_; lean_object* v_a_2344_; lean_object* v___x_2345_; 
v_b_2342_ = lean_ctor_get_uint8(v_val_2338_, 0);
lean_dec_ref_known(v_val_2338_, 0);
v_nameMap_2343_ = lean_ctor_get(v_a_2297_, 1);
v_a_2344_ = lean_nat_abs(v_mantissa_2315_);
lean_dec(v_mantissa_2315_);
v___x_2345_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_2343_, v_a_2344_);
if (lean_obj_tag(v___x_2345_) == 1)
{
lean_object* v_val_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2424_; 
lean_dec(v_a_2344_);
lean_del_object(v___x_2340_);
lean_del_object(v___x_2330_);
v_val_2346_ = lean_ctor_get(v___x_2345_, 0);
v_isSharedCheck_2424_ = !lean_is_exclusive(v___x_2345_);
if (v_isSharedCheck_2424_ == 0)
{
v___x_2348_ = v___x_2345_;
v_isShared_2349_ = v_isSharedCheck_2424_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_val_2346_);
lean_dec(v___x_2345_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2424_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v_a_2350_; lean_object* v___x_2351_; 
v_a_2350_ = lean_nat_abs(v_mantissa_2332_);
lean_dec(v_mantissa_2332_);
v___x_2351_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_2324_, v_a_2297_);
if (lean_obj_tag(v___x_2351_) == 0)
{
lean_object* v_a_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2415_; 
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
v_isSharedCheck_2415_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2415_ == 0)
{
v___x_2354_ = v___x_2351_;
v_isShared_2355_ = v_isSharedCheck_2415_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_a_2352_);
lean_dec(v___x_2351_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2415_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v_snd_2356_; lean_object* v_fst_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2414_; 
v_snd_2356_ = lean_ctor_get(v_a_2352_, 1);
v_fst_2357_ = lean_ctor_get(v_a_2352_, 0);
v_isSharedCheck_2414_ = !lean_is_exclusive(v_a_2352_);
if (v_isSharedCheck_2414_ == 0)
{
v___x_2359_ = v_a_2352_;
v_isShared_2360_ = v_isSharedCheck_2414_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_snd_2356_);
lean_inc(v_fst_2357_);
lean_dec(v_a_2352_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2414_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
lean_object* v_stream_2361_; lean_object* v_nameMap_2362_; lean_object* v_levelMap_2363_; lean_object* v_exprMap_2364_; lean_object* v_recursorRuleMap_2365_; lean_object* v_constMap_2366_; lean_object* v_constOrder_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2413_; 
v_stream_2361_ = lean_ctor_get(v_snd_2356_, 0);
v_nameMap_2362_ = lean_ctor_get(v_snd_2356_, 1);
v_levelMap_2363_ = lean_ctor_get(v_snd_2356_, 2);
v_exprMap_2364_ = lean_ctor_get(v_snd_2356_, 3);
v_recursorRuleMap_2365_ = lean_ctor_get(v_snd_2356_, 4);
v_constMap_2366_ = lean_ctor_get(v_snd_2356_, 5);
v_constOrder_2367_ = lean_ctor_get(v_snd_2356_, 6);
v_isSharedCheck_2413_ = !lean_is_exclusive(v_snd_2356_);
if (v_isSharedCheck_2413_ == 0)
{
v___x_2369_ = v_snd_2356_;
v_isShared_2370_ = v_isSharedCheck_2413_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_constOrder_2367_);
lean_inc(v_constMap_2366_);
lean_inc(v_recursorRuleMap_2365_);
lean_inc(v_exprMap_2364_);
lean_inc(v_levelMap_2363_);
lean_inc(v_nameMap_2362_);
lean_inc(v_stream_2361_);
lean_dec(v_snd_2356_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2413_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v___x_2371_; 
v___x_2371_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_2364_, v_a_2350_);
if (lean_obj_tag(v___x_2371_) == 1)
{
lean_object* v_val_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2403_; 
lean_dec(v_a_2350_);
lean_del_object(v___x_2348_);
v_val_2372_ = lean_ctor_get(v___x_2371_, 0);
v_isSharedCheck_2403_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2403_ == 0)
{
v___x_2374_ = v___x_2371_;
v_isShared_2375_ = v_isSharedCheck_2403_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_val_2372_);
lean_dec(v___x_2371_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2403_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v___x_2376_; uint8_t v___x_2377_; 
lean_inc(v_val_2346_);
v___x_2376_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2376_, 0, v_val_2346_);
lean_ctor_set(v___x_2376_, 1, v_fst_2357_);
lean_ctor_set(v___x_2376_, 2, v_val_2372_);
v___x_2377_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_2366_, v_val_2346_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; lean_object* v___x_2380_; 
v___x_2378_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2378_, 0, v___x_2376_);
lean_ctor_set_uint8(v___x_2378_, sizeof(void*)*1, v_b_2342_);
if (v_isShared_2375_ == 0)
{
lean_ctor_set_tag(v___x_2374_, 0);
lean_ctor_set(v___x_2374_, 0, v___x_2378_);
v___x_2380_ = v___x_2374_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___x_2378_);
v___x_2380_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2385_; 
v___x_2381_ = lean_box(0);
lean_inc(v_val_2346_);
v___x_2382_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_2366_, v_val_2346_, v___x_2380_);
v___x_2383_ = lean_array_push(v_constOrder_2367_, v_val_2346_);
if (v_isShared_2370_ == 0)
{
lean_ctor_set(v___x_2369_, 6, v___x_2383_);
lean_ctor_set(v___x_2369_, 5, v___x_2382_);
v___x_2385_ = v___x_2369_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_stream_2361_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v_nameMap_2362_);
lean_ctor_set(v_reuseFailAlloc_2392_, 2, v_levelMap_2363_);
lean_ctor_set(v_reuseFailAlloc_2392_, 3, v_exprMap_2364_);
lean_ctor_set(v_reuseFailAlloc_2392_, 4, v_recursorRuleMap_2365_);
lean_ctor_set(v_reuseFailAlloc_2392_, 5, v___x_2382_);
lean_ctor_set(v_reuseFailAlloc_2392_, 6, v___x_2383_);
v___x_2385_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
lean_object* v___x_2387_; 
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 1, v___x_2385_);
lean_ctor_set(v___x_2359_, 0, v___x_2381_);
v___x_2387_ = v___x_2359_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2381_);
lean_ctor_set(v_reuseFailAlloc_2391_, 1, v___x_2385_);
v___x_2387_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
lean_object* v___x_2389_; 
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2387_);
v___x_2389_ = v___x_2354_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___x_2387_);
v___x_2389_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
return v___x_2389_;
}
}
}
}
}
else
{
lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2398_; 
lean_dec_ref_known(v___x_2376_, 3);
lean_del_object(v___x_2369_);
lean_dec_ref(v_constOrder_2367_);
lean_dec_ref(v_constMap_2366_);
lean_dec_ref(v_recursorRuleMap_2365_);
lean_dec_ref(v_exprMap_2364_);
lean_dec_ref(v_levelMap_2363_);
lean_dec_ref(v_nameMap_2362_);
lean_dec_ref(v_stream_2361_);
lean_del_object(v___x_2359_);
v___x_2394_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_2395_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_2346_, v___x_2377_);
v___x_2396_ = lean_string_append(v___x_2394_, v___x_2395_);
lean_dec_ref(v___x_2395_);
if (v_isShared_2375_ == 0)
{
lean_ctor_set_tag(v___x_2374_, 18);
lean_ctor_set(v___x_2374_, 0, v___x_2396_);
v___x_2398_ = v___x_2374_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v___x_2396_);
v___x_2398_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
lean_object* v___x_2400_; 
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2398_);
v___x_2400_ = v___x_2354_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v___x_2398_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
}
}
else
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2408_; 
lean_dec(v___x_2371_);
lean_del_object(v___x_2369_);
lean_dec_ref(v_constOrder_2367_);
lean_dec_ref(v_constMap_2366_);
lean_dec_ref(v_recursorRuleMap_2365_);
lean_dec_ref(v_exprMap_2364_);
lean_dec_ref(v_levelMap_2363_);
lean_dec_ref(v_nameMap_2362_);
lean_dec_ref(v_stream_2361_);
lean_del_object(v___x_2359_);
lean_dec(v_fst_2357_);
lean_dec(v_val_2346_);
v___x_2404_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_2405_ = l_Nat_reprFast(v_a_2350_);
v___x_2406_ = lean_string_append(v___x_2404_, v___x_2405_);
lean_dec_ref(v___x_2405_);
if (v_isShared_2349_ == 0)
{
lean_ctor_set_tag(v___x_2348_, 18);
lean_ctor_set(v___x_2348_, 0, v___x_2406_);
v___x_2408_ = v___x_2348_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v___x_2406_);
v___x_2408_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
lean_object* v___x_2410_; 
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 1);
lean_ctor_set(v___x_2354_, 0, v___x_2408_);
v___x_2410_ = v___x_2354_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v___x_2408_);
v___x_2410_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
return v___x_2410_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2416_; lean_object* v___x_2418_; uint8_t v_isShared_2419_; uint8_t v_isSharedCheck_2423_; 
lean_dec(v_a_2350_);
lean_del_object(v___x_2348_);
lean_dec(v_val_2346_);
v_a_2416_ = lean_ctor_get(v___x_2351_, 0);
v_isSharedCheck_2423_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2423_ == 0)
{
v___x_2418_ = v___x_2351_;
v_isShared_2419_ = v_isSharedCheck_2423_;
goto v_resetjp_2417_;
}
else
{
lean_inc(v_a_2416_);
lean_dec(v___x_2351_);
v___x_2418_ = lean_box(0);
v_isShared_2419_ = v_isSharedCheck_2423_;
goto v_resetjp_2417_;
}
v_resetjp_2417_:
{
lean_object* v___x_2421_; 
if (v_isShared_2419_ == 0)
{
v___x_2421_ = v___x_2418_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2422_; 
v_reuseFailAlloc_2422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2422_, 0, v_a_2416_);
v___x_2421_ = v_reuseFailAlloc_2422_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
return v___x_2421_;
}
}
}
}
}
else
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2429_; 
lean_dec(v___x_2345_);
lean_dec(v_mantissa_2332_);
lean_dec_ref(v_elems_2324_);
lean_dec_ref(v_a_2297_);
v___x_2425_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_2426_ = l_Nat_reprFast(v_a_2344_);
v___x_2427_ = lean_string_append(v___x_2425_, v___x_2426_);
lean_dec_ref(v___x_2426_);
if (v_isShared_2341_ == 0)
{
lean_ctor_set_tag(v___x_2340_, 18);
lean_ctor_set(v___x_2340_, 0, v___x_2427_);
v___x_2429_ = v___x_2340_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v___x_2427_);
v___x_2429_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2431_; 
if (v_isShared_2331_ == 0)
{
lean_ctor_set_tag(v___x_2330_, 1);
lean_ctor_set(v___x_2330_, 0, v___x_2429_);
v___x_2431_ = v___x_2330_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v___x_2429_);
v___x_2431_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
return v___x_2431_;
}
}
}
}
else
{
lean_del_object(v___x_2340_);
lean_dec(v_val_2338_);
lean_dec(v_mantissa_2332_);
lean_del_object(v___x_2330_);
lean_dec_ref(v_elems_2324_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2308_;
}
}
}
else
{
lean_dec(v___x_2337_);
lean_dec(v_mantissa_2332_);
lean_del_object(v___x_2330_);
lean_dec_ref(v_elems_2324_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2308_;
}
}
}
else
{
lean_dec(v_exponent_2333_);
lean_dec(v_mantissa_2332_);
lean_del_object(v___x_2330_);
lean_dec_ref(v_elems_2324_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2305_;
}
}
}
else
{
lean_dec(v_val_2327_);
lean_dec_ref(v_elems_2324_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2305_;
}
}
else
{
lean_dec(v___x_2326_);
lean_dec_ref(v_elems_2324_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2305_;
}
}
else
{
lean_dec(v_val_2323_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2302_;
}
}
else
{
lean_dec(v___x_2322_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2302_;
}
}
}
else
{
lean_dec(v_exponent_2316_);
lean_dec(v_mantissa_2315_);
lean_dec_ref(v_a_2297_);
goto v___jp_2299_;
}
}
else
{
lean_dec(v_val_2313_);
lean_dec_ref(v_a_2297_);
goto v___jp_2299_;
}
}
else
{
lean_dec(v___x_2312_);
lean_dec_ref(v_a_2297_);
goto v___jp_2299_;
}
v___jp_2299_:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1));
v___x_2301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2301_, 0, v___x_2300_);
return v___x_2301_;
}
v___jp_2302_:
{
lean_object* v___x_2303_; lean_object* v___x_2304_; 
v___x_2303_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1));
v___x_2304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2304_, 0, v___x_2303_);
return v___x_2304_;
}
v___jp_2305_:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; 
v___x_2306_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1));
v___x_2307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2306_);
return v___x_2307_;
}
v___jp_2308_:
{
lean_object* v___x_2309_; lean_object* v___x_2310_; 
v___x_2309_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1));
v___x_2310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2309_);
return v___x_2310_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___boxed(lean_object* v_data_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_){
_start:
{
lean_object* v_res_2439_; 
v_res_2439_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo(v_data_2436_, v_a_2437_);
lean_dec(v_data_2436_);
return v_res_2439_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0(lean_object* v_00_u03b2_2440_, lean_object* v_m_2441_, lean_object* v_a_2442_){
_start:
{
uint8_t v___x_2443_; 
v___x_2443_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_m_2441_, v_a_2442_);
return v___x_2443_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___boxed(lean_object* v_00_u03b2_2444_, lean_object* v_m_2445_, lean_object* v_a_2446_){
_start:
{
uint8_t v_res_2447_; lean_object* v_r_2448_; 
v_res_2447_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0(v_00_u03b2_2444_, v_m_2445_, v_a_2446_);
lean_dec(v_a_2446_);
lean_dec_ref(v_m_2445_);
v_r_2448_ = lean_box(v_res_2447_);
return v_r_2448_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1(lean_object* v_00_u03b2_2449_, lean_object* v_m_2450_, lean_object* v_a_2451_, lean_object* v_b_2452_){
_start:
{
lean_object* v___x_2453_; 
v___x_2453_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_m_2450_, v_a_2451_, v_b_2452_);
return v___x_2453_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0(lean_object* v_00_u03b2_2454_, lean_object* v_a_2455_, lean_object* v_x_2456_){
_start:
{
uint8_t v___x_2457_; 
v___x_2457_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___redArg(v_a_2455_, v_x_2456_);
return v___x_2457_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2458_, lean_object* v_a_2459_, lean_object* v_x_2460_){
_start:
{
uint8_t v_res_2461_; lean_object* v_r_2462_; 
v_res_2461_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0_spec__0(v_00_u03b2_2458_, v_a_2459_, v_x_2460_);
lean_dec(v_x_2460_);
lean_dec(v_a_2459_);
v_r_2462_ = lean_box(v_res_2461_);
return v_r_2462_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2(lean_object* v_00_u03b2_2463_, lean_object* v_data_2464_){
_start:
{
lean_object* v___x_2465_; 
v___x_2465_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2___redArg(v_data_2464_);
return v___x_2465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__3(lean_object* v_00_u03b2_2466_, lean_object* v_a_2467_, lean_object* v_b_2468_, lean_object* v_x_2469_){
_start:
{
lean_object* v___x_2470_; 
v___x_2470_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__3___redArg(v_a_2467_, v_b_2468_, v_x_2469_);
return v___x_2470_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2471_, lean_object* v_i_2472_, lean_object* v_source_2473_, lean_object* v_target_2474_){
_start:
{
lean_object* v___x_2475_; 
v___x_2475_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3___redArg(v_i_2472_, v_source_2473_, v_target_2474_);
return v___x_2475_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_2476_, lean_object* v_x_2477_, lean_object* v_x_2478_){
_start:
{
lean_object* v___x_2479_; 
v___x_2479_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1_spec__2_spec__3_spec__4___redArg(v_x_2477_, v_x_2478_);
return v___x_2479_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo(lean_object* v_data_2493_, lean_object* v_a_2494_){
_start:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; 
v___x_2520_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_2521_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2493_, v___x_2520_);
if (lean_obj_tag(v___x_2521_) == 1)
{
lean_object* v_val_2522_; 
v_val_2522_ = lean_ctor_get(v___x_2521_, 0);
lean_inc(v_val_2522_);
lean_dec_ref_known(v___x_2521_, 1);
if (lean_obj_tag(v_val_2522_) == 2)
{
lean_object* v_n_2523_; lean_object* v_mantissa_2524_; lean_object* v_exponent_2525_; lean_object* v_natZero_2526_; lean_object* v_intZero_2527_; uint8_t v_isNeg_2528_; 
v_n_2523_ = lean_ctor_get(v_val_2522_, 0);
lean_inc_ref(v_n_2523_);
lean_dec_ref_known(v_val_2522_, 1);
v_mantissa_2524_ = lean_ctor_get(v_n_2523_, 0);
lean_inc(v_mantissa_2524_);
v_exponent_2525_ = lean_ctor_get(v_n_2523_, 1);
lean_inc(v_exponent_2525_);
lean_dec_ref(v_n_2523_);
v_natZero_2526_ = lean_unsigned_to_nat(0u);
v_intZero_2527_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_2528_ = lean_int_dec_lt(v_mantissa_2524_, v_intZero_2527_);
if (v_isNeg_2528_ == 0)
{
uint8_t v___x_2529_; 
v___x_2529_ = lean_nat_dec_eq(v_exponent_2525_, v_natZero_2526_);
lean_dec(v_exponent_2525_);
if (v___x_2529_ == 0)
{
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2496_;
}
else
{
lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2530_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_2531_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2493_, v___x_2530_);
if (lean_obj_tag(v___x_2531_) == 1)
{
lean_object* v_val_2532_; 
v_val_2532_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_val_2532_);
lean_dec_ref_known(v___x_2531_, 1);
if (lean_obj_tag(v_val_2532_) == 4)
{
lean_object* v_elems_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; 
v_elems_2533_ = lean_ctor_get(v_val_2532_, 0);
lean_inc_ref(v_elems_2533_);
lean_dec_ref_known(v_val_2532_, 1);
v___x_2534_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_2535_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2493_, v___x_2534_);
if (lean_obj_tag(v___x_2535_) == 1)
{
lean_object* v_val_2536_; 
v_val_2536_ = lean_ctor_get(v___x_2535_, 0);
lean_inc(v_val_2536_);
lean_dec_ref_known(v___x_2535_, 1);
if (lean_obj_tag(v_val_2536_) == 2)
{
lean_object* v_n_2537_; lean_object* v_mantissa_2538_; lean_object* v_exponent_2539_; uint8_t v_isNeg_2540_; 
v_n_2537_ = lean_ctor_get(v_val_2536_, 0);
lean_inc_ref(v_n_2537_);
lean_dec_ref_known(v_val_2536_, 1);
v_mantissa_2538_ = lean_ctor_get(v_n_2537_, 0);
lean_inc(v_mantissa_2538_);
v_exponent_2539_ = lean_ctor_get(v_n_2537_, 1);
lean_inc(v_exponent_2539_);
lean_dec_ref(v_n_2537_);
v_isNeg_2540_ = lean_int_dec_lt(v_mantissa_2538_, v_intZero_2527_);
if (v_isNeg_2540_ == 0)
{
uint8_t v___x_2541_; 
v___x_2541_ = lean_nat_dec_eq(v_exponent_2539_, v_natZero_2526_);
lean_dec(v_exponent_2539_);
if (v___x_2541_ == 0)
{
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2502_;
}
else
{
lean_object* v___x_2542_; lean_object* v___x_2543_; 
v___x_2542_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__2));
v___x_2543_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2493_, v___x_2542_);
if (lean_obj_tag(v___x_2543_) == 1)
{
lean_object* v_val_2544_; 
v_val_2544_ = lean_ctor_get(v___x_2543_, 0);
lean_inc(v_val_2544_);
lean_dec_ref_known(v___x_2543_, 1);
if (lean_obj_tag(v_val_2544_) == 2)
{
lean_object* v_n_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2743_; 
v_n_2545_ = lean_ctor_get(v_val_2544_, 0);
v_isSharedCheck_2743_ = !lean_is_exclusive(v_val_2544_);
if (v_isSharedCheck_2743_ == 0)
{
v___x_2547_ = v_val_2544_;
v_isShared_2548_ = v_isSharedCheck_2743_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_n_2545_);
lean_dec(v_val_2544_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2743_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v_mantissa_2549_; lean_object* v_exponent_2550_; uint8_t v_isNeg_2551_; 
v_mantissa_2549_ = lean_ctor_get(v_n_2545_, 0);
lean_inc(v_mantissa_2549_);
v_exponent_2550_ = lean_ctor_get(v_n_2545_, 1);
lean_inc(v_exponent_2550_);
lean_dec_ref(v_n_2545_);
v_isNeg_2551_ = lean_int_dec_lt(v_mantissa_2549_, v_intZero_2527_);
if (v_isNeg_2551_ == 0)
{
uint8_t v___x_2552_; 
v___x_2552_ = lean_nat_dec_eq(v_exponent_2550_, v_natZero_2526_);
lean_dec(v_exponent_2550_);
if (v___x_2552_ == 0)
{
lean_dec(v_mantissa_2549_);
lean_del_object(v___x_2547_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2505_;
}
else
{
lean_object* v___x_2553_; lean_object* v___x_2554_; 
v___x_2553_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__2));
v___x_2554_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2493_, v___x_2553_);
if (lean_obj_tag(v___x_2554_) == 1)
{
lean_object* v_val_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
lean_del_object(v___x_2547_);
v_val_2555_ = lean_ctor_get(v___x_2554_, 0);
lean_inc(v_val_2555_);
lean_dec_ref_known(v___x_2554_, 1);
v___x_2556_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__3));
v___x_2557_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2493_, v___x_2556_);
if (lean_obj_tag(v___x_2557_) == 1)
{
lean_object* v_val_2558_; 
v_val_2558_ = lean_ctor_get(v___x_2557_, 0);
lean_inc(v_val_2558_);
lean_dec_ref_known(v___x_2557_, 1);
if (lean_obj_tag(v_val_2558_) == 3)
{
lean_object* v_s_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; 
v_s_2559_ = lean_ctor_get(v_val_2558_, 0);
lean_inc_ref(v_s_2559_);
lean_dec_ref_known(v_val_2558_, 1);
v___x_2560_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4));
v___x_2561_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2493_, v___x_2560_);
if (lean_obj_tag(v___x_2561_) == 1)
{
lean_object* v_val_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2738_; 
v_val_2562_ = lean_ctor_get(v___x_2561_, 0);
v_isSharedCheck_2738_ = !lean_is_exclusive(v___x_2561_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2564_ = v___x_2561_;
v_isShared_2565_ = v_isSharedCheck_2738_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_val_2562_);
lean_dec(v___x_2561_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2738_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
if (lean_obj_tag(v_val_2562_) == 4)
{
lean_object* v_elems_2566_; lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2737_; 
v_elems_2566_ = lean_ctor_get(v_val_2562_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v_val_2562_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2568_ = v_val_2562_;
v_isShared_2569_ = v_isSharedCheck_2737_;
goto v_resetjp_2567_;
}
else
{
lean_inc(v_elems_2566_);
lean_dec(v_val_2562_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2737_;
goto v_resetjp_2567_;
}
v_resetjp_2567_:
{
lean_object* v_nameMap_2570_; lean_object* v_a_2571_; lean_object* v___x_2572_; 
v_nameMap_2570_ = lean_ctor_get(v_a_2494_, 1);
v_a_2571_ = lean_nat_abs(v_mantissa_2524_);
lean_dec(v_mantissa_2524_);
v___x_2572_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_2570_, v_a_2571_);
if (lean_obj_tag(v___x_2572_) == 1)
{
lean_object* v_val_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2727_; 
lean_dec(v_a_2571_);
lean_del_object(v___x_2568_);
lean_del_object(v___x_2564_);
v_val_2573_ = lean_ctor_get(v___x_2572_, 0);
v_isSharedCheck_2727_ = !lean_is_exclusive(v___x_2572_);
if (v_isSharedCheck_2727_ == 0)
{
v___x_2575_ = v___x_2572_;
v_isShared_2576_ = v_isSharedCheck_2727_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_val_2573_);
lean_dec(v___x_2572_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2727_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v_a_2577_; lean_object* v_a_2578_; lean_object* v___x_2579_; 
v_a_2577_ = lean_nat_abs(v_mantissa_2538_);
lean_dec(v_mantissa_2538_);
v_a_2578_ = lean_nat_abs(v_mantissa_2549_);
lean_dec(v_mantissa_2549_);
v___x_2579_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_2533_, v_a_2494_);
if (lean_obj_tag(v___x_2579_) == 0)
{
lean_object* v_a_2580_; lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2718_; 
v_a_2580_ = lean_ctor_get(v___x_2579_, 0);
v_isSharedCheck_2718_ = !lean_is_exclusive(v___x_2579_);
if (v_isSharedCheck_2718_ == 0)
{
v___x_2582_ = v___x_2579_;
v_isShared_2583_ = v_isSharedCheck_2718_;
goto v_resetjp_2581_;
}
else
{
lean_inc(v_a_2580_);
lean_dec(v___x_2579_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2718_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
lean_object* v_snd_2584_; lean_object* v_fst_2585_; lean_object* v_exprMap_2586_; lean_object* v___x_2587_; 
v_snd_2584_ = lean_ctor_get(v_a_2580_, 1);
lean_inc(v_snd_2584_);
v_fst_2585_ = lean_ctor_get(v_a_2580_, 0);
lean_inc(v_fst_2585_);
lean_dec(v_a_2580_);
v_exprMap_2586_ = lean_ctor_get(v_snd_2584_, 3);
v___x_2587_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_2586_, v_a_2577_);
if (lean_obj_tag(v___x_2587_) == 1)
{
lean_object* v_val_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2708_; 
lean_dec(v_a_2577_);
lean_del_object(v___x_2575_);
v_val_2588_ = lean_ctor_get(v___x_2587_, 0);
v_isSharedCheck_2708_ = !lean_is_exclusive(v___x_2587_);
if (v_isSharedCheck_2708_ == 0)
{
v___x_2590_ = v___x_2587_;
v_isShared_2591_ = v_isSharedCheck_2708_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_val_2588_);
lean_dec(v___x_2587_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2708_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2592_; 
v___x_2592_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_2586_, v_a_2578_);
if (lean_obj_tag(v___x_2592_) == 1)
{
lean_object* v_val_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2698_; 
lean_dec(v_a_2578_);
v_val_2593_ = lean_ctor_get(v___x_2592_, 0);
v_isSharedCheck_2698_ = !lean_is_exclusive(v___x_2592_);
if (v_isSharedCheck_2698_ == 0)
{
v___x_2595_ = v___x_2592_;
v_isShared_2596_ = v_isSharedCheck_2698_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_val_2593_);
lean_dec(v___x_2592_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2698_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___y_2598_; uint8_t v_safety_2599_; lean_object* v___y_2600_; lean_object* v_hints_2660_; lean_object* v___y_2661_; 
switch(lean_obj_tag(v_val_2555_))
{
case 3:
{
lean_object* v_s_2679_; lean_object* v___x_2680_; uint8_t v___x_2681_; 
v_s_2679_ = lean_ctor_get(v_val_2555_, 0);
lean_inc_ref(v_s_2679_);
lean_dec_ref_known(v_val_2555_, 1);
v___x_2680_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__9));
v___x_2681_ = lean_string_dec_eq(v_s_2679_, v___x_2680_);
if (v___x_2681_ == 0)
{
lean_object* v___x_2682_; uint8_t v___x_2683_; 
v___x_2682_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__10));
v___x_2683_ = lean_string_dec_eq(v_s_2679_, v___x_2682_);
lean_dec_ref(v_s_2679_);
if (v___x_2683_ == 0)
{
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_del_object(v___x_2590_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_del_object(v___x_2582_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
goto v___jp_2517_;
}
else
{
lean_object* v___x_2684_; 
v___x_2684_ = lean_box(1);
v_hints_2660_ = v___x_2684_;
v___y_2661_ = v_snd_2584_;
goto v___jp_2659_;
}
}
else
{
lean_object* v___x_2685_; 
lean_dec_ref(v_s_2679_);
v___x_2685_ = lean_box(0);
v_hints_2660_ = v___x_2685_;
v___y_2661_ = v_snd_2584_;
goto v___jp_2659_;
}
}
case 5:
{
lean_object* v_kvPairs_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; 
v_kvPairs_2686_ = lean_ctor_get(v_val_2555_, 0);
lean_inc(v_kvPairs_2686_);
lean_dec_ref_known(v_val_2555_, 1);
v___x_2687_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__11));
v___x_2688_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_2686_, v___x_2687_);
lean_dec(v_kvPairs_2686_);
if (lean_obj_tag(v___x_2688_) == 1)
{
lean_object* v_val_2689_; 
v_val_2689_ = lean_ctor_get(v___x_2688_, 0);
lean_inc(v_val_2689_);
lean_dec_ref_known(v___x_2688_, 1);
if (lean_obj_tag(v_val_2689_) == 2)
{
lean_object* v_n_2690_; lean_object* v_mantissa_2691_; lean_object* v_exponent_2692_; uint8_t v_isNeg_2693_; 
v_n_2690_ = lean_ctor_get(v_val_2689_, 0);
lean_inc_ref(v_n_2690_);
lean_dec_ref_known(v_val_2689_, 1);
v_mantissa_2691_ = lean_ctor_get(v_n_2690_, 0);
lean_inc(v_mantissa_2691_);
v_exponent_2692_ = lean_ctor_get(v_n_2690_, 1);
lean_inc(v_exponent_2692_);
lean_dec_ref(v_n_2690_);
v_isNeg_2693_ = lean_int_dec_lt(v_mantissa_2691_, v_intZero_2527_);
if (v_isNeg_2693_ == 0)
{
uint8_t v___x_2694_; 
v___x_2694_ = lean_nat_dec_eq(v_exponent_2692_, v_natZero_2526_);
lean_dec(v_exponent_2692_);
if (v___x_2694_ == 0)
{
lean_dec(v_mantissa_2691_);
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_del_object(v___x_2590_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_del_object(v___x_2582_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
goto v___jp_2514_;
}
else
{
lean_object* v_a_2695_; uint32_t v___x_2696_; lean_object* v___x_2697_; 
v_a_2695_ = lean_nat_abs(v_mantissa_2691_);
lean_dec(v_mantissa_2691_);
v___x_2696_ = lean_uint32_of_nat(v_a_2695_);
lean_dec(v_a_2695_);
v___x_2697_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_2697_, 0, v___x_2696_);
v_hints_2660_ = v___x_2697_;
v___y_2661_ = v_snd_2584_;
goto v___jp_2659_;
}
}
else
{
lean_dec(v_exponent_2692_);
lean_dec(v_mantissa_2691_);
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_del_object(v___x_2590_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_del_object(v___x_2582_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
goto v___jp_2514_;
}
}
else
{
lean_dec(v_val_2689_);
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_del_object(v___x_2590_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_del_object(v___x_2582_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
goto v___jp_2514_;
}
}
else
{
lean_dec(v___x_2688_);
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_del_object(v___x_2590_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_del_object(v___x_2582_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
goto v___jp_2514_;
}
}
default: 
{
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_del_object(v___x_2590_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_del_object(v___x_2582_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
lean_dec(v_val_2555_);
goto v___jp_2517_;
}
}
v___jp_2597_:
{
lean_object* v___x_2601_; 
v___x_2601_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_2566_, v___y_2600_);
if (lean_obj_tag(v___x_2601_) == 0)
{
lean_object* v_a_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2650_; 
v_a_2602_ = lean_ctor_get(v___x_2601_, 0);
v_isSharedCheck_2650_ = !lean_is_exclusive(v___x_2601_);
if (v_isSharedCheck_2650_ == 0)
{
v___x_2604_ = v___x_2601_;
v_isShared_2605_ = v_isSharedCheck_2650_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_a_2602_);
lean_dec(v___x_2601_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2650_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
lean_object* v_snd_2606_; lean_object* v_fst_2607_; lean_object* v___x_2609_; uint8_t v_isShared_2610_; uint8_t v_isSharedCheck_2649_; 
v_snd_2606_ = lean_ctor_get(v_a_2602_, 1);
v_fst_2607_ = lean_ctor_get(v_a_2602_, 0);
v_isSharedCheck_2649_ = !lean_is_exclusive(v_a_2602_);
if (v_isSharedCheck_2649_ == 0)
{
v___x_2609_ = v_a_2602_;
v_isShared_2610_ = v_isSharedCheck_2649_;
goto v_resetjp_2608_;
}
else
{
lean_inc(v_snd_2606_);
lean_inc(v_fst_2607_);
lean_dec(v_a_2602_);
v___x_2609_ = lean_box(0);
v_isShared_2610_ = v_isSharedCheck_2649_;
goto v_resetjp_2608_;
}
v_resetjp_2608_:
{
lean_object* v_stream_2611_; lean_object* v_nameMap_2612_; lean_object* v_levelMap_2613_; lean_object* v_exprMap_2614_; lean_object* v_recursorRuleMap_2615_; lean_object* v_constMap_2616_; lean_object* v_constOrder_2617_; lean_object* v___x_2619_; uint8_t v_isShared_2620_; uint8_t v_isSharedCheck_2648_; 
v_stream_2611_ = lean_ctor_get(v_snd_2606_, 0);
v_nameMap_2612_ = lean_ctor_get(v_snd_2606_, 1);
v_levelMap_2613_ = lean_ctor_get(v_snd_2606_, 2);
v_exprMap_2614_ = lean_ctor_get(v_snd_2606_, 3);
v_recursorRuleMap_2615_ = lean_ctor_get(v_snd_2606_, 4);
v_constMap_2616_ = lean_ctor_get(v_snd_2606_, 5);
v_constOrder_2617_ = lean_ctor_get(v_snd_2606_, 6);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_snd_2606_);
if (v_isSharedCheck_2648_ == 0)
{
v___x_2619_ = v_snd_2606_;
v_isShared_2620_ = v_isSharedCheck_2648_;
goto v_resetjp_2618_;
}
else
{
lean_inc(v_constOrder_2617_);
lean_inc(v_constMap_2616_);
lean_inc(v_recursorRuleMap_2615_);
lean_inc(v_exprMap_2614_);
lean_inc(v_levelMap_2613_);
lean_inc(v_nameMap_2612_);
lean_inc(v_stream_2611_);
lean_dec(v_snd_2606_);
v___x_2619_ = lean_box(0);
v_isShared_2620_ = v_isSharedCheck_2648_;
goto v_resetjp_2618_;
}
v_resetjp_2618_:
{
uint8_t v___x_2621_; 
v___x_2621_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_2616_, v_val_2573_);
if (v___x_2621_ == 0)
{
lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2625_; 
lean_inc(v_val_2573_);
v___x_2622_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2622_, 0, v_val_2573_);
lean_ctor_set(v___x_2622_, 1, v_fst_2585_);
lean_ctor_set(v___x_2622_, 2, v_val_2588_);
v___x_2623_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2623_, 0, v___x_2622_);
lean_ctor_set(v___x_2623_, 1, v_val_2593_);
lean_ctor_set(v___x_2623_, 2, v___y_2598_);
lean_ctor_set(v___x_2623_, 3, v_fst_2607_);
lean_ctor_set_uint8(v___x_2623_, sizeof(void*)*4, v_safety_2599_);
if (v_isShared_2596_ == 0)
{
lean_ctor_set(v___x_2595_, 0, v___x_2623_);
v___x_2625_ = v___x_2595_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2638_; 
v_reuseFailAlloc_2638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2638_, 0, v___x_2623_);
v___x_2625_ = v_reuseFailAlloc_2638_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2630_; 
v___x_2626_ = lean_box(0);
lean_inc(v_val_2573_);
v___x_2627_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_2616_, v_val_2573_, v___x_2625_);
v___x_2628_ = lean_array_push(v_constOrder_2617_, v_val_2573_);
if (v_isShared_2620_ == 0)
{
lean_ctor_set(v___x_2619_, 6, v___x_2628_);
lean_ctor_set(v___x_2619_, 5, v___x_2627_);
v___x_2630_ = v___x_2619_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v_stream_2611_);
lean_ctor_set(v_reuseFailAlloc_2637_, 1, v_nameMap_2612_);
lean_ctor_set(v_reuseFailAlloc_2637_, 2, v_levelMap_2613_);
lean_ctor_set(v_reuseFailAlloc_2637_, 3, v_exprMap_2614_);
lean_ctor_set(v_reuseFailAlloc_2637_, 4, v_recursorRuleMap_2615_);
lean_ctor_set(v_reuseFailAlloc_2637_, 5, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2637_, 6, v___x_2628_);
v___x_2630_ = v_reuseFailAlloc_2637_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
lean_object* v___x_2632_; 
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 1, v___x_2630_);
lean_ctor_set(v___x_2609_, 0, v___x_2626_);
v___x_2632_ = v___x_2609_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v___x_2626_);
lean_ctor_set(v_reuseFailAlloc_2636_, 1, v___x_2630_);
v___x_2632_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
lean_object* v___x_2634_; 
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 0, v___x_2632_);
v___x_2634_ = v___x_2604_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v___x_2632_);
v___x_2634_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
return v___x_2634_;
}
}
}
}
}
else
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2643_; 
lean_del_object(v___x_2619_);
lean_dec_ref(v_constOrder_2617_);
lean_dec_ref(v_constMap_2616_);
lean_dec_ref(v_recursorRuleMap_2615_);
lean_dec_ref(v_exprMap_2614_);
lean_dec_ref(v_levelMap_2613_);
lean_dec_ref(v_nameMap_2612_);
lean_dec_ref(v_stream_2611_);
lean_del_object(v___x_2609_);
lean_dec(v_fst_2607_);
lean_dec(v___y_2598_);
lean_dec(v_val_2593_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
v___x_2639_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_2640_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_2573_, v___x_2621_);
v___x_2641_ = lean_string_append(v___x_2639_, v___x_2640_);
lean_dec_ref(v___x_2640_);
if (v_isShared_2596_ == 0)
{
lean_ctor_set_tag(v___x_2595_, 18);
lean_ctor_set(v___x_2595_, 0, v___x_2641_);
v___x_2643_ = v___x_2595_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2641_);
v___x_2643_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
lean_object* v___x_2645_; 
if (v_isShared_2605_ == 0)
{
lean_ctor_set_tag(v___x_2604_, 1);
lean_ctor_set(v___x_2604_, 0, v___x_2643_);
v___x_2645_ = v___x_2604_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v___x_2643_);
v___x_2645_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
return v___x_2645_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2651_; lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2658_; 
lean_dec(v___y_2598_);
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_val_2573_);
v_a_2651_ = lean_ctor_get(v___x_2601_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v___x_2601_);
if (v_isSharedCheck_2658_ == 0)
{
v___x_2653_ = v___x_2601_;
v_isShared_2654_ = v_isSharedCheck_2658_;
goto v_resetjp_2652_;
}
else
{
lean_inc(v_a_2651_);
lean_dec(v___x_2601_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2658_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
lean_object* v___x_2656_; 
if (v_isShared_2654_ == 0)
{
v___x_2656_ = v___x_2653_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v_a_2651_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
}
v___jp_2659_:
{
lean_object* v___x_2662_; uint8_t v___x_2663_; 
v___x_2662_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__5));
v___x_2663_ = lean_string_dec_eq(v_s_2559_, v___x_2662_);
if (v___x_2663_ == 0)
{
lean_object* v___x_2664_; uint8_t v___x_2665_; 
v___x_2664_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__6));
v___x_2665_ = lean_string_dec_eq(v_s_2559_, v___x_2664_);
if (v___x_2665_ == 0)
{
lean_object* v___x_2666_; uint8_t v___x_2667_; 
v___x_2666_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__7));
v___x_2667_ = lean_string_dec_eq(v_s_2559_, v___x_2666_);
if (v___x_2667_ == 0)
{
lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2671_; 
lean_dec_ref(v___y_2661_);
lean_dec(v_hints_2660_);
lean_del_object(v___x_2595_);
lean_dec(v_val_2593_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
v___x_2668_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__8));
v___x_2669_ = lean_string_append(v___x_2668_, v_s_2559_);
lean_dec_ref(v_s_2559_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 18);
lean_ctor_set(v___x_2590_, 0, v___x_2669_);
v___x_2671_ = v___x_2590_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v___x_2669_);
v___x_2671_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
lean_object* v___x_2673_; 
if (v_isShared_2583_ == 0)
{
lean_ctor_set_tag(v___x_2582_, 1);
lean_ctor_set(v___x_2582_, 0, v___x_2671_);
v___x_2673_ = v___x_2582_;
goto v_reusejp_2672_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v___x_2671_);
v___x_2673_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2672_;
}
v_reusejp_2672_:
{
return v___x_2673_;
}
}
}
else
{
uint8_t v___x_2676_; 
lean_del_object(v___x_2590_);
lean_del_object(v___x_2582_);
lean_dec_ref(v_s_2559_);
v___x_2676_ = 2;
v___y_2598_ = v_hints_2660_;
v_safety_2599_ = v___x_2676_;
v___y_2600_ = v___y_2661_;
goto v___jp_2597_;
}
}
else
{
uint8_t v___x_2677_; 
lean_del_object(v___x_2590_);
lean_del_object(v___x_2582_);
lean_dec_ref(v_s_2559_);
v___x_2677_ = 1;
v___y_2598_ = v_hints_2660_;
v_safety_2599_ = v___x_2677_;
v___y_2600_ = v___y_2661_;
goto v___jp_2597_;
}
}
else
{
uint8_t v___x_2678_; 
lean_del_object(v___x_2590_);
lean_del_object(v___x_2582_);
lean_dec_ref(v_s_2559_);
v___x_2678_ = 0;
v___y_2598_ = v_hints_2660_;
v_safety_2599_ = v___x_2678_;
v___y_2600_ = v___y_2661_;
goto v___jp_2597_;
}
}
}
}
else
{
lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2703_; 
lean_dec(v___x_2592_);
lean_dec(v_val_2588_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
lean_dec(v_val_2555_);
v___x_2699_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_2700_ = l_Nat_reprFast(v_a_2578_);
v___x_2701_ = lean_string_append(v___x_2699_, v___x_2700_);
lean_dec_ref(v___x_2700_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 18);
lean_ctor_set(v___x_2590_, 0, v___x_2701_);
v___x_2703_ = v___x_2590_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v___x_2701_);
v___x_2703_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
lean_object* v___x_2705_; 
if (v_isShared_2583_ == 0)
{
lean_ctor_set_tag(v___x_2582_, 1);
lean_ctor_set(v___x_2582_, 0, v___x_2703_);
v___x_2705_ = v___x_2582_;
goto v_reusejp_2704_;
}
else
{
lean_object* v_reuseFailAlloc_2706_; 
v_reuseFailAlloc_2706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2706_, 0, v___x_2703_);
v___x_2705_ = v_reuseFailAlloc_2706_;
goto v_reusejp_2704_;
}
v_reusejp_2704_:
{
return v___x_2705_;
}
}
}
}
}
else
{
lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2713_; 
lean_dec(v___x_2587_);
lean_dec(v_fst_2585_);
lean_dec(v_snd_2584_);
lean_dec(v_a_2578_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
lean_dec(v_val_2555_);
v___x_2709_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_2710_ = l_Nat_reprFast(v_a_2577_);
v___x_2711_ = lean_string_append(v___x_2709_, v___x_2710_);
lean_dec_ref(v___x_2710_);
if (v_isShared_2576_ == 0)
{
lean_ctor_set_tag(v___x_2575_, 18);
lean_ctor_set(v___x_2575_, 0, v___x_2711_);
v___x_2713_ = v___x_2575_;
goto v_reusejp_2712_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v___x_2711_);
v___x_2713_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2712_;
}
v_reusejp_2712_:
{
lean_object* v___x_2715_; 
if (v_isShared_2583_ == 0)
{
lean_ctor_set_tag(v___x_2582_, 1);
lean_ctor_set(v___x_2582_, 0, v___x_2713_);
v___x_2715_ = v___x_2582_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v___x_2713_);
v___x_2715_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
return v___x_2715_;
}
}
}
}
}
else
{
lean_object* v_a_2719_; lean_object* v___x_2721_; uint8_t v_isShared_2722_; uint8_t v_isSharedCheck_2726_; 
lean_dec(v_a_2578_);
lean_dec(v_a_2577_);
lean_del_object(v___x_2575_);
lean_dec(v_val_2573_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
lean_dec(v_val_2555_);
v_a_2719_ = lean_ctor_get(v___x_2579_, 0);
v_isSharedCheck_2726_ = !lean_is_exclusive(v___x_2579_);
if (v_isSharedCheck_2726_ == 0)
{
v___x_2721_ = v___x_2579_;
v_isShared_2722_ = v_isSharedCheck_2726_;
goto v_resetjp_2720_;
}
else
{
lean_inc(v_a_2719_);
lean_dec(v___x_2579_);
v___x_2721_ = lean_box(0);
v_isShared_2722_ = v_isSharedCheck_2726_;
goto v_resetjp_2720_;
}
v_resetjp_2720_:
{
lean_object* v___x_2724_; 
if (v_isShared_2722_ == 0)
{
v___x_2724_ = v___x_2721_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v_a_2719_);
v___x_2724_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
return v___x_2724_;
}
}
}
}
}
else
{
lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2732_; 
lean_dec(v___x_2572_);
lean_dec_ref(v_elems_2566_);
lean_dec_ref(v_s_2559_);
lean_dec(v_val_2555_);
lean_dec(v_mantissa_2549_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec_ref(v_a_2494_);
v___x_2728_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_2729_ = l_Nat_reprFast(v_a_2571_);
v___x_2730_ = lean_string_append(v___x_2728_, v___x_2729_);
lean_dec_ref(v___x_2729_);
if (v_isShared_2569_ == 0)
{
lean_ctor_set_tag(v___x_2568_, 18);
lean_ctor_set(v___x_2568_, 0, v___x_2730_);
v___x_2732_ = v___x_2568_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2730_);
v___x_2732_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
lean_object* v___x_2734_; 
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 0, v___x_2732_);
v___x_2734_ = v___x_2564_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v___x_2732_);
v___x_2734_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
return v___x_2734_;
}
}
}
}
}
else
{
lean_del_object(v___x_2564_);
lean_dec(v_val_2562_);
lean_dec_ref(v_s_2559_);
lean_dec(v_val_2555_);
lean_dec(v_mantissa_2549_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2511_;
}
}
}
else
{
lean_dec(v___x_2561_);
lean_dec_ref(v_s_2559_);
lean_dec(v_val_2555_);
lean_dec(v_mantissa_2549_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2511_;
}
}
else
{
lean_dec(v_val_2558_);
lean_dec(v_val_2555_);
lean_dec(v_mantissa_2549_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2508_;
}
}
else
{
lean_dec(v___x_2557_);
lean_dec(v_val_2555_);
lean_dec(v_mantissa_2549_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2508_;
}
}
else
{
lean_object* v___x_2739_; lean_object* v___x_2741_; 
lean_dec(v___x_2554_);
lean_dec(v_mantissa_2549_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
v___x_2739_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
if (v_isShared_2548_ == 0)
{
lean_ctor_set_tag(v___x_2547_, 1);
lean_ctor_set(v___x_2547_, 0, v___x_2739_);
v___x_2741_ = v___x_2547_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v___x_2739_);
v___x_2741_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
return v___x_2741_;
}
}
}
}
else
{
lean_dec(v_exponent_2550_);
lean_dec(v_mantissa_2549_);
lean_del_object(v___x_2547_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2505_;
}
}
}
else
{
lean_dec(v_val_2544_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2505_;
}
}
else
{
lean_dec(v___x_2543_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2505_;
}
}
}
else
{
lean_dec(v_exponent_2539_);
lean_dec(v_mantissa_2538_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2502_;
}
}
else
{
lean_dec(v_val_2536_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2502_;
}
}
else
{
lean_dec(v___x_2535_);
lean_dec_ref(v_elems_2533_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2502_;
}
}
else
{
lean_dec(v_val_2532_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2499_;
}
}
else
{
lean_dec(v___x_2531_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2499_;
}
}
}
else
{
lean_dec(v_exponent_2525_);
lean_dec(v_mantissa_2524_);
lean_dec_ref(v_a_2494_);
goto v___jp_2496_;
}
}
else
{
lean_dec(v_val_2522_);
lean_dec_ref(v_a_2494_);
goto v___jp_2496_;
}
}
else
{
lean_dec(v___x_2521_);
lean_dec_ref(v_a_2494_);
goto v___jp_2496_;
}
v___jp_2496_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2497_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2497_);
return v___x_2498_;
}
v___jp_2499_:
{
lean_object* v___x_2500_; lean_object* v___x_2501_; 
v___x_2500_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2500_);
return v___x_2501_;
}
v___jp_2502_:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2503_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
return v___x_2504_;
}
v___jp_2505_:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2506_);
return v___x_2507_;
}
v___jp_2508_:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2509_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2509_);
return v___x_2510_;
}
v___jp_2511_:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2512_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2513_, 0, v___x_2512_);
return v___x_2513_;
}
v___jp_2514_:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2515_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2516_, 0, v___x_2515_);
return v___x_2516_;
}
v___jp_2517_:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2518_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__1));
v___x_2519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2518_);
return v___x_2519_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___boxed(lean_object* v_data_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_){
_start:
{
lean_object* v_res_2747_; 
v_res_2747_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo(v_data_2744_, v_a_2745_);
lean_dec(v_data_2744_);
return v_res_2747_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo(lean_object* v_data_2751_, lean_object* v_a_2752_){
_start:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2769_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_2770_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2751_, v___x_2769_);
if (lean_obj_tag(v___x_2770_) == 1)
{
lean_object* v_val_2771_; 
v_val_2771_ = lean_ctor_get(v___x_2770_, 0);
lean_inc(v_val_2771_);
lean_dec_ref_known(v___x_2770_, 1);
if (lean_obj_tag(v_val_2771_) == 2)
{
lean_object* v_n_2772_; lean_object* v_mantissa_2773_; lean_object* v_exponent_2774_; lean_object* v_natZero_2775_; lean_object* v_intZero_2776_; uint8_t v_isNeg_2777_; 
v_n_2772_ = lean_ctor_get(v_val_2771_, 0);
lean_inc_ref(v_n_2772_);
lean_dec_ref_known(v_val_2771_, 1);
v_mantissa_2773_ = lean_ctor_get(v_n_2772_, 0);
lean_inc(v_mantissa_2773_);
v_exponent_2774_ = lean_ctor_get(v_n_2772_, 1);
lean_inc(v_exponent_2774_);
lean_dec_ref(v_n_2772_);
v_natZero_2775_ = lean_unsigned_to_nat(0u);
v_intZero_2776_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_2777_ = lean_int_dec_lt(v_mantissa_2773_, v_intZero_2776_);
if (v_isNeg_2777_ == 0)
{
uint8_t v___x_2778_; 
v___x_2778_ = lean_nat_dec_eq(v_exponent_2774_, v_natZero_2775_);
lean_dec(v_exponent_2774_);
if (v___x_2778_ == 0)
{
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2754_;
}
else
{
lean_object* v___x_2779_; lean_object* v___x_2780_; 
v___x_2779_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_2780_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2751_, v___x_2779_);
if (lean_obj_tag(v___x_2780_) == 1)
{
lean_object* v_val_2781_; 
v_val_2781_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_val_2781_);
lean_dec_ref_known(v___x_2780_, 1);
if (lean_obj_tag(v_val_2781_) == 4)
{
lean_object* v_elems_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; 
v_elems_2782_ = lean_ctor_get(v_val_2781_, 0);
lean_inc_ref(v_elems_2782_);
lean_dec_ref_known(v_val_2781_, 1);
v___x_2783_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_2784_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2751_, v___x_2783_);
if (lean_obj_tag(v___x_2784_) == 1)
{
lean_object* v_val_2785_; 
v_val_2785_ = lean_ctor_get(v___x_2784_, 0);
lean_inc(v_val_2785_);
lean_dec_ref_known(v___x_2784_, 1);
if (lean_obj_tag(v_val_2785_) == 2)
{
lean_object* v_n_2786_; lean_object* v_mantissa_2787_; lean_object* v_exponent_2788_; uint8_t v_isNeg_2789_; 
v_n_2786_ = lean_ctor_get(v_val_2785_, 0);
lean_inc_ref(v_n_2786_);
lean_dec_ref_known(v_val_2785_, 1);
v_mantissa_2787_ = lean_ctor_get(v_n_2786_, 0);
lean_inc(v_mantissa_2787_);
v_exponent_2788_ = lean_ctor_get(v_n_2786_, 1);
lean_inc(v_exponent_2788_);
lean_dec_ref(v_n_2786_);
v_isNeg_2789_ = lean_int_dec_lt(v_mantissa_2787_, v_intZero_2776_);
if (v_isNeg_2789_ == 0)
{
uint8_t v___x_2790_; 
v___x_2790_ = lean_nat_dec_eq(v_exponent_2788_, v_natZero_2775_);
lean_dec(v_exponent_2788_);
if (v___x_2790_ == 0)
{
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2760_;
}
else
{
lean_object* v___x_2791_; lean_object* v___x_2792_; 
v___x_2791_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__2));
v___x_2792_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2751_, v___x_2791_);
if (lean_obj_tag(v___x_2792_) == 1)
{
lean_object* v_val_2793_; 
v_val_2793_ = lean_ctor_get(v___x_2792_, 0);
lean_inc(v_val_2793_);
lean_dec_ref_known(v___x_2792_, 1);
if (lean_obj_tag(v_val_2793_) == 2)
{
lean_object* v_n_2794_; lean_object* v_mantissa_2795_; lean_object* v_exponent_2796_; uint8_t v_isNeg_2797_; 
v_n_2794_ = lean_ctor_get(v_val_2793_, 0);
lean_inc_ref(v_n_2794_);
lean_dec_ref_known(v_val_2793_, 1);
v_mantissa_2795_ = lean_ctor_get(v_n_2794_, 0);
lean_inc(v_mantissa_2795_);
v_exponent_2796_ = lean_ctor_get(v_n_2794_, 1);
lean_inc(v_exponent_2796_);
lean_dec_ref(v_n_2794_);
v_isNeg_2797_ = lean_int_dec_lt(v_mantissa_2795_, v_intZero_2776_);
if (v_isNeg_2797_ == 0)
{
uint8_t v___x_2798_; 
v___x_2798_ = lean_nat_dec_eq(v_exponent_2796_, v_natZero_2775_);
lean_dec(v_exponent_2796_);
if (v___x_2798_ == 0)
{
lean_dec(v_mantissa_2795_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2763_;
}
else
{
lean_object* v___x_2799_; lean_object* v___x_2800_; 
v___x_2799_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4));
v___x_2800_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2751_, v___x_2799_);
if (lean_obj_tag(v___x_2800_) == 1)
{
lean_object* v_val_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2934_; 
v_val_2801_ = lean_ctor_get(v___x_2800_, 0);
v_isSharedCheck_2934_ = !lean_is_exclusive(v___x_2800_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2803_ = v___x_2800_;
v_isShared_2804_ = v_isSharedCheck_2934_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_val_2801_);
lean_dec(v___x_2800_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2934_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
if (lean_obj_tag(v_val_2801_) == 4)
{
lean_object* v_elems_2805_; lean_object* v___x_2807_; uint8_t v_isShared_2808_; uint8_t v_isSharedCheck_2933_; 
v_elems_2805_ = lean_ctor_get(v_val_2801_, 0);
v_isSharedCheck_2933_ = !lean_is_exclusive(v_val_2801_);
if (v_isSharedCheck_2933_ == 0)
{
v___x_2807_ = v_val_2801_;
v_isShared_2808_ = v_isSharedCheck_2933_;
goto v_resetjp_2806_;
}
else
{
lean_inc(v_elems_2805_);
lean_dec(v_val_2801_);
v___x_2807_ = lean_box(0);
v_isShared_2808_ = v_isSharedCheck_2933_;
goto v_resetjp_2806_;
}
v_resetjp_2806_:
{
lean_object* v_nameMap_2809_; lean_object* v_a_2810_; lean_object* v___x_2811_; 
v_nameMap_2809_ = lean_ctor_get(v_a_2752_, 1);
v_a_2810_ = lean_nat_abs(v_mantissa_2773_);
lean_dec(v_mantissa_2773_);
v___x_2811_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_2809_, v_a_2810_);
if (lean_obj_tag(v___x_2811_) == 1)
{
lean_object* v_val_2812_; lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2923_; 
lean_dec(v_a_2810_);
lean_del_object(v___x_2807_);
lean_del_object(v___x_2803_);
v_val_2812_ = lean_ctor_get(v___x_2811_, 0);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2811_);
if (v_isSharedCheck_2923_ == 0)
{
v___x_2814_ = v___x_2811_;
v_isShared_2815_ = v_isSharedCheck_2923_;
goto v_resetjp_2813_;
}
else
{
lean_inc(v_val_2812_);
lean_dec(v___x_2811_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2923_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
lean_object* v_a_2816_; lean_object* v_a_2817_; lean_object* v___x_2818_; 
v_a_2816_ = lean_nat_abs(v_mantissa_2787_);
lean_dec(v_mantissa_2787_);
v_a_2817_ = lean_nat_abs(v_mantissa_2795_);
lean_dec(v_mantissa_2795_);
v___x_2818_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_2782_, v_a_2752_);
if (lean_obj_tag(v___x_2818_) == 0)
{
lean_object* v_a_2819_; lean_object* v___x_2821_; uint8_t v_isShared_2822_; uint8_t v_isSharedCheck_2914_; 
v_a_2819_ = lean_ctor_get(v___x_2818_, 0);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2821_ = v___x_2818_;
v_isShared_2822_ = v_isSharedCheck_2914_;
goto v_resetjp_2820_;
}
else
{
lean_inc(v_a_2819_);
lean_dec(v___x_2818_);
v___x_2821_ = lean_box(0);
v_isShared_2822_ = v_isSharedCheck_2914_;
goto v_resetjp_2820_;
}
v_resetjp_2820_:
{
lean_object* v_snd_2823_; lean_object* v_fst_2824_; lean_object* v_exprMap_2825_; lean_object* v___x_2826_; 
v_snd_2823_ = lean_ctor_get(v_a_2819_, 1);
lean_inc(v_snd_2823_);
v_fst_2824_ = lean_ctor_get(v_a_2819_, 0);
lean_inc(v_fst_2824_);
lean_dec(v_a_2819_);
v_exprMap_2825_ = lean_ctor_get(v_snd_2823_, 3);
v___x_2826_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_2825_, v_a_2816_);
if (lean_obj_tag(v___x_2826_) == 1)
{
lean_object* v_val_2827_; lean_object* v___x_2829_; uint8_t v_isShared_2830_; uint8_t v_isSharedCheck_2904_; 
lean_dec(v_a_2816_);
lean_del_object(v___x_2814_);
v_val_2827_ = lean_ctor_get(v___x_2826_, 0);
v_isSharedCheck_2904_ = !lean_is_exclusive(v___x_2826_);
if (v_isSharedCheck_2904_ == 0)
{
v___x_2829_ = v___x_2826_;
v_isShared_2830_ = v_isSharedCheck_2904_;
goto v_resetjp_2828_;
}
else
{
lean_inc(v_val_2827_);
lean_dec(v___x_2826_);
v___x_2829_ = lean_box(0);
v_isShared_2830_ = v_isSharedCheck_2904_;
goto v_resetjp_2828_;
}
v_resetjp_2828_:
{
lean_object* v___x_2831_; 
v___x_2831_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_2825_, v_a_2817_);
if (lean_obj_tag(v___x_2831_) == 1)
{
lean_object* v_val_2832_; lean_object* v___x_2834_; uint8_t v_isShared_2835_; uint8_t v_isSharedCheck_2894_; 
lean_del_object(v___x_2829_);
lean_del_object(v___x_2821_);
lean_dec(v_a_2817_);
v_val_2832_ = lean_ctor_get(v___x_2831_, 0);
v_isSharedCheck_2894_ = !lean_is_exclusive(v___x_2831_);
if (v_isSharedCheck_2894_ == 0)
{
v___x_2834_ = v___x_2831_;
v_isShared_2835_ = v_isSharedCheck_2894_;
goto v_resetjp_2833_;
}
else
{
lean_inc(v_val_2832_);
lean_dec(v___x_2831_);
v___x_2834_ = lean_box(0);
v_isShared_2835_ = v_isSharedCheck_2894_;
goto v_resetjp_2833_;
}
v_resetjp_2833_:
{
lean_object* v___x_2836_; 
v___x_2836_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_2805_, v_snd_2823_);
if (lean_obj_tag(v___x_2836_) == 0)
{
lean_object* v_a_2837_; lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2885_; 
v_a_2837_ = lean_ctor_get(v___x_2836_, 0);
v_isSharedCheck_2885_ = !lean_is_exclusive(v___x_2836_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2839_ = v___x_2836_;
v_isShared_2840_ = v_isSharedCheck_2885_;
goto v_resetjp_2838_;
}
else
{
lean_inc(v_a_2837_);
lean_dec(v___x_2836_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2885_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
lean_object* v_snd_2841_; lean_object* v_fst_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2884_; 
v_snd_2841_ = lean_ctor_get(v_a_2837_, 1);
v_fst_2842_ = lean_ctor_get(v_a_2837_, 0);
v_isSharedCheck_2884_ = !lean_is_exclusive(v_a_2837_);
if (v_isSharedCheck_2884_ == 0)
{
v___x_2844_ = v_a_2837_;
v_isShared_2845_ = v_isSharedCheck_2884_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_snd_2841_);
lean_inc(v_fst_2842_);
lean_dec(v_a_2837_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2884_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v_stream_2846_; lean_object* v_nameMap_2847_; lean_object* v_levelMap_2848_; lean_object* v_exprMap_2849_; lean_object* v_recursorRuleMap_2850_; lean_object* v_constMap_2851_; lean_object* v_constOrder_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2883_; 
v_stream_2846_ = lean_ctor_get(v_snd_2841_, 0);
v_nameMap_2847_ = lean_ctor_get(v_snd_2841_, 1);
v_levelMap_2848_ = lean_ctor_get(v_snd_2841_, 2);
v_exprMap_2849_ = lean_ctor_get(v_snd_2841_, 3);
v_recursorRuleMap_2850_ = lean_ctor_get(v_snd_2841_, 4);
v_constMap_2851_ = lean_ctor_get(v_snd_2841_, 5);
v_constOrder_2852_ = lean_ctor_get(v_snd_2841_, 6);
v_isSharedCheck_2883_ = !lean_is_exclusive(v_snd_2841_);
if (v_isSharedCheck_2883_ == 0)
{
v___x_2854_ = v_snd_2841_;
v_isShared_2855_ = v_isSharedCheck_2883_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_constOrder_2852_);
lean_inc(v_constMap_2851_);
lean_inc(v_recursorRuleMap_2850_);
lean_inc(v_exprMap_2849_);
lean_inc(v_levelMap_2848_);
lean_inc(v_nameMap_2847_);
lean_inc(v_stream_2846_);
lean_dec(v_snd_2841_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2883_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
uint8_t v___x_2856_; 
v___x_2856_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_2851_, v_val_2812_);
if (v___x_2856_ == 0)
{
lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2860_; 
lean_inc(v_val_2812_);
v___x_2857_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2857_, 0, v_val_2812_);
lean_ctor_set(v___x_2857_, 1, v_fst_2824_);
lean_ctor_set(v___x_2857_, 2, v_val_2827_);
v___x_2858_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2858_, 0, v___x_2857_);
lean_ctor_set(v___x_2858_, 1, v_val_2832_);
lean_ctor_set(v___x_2858_, 2, v_fst_2842_);
if (v_isShared_2835_ == 0)
{
lean_ctor_set_tag(v___x_2834_, 2);
lean_ctor_set(v___x_2834_, 0, v___x_2858_);
v___x_2860_ = v___x_2834_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v___x_2858_);
v___x_2860_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2865_; 
v___x_2861_ = lean_box(0);
lean_inc(v_val_2812_);
v___x_2862_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_2851_, v_val_2812_, v___x_2860_);
v___x_2863_ = lean_array_push(v_constOrder_2852_, v_val_2812_);
if (v_isShared_2855_ == 0)
{
lean_ctor_set(v___x_2854_, 6, v___x_2863_);
lean_ctor_set(v___x_2854_, 5, v___x_2862_);
v___x_2865_ = v___x_2854_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v_stream_2846_);
lean_ctor_set(v_reuseFailAlloc_2872_, 1, v_nameMap_2847_);
lean_ctor_set(v_reuseFailAlloc_2872_, 2, v_levelMap_2848_);
lean_ctor_set(v_reuseFailAlloc_2872_, 3, v_exprMap_2849_);
lean_ctor_set(v_reuseFailAlloc_2872_, 4, v_recursorRuleMap_2850_);
lean_ctor_set(v_reuseFailAlloc_2872_, 5, v___x_2862_);
lean_ctor_set(v_reuseFailAlloc_2872_, 6, v___x_2863_);
v___x_2865_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
lean_object* v___x_2867_; 
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 1, v___x_2865_);
lean_ctor_set(v___x_2844_, 0, v___x_2861_);
v___x_2867_ = v___x_2844_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v___x_2861_);
lean_ctor_set(v_reuseFailAlloc_2871_, 1, v___x_2865_);
v___x_2867_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
lean_object* v___x_2869_; 
if (v_isShared_2840_ == 0)
{
lean_ctor_set(v___x_2839_, 0, v___x_2867_);
v___x_2869_ = v___x_2839_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v___x_2867_);
v___x_2869_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
return v___x_2869_;
}
}
}
}
}
else
{
lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2878_; 
lean_del_object(v___x_2854_);
lean_dec_ref(v_constOrder_2852_);
lean_dec_ref(v_constMap_2851_);
lean_dec_ref(v_recursorRuleMap_2850_);
lean_dec_ref(v_exprMap_2849_);
lean_dec_ref(v_levelMap_2848_);
lean_dec_ref(v_nameMap_2847_);
lean_dec_ref(v_stream_2846_);
lean_del_object(v___x_2844_);
lean_dec(v_fst_2842_);
lean_dec(v_val_2832_);
lean_dec(v_val_2827_);
lean_dec(v_fst_2824_);
v___x_2874_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_2875_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_2812_, v___x_2856_);
v___x_2876_ = lean_string_append(v___x_2874_, v___x_2875_);
lean_dec_ref(v___x_2875_);
if (v_isShared_2835_ == 0)
{
lean_ctor_set_tag(v___x_2834_, 18);
lean_ctor_set(v___x_2834_, 0, v___x_2876_);
v___x_2878_ = v___x_2834_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v___x_2876_);
v___x_2878_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v___x_2880_; 
if (v_isShared_2840_ == 0)
{
lean_ctor_set_tag(v___x_2839_, 1);
lean_ctor_set(v___x_2839_, 0, v___x_2878_);
v___x_2880_ = v___x_2839_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2878_);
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
}
else
{
lean_object* v_a_2886_; lean_object* v___x_2888_; uint8_t v_isShared_2889_; uint8_t v_isSharedCheck_2893_; 
lean_del_object(v___x_2834_);
lean_dec(v_val_2832_);
lean_dec(v_val_2827_);
lean_dec(v_fst_2824_);
lean_dec(v_val_2812_);
v_a_2886_ = lean_ctor_get(v___x_2836_, 0);
v_isSharedCheck_2893_ = !lean_is_exclusive(v___x_2836_);
if (v_isSharedCheck_2893_ == 0)
{
v___x_2888_ = v___x_2836_;
v_isShared_2889_ = v_isSharedCheck_2893_;
goto v_resetjp_2887_;
}
else
{
lean_inc(v_a_2886_);
lean_dec(v___x_2836_);
v___x_2888_ = lean_box(0);
v_isShared_2889_ = v_isSharedCheck_2893_;
goto v_resetjp_2887_;
}
v_resetjp_2887_:
{
lean_object* v___x_2891_; 
if (v_isShared_2889_ == 0)
{
v___x_2891_ = v___x_2888_;
goto v_reusejp_2890_;
}
else
{
lean_object* v_reuseFailAlloc_2892_; 
v_reuseFailAlloc_2892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2892_, 0, v_a_2886_);
v___x_2891_ = v_reuseFailAlloc_2892_;
goto v_reusejp_2890_;
}
v_reusejp_2890_:
{
return v___x_2891_;
}
}
}
}
}
else
{
lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2899_; 
lean_dec(v___x_2831_);
lean_dec(v_val_2827_);
lean_dec(v_fst_2824_);
lean_dec(v_snd_2823_);
lean_dec(v_val_2812_);
lean_dec_ref(v_elems_2805_);
v___x_2895_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_2896_ = l_Nat_reprFast(v_a_2817_);
v___x_2897_ = lean_string_append(v___x_2895_, v___x_2896_);
lean_dec_ref(v___x_2896_);
if (v_isShared_2830_ == 0)
{
lean_ctor_set_tag(v___x_2829_, 18);
lean_ctor_set(v___x_2829_, 0, v___x_2897_);
v___x_2899_ = v___x_2829_;
goto v_reusejp_2898_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v___x_2897_);
v___x_2899_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2898_;
}
v_reusejp_2898_:
{
lean_object* v___x_2901_; 
if (v_isShared_2822_ == 0)
{
lean_ctor_set_tag(v___x_2821_, 1);
lean_ctor_set(v___x_2821_, 0, v___x_2899_);
v___x_2901_ = v___x_2821_;
goto v_reusejp_2900_;
}
else
{
lean_object* v_reuseFailAlloc_2902_; 
v_reuseFailAlloc_2902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2902_, 0, v___x_2899_);
v___x_2901_ = v_reuseFailAlloc_2902_;
goto v_reusejp_2900_;
}
v_reusejp_2900_:
{
return v___x_2901_;
}
}
}
}
}
else
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2909_; 
lean_dec(v___x_2826_);
lean_dec(v_fst_2824_);
lean_dec(v_snd_2823_);
lean_dec(v_a_2817_);
lean_dec(v_val_2812_);
lean_dec_ref(v_elems_2805_);
v___x_2905_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_2906_ = l_Nat_reprFast(v_a_2816_);
v___x_2907_ = lean_string_append(v___x_2905_, v___x_2906_);
lean_dec_ref(v___x_2906_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set_tag(v___x_2814_, 18);
lean_ctor_set(v___x_2814_, 0, v___x_2907_);
v___x_2909_ = v___x_2814_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v___x_2907_);
v___x_2909_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
lean_object* v___x_2911_; 
if (v_isShared_2822_ == 0)
{
lean_ctor_set_tag(v___x_2821_, 1);
lean_ctor_set(v___x_2821_, 0, v___x_2909_);
v___x_2911_ = v___x_2821_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v___x_2909_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
}
}
else
{
lean_object* v_a_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2922_; 
lean_dec(v_a_2817_);
lean_dec(v_a_2816_);
lean_del_object(v___x_2814_);
lean_dec(v_val_2812_);
lean_dec_ref(v_elems_2805_);
v_a_2915_ = lean_ctor_get(v___x_2818_, 0);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2917_ = v___x_2818_;
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_a_2915_);
lean_dec(v___x_2818_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v___x_2920_; 
if (v_isShared_2918_ == 0)
{
v___x_2920_ = v___x_2917_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v_a_2915_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
return v___x_2920_;
}
}
}
}
}
else
{
lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2928_; 
lean_dec(v___x_2811_);
lean_dec_ref(v_elems_2805_);
lean_dec(v_mantissa_2795_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec_ref(v_a_2752_);
v___x_2924_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_2925_ = l_Nat_reprFast(v_a_2810_);
v___x_2926_ = lean_string_append(v___x_2924_, v___x_2925_);
lean_dec_ref(v___x_2925_);
if (v_isShared_2808_ == 0)
{
lean_ctor_set_tag(v___x_2807_, 18);
lean_ctor_set(v___x_2807_, 0, v___x_2926_);
v___x_2928_ = v___x_2807_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v___x_2926_);
v___x_2928_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2930_; 
if (v_isShared_2804_ == 0)
{
lean_ctor_set(v___x_2803_, 0, v___x_2928_);
v___x_2930_ = v___x_2803_;
goto v_reusejp_2929_;
}
else
{
lean_object* v_reuseFailAlloc_2931_; 
v_reuseFailAlloc_2931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2931_, 0, v___x_2928_);
v___x_2930_ = v_reuseFailAlloc_2931_;
goto v_reusejp_2929_;
}
v_reusejp_2929_:
{
return v___x_2930_;
}
}
}
}
}
else
{
lean_del_object(v___x_2803_);
lean_dec(v_val_2801_);
lean_dec(v_mantissa_2795_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2766_;
}
}
}
else
{
lean_dec(v___x_2800_);
lean_dec(v_mantissa_2795_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2766_;
}
}
}
else
{
lean_dec(v_exponent_2796_);
lean_dec(v_mantissa_2795_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2763_;
}
}
else
{
lean_dec(v_val_2793_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2763_;
}
}
else
{
lean_dec(v___x_2792_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2763_;
}
}
}
else
{
lean_dec(v_exponent_2788_);
lean_dec(v_mantissa_2787_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2760_;
}
}
else
{
lean_dec(v_val_2785_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2760_;
}
}
else
{
lean_dec(v___x_2784_);
lean_dec_ref(v_elems_2782_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2760_;
}
}
else
{
lean_dec(v_val_2781_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2757_;
}
}
else
{
lean_dec(v___x_2780_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2757_;
}
}
}
else
{
lean_dec(v_exponent_2774_);
lean_dec(v_mantissa_2773_);
lean_dec_ref(v_a_2752_);
goto v___jp_2754_;
}
}
else
{
lean_dec(v_val_2771_);
lean_dec_ref(v_a_2752_);
goto v___jp_2754_;
}
}
else
{
lean_dec(v___x_2770_);
lean_dec_ref(v_a_2752_);
goto v___jp_2754_;
}
v___jp_2754_:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2755_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1));
v___x_2756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2755_);
return v___x_2756_;
}
v___jp_2757_:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2758_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1));
v___x_2759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2758_);
return v___x_2759_;
}
v___jp_2760_:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; 
v___x_2761_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1));
v___x_2762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2762_, 0, v___x_2761_);
return v___x_2762_;
}
v___jp_2763_:
{
lean_object* v___x_2764_; lean_object* v___x_2765_; 
v___x_2764_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1));
v___x_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2765_, 0, v___x_2764_);
return v___x_2765_;
}
v___jp_2766_:
{
lean_object* v___x_2767_; lean_object* v___x_2768_; 
v___x_2767_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___closed__1));
v___x_2768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2768_, 0, v___x_2767_);
return v___x_2768_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo___boxed(lean_object* v_data_2935_, lean_object* v_a_2936_, lean_object* v_a_2937_){
_start:
{
lean_object* v_res_2938_; 
v_res_2938_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo(v_data_2935_, v_a_2936_);
lean_dec(v_data_2935_);
return v_res_2938_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo(lean_object* v_data_2942_, lean_object* v_a_2943_){
_start:
{
lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2960_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_2961_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2942_, v___x_2960_);
if (lean_obj_tag(v___x_2961_) == 1)
{
lean_object* v_val_2962_; 
v_val_2962_ = lean_ctor_get(v___x_2961_, 0);
lean_inc(v_val_2962_);
lean_dec_ref_known(v___x_2961_, 1);
if (lean_obj_tag(v_val_2962_) == 2)
{
lean_object* v_n_2963_; lean_object* v_mantissa_2964_; lean_object* v_exponent_2965_; lean_object* v_natZero_2966_; lean_object* v_intZero_2967_; uint8_t v_isNeg_2968_; 
v_n_2963_ = lean_ctor_get(v_val_2962_, 0);
lean_inc_ref(v_n_2963_);
lean_dec_ref_known(v_val_2962_, 1);
v_mantissa_2964_ = lean_ctor_get(v_n_2963_, 0);
lean_inc(v_mantissa_2964_);
v_exponent_2965_ = lean_ctor_get(v_n_2963_, 1);
lean_inc(v_exponent_2965_);
lean_dec_ref(v_n_2963_);
v_natZero_2966_ = lean_unsigned_to_nat(0u);
v_intZero_2967_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_2968_ = lean_int_dec_lt(v_mantissa_2964_, v_intZero_2967_);
if (v_isNeg_2968_ == 0)
{
uint8_t v___x_2969_; 
v___x_2969_ = lean_nat_dec_eq(v_exponent_2965_, v_natZero_2966_);
lean_dec(v_exponent_2965_);
if (v___x_2969_ == 0)
{
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2957_;
}
else
{
lean_object* v___x_2970_; lean_object* v___x_2971_; 
v___x_2970_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_2971_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2942_, v___x_2970_);
if (lean_obj_tag(v___x_2971_) == 1)
{
lean_object* v_val_2972_; 
v_val_2972_ = lean_ctor_get(v___x_2971_, 0);
lean_inc(v_val_2972_);
lean_dec_ref_known(v___x_2971_, 1);
if (lean_obj_tag(v_val_2972_) == 4)
{
lean_object* v_elems_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; 
v_elems_2973_ = lean_ctor_get(v_val_2972_, 0);
lean_inc_ref(v_elems_2973_);
lean_dec_ref_known(v_val_2972_, 1);
v___x_2974_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_2975_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2942_, v___x_2974_);
if (lean_obj_tag(v___x_2975_) == 1)
{
lean_object* v_val_2976_; 
v_val_2976_ = lean_ctor_get(v___x_2975_, 0);
lean_inc(v_val_2976_);
lean_dec_ref_known(v___x_2975_, 1);
if (lean_obj_tag(v_val_2976_) == 2)
{
lean_object* v_n_2977_; lean_object* v_mantissa_2978_; lean_object* v_exponent_2979_; uint8_t v_isNeg_2980_; 
v_n_2977_ = lean_ctor_get(v_val_2976_, 0);
lean_inc_ref(v_n_2977_);
lean_dec_ref_known(v_val_2976_, 1);
v_mantissa_2978_ = lean_ctor_get(v_n_2977_, 0);
lean_inc(v_mantissa_2978_);
v_exponent_2979_ = lean_ctor_get(v_n_2977_, 1);
lean_inc(v_exponent_2979_);
lean_dec_ref(v_n_2977_);
v_isNeg_2980_ = lean_int_dec_lt(v_mantissa_2978_, v_intZero_2967_);
if (v_isNeg_2980_ == 0)
{
uint8_t v___x_2981_; 
v___x_2981_ = lean_nat_dec_eq(v_exponent_2979_, v_natZero_2966_);
lean_dec(v_exponent_2979_);
if (v___x_2981_ == 0)
{
lean_dec(v_mantissa_2978_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2951_;
}
else
{
lean_object* v___x_2982_; lean_object* v___x_2983_; 
v___x_2982_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE___closed__2));
v___x_2983_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2942_, v___x_2982_);
if (lean_obj_tag(v___x_2983_) == 1)
{
lean_object* v_val_2984_; 
v_val_2984_ = lean_ctor_get(v___x_2983_, 0);
lean_inc(v_val_2984_);
lean_dec_ref_known(v___x_2983_, 1);
if (lean_obj_tag(v_val_2984_) == 2)
{
lean_object* v_n_2985_; lean_object* v_mantissa_2986_; lean_object* v_exponent_2987_; uint8_t v_isNeg_2988_; 
v_n_2985_ = lean_ctor_get(v_val_2984_, 0);
lean_inc_ref(v_n_2985_);
lean_dec_ref_known(v_val_2984_, 1);
v_mantissa_2986_ = lean_ctor_get(v_n_2985_, 0);
lean_inc(v_mantissa_2986_);
v_exponent_2987_ = lean_ctor_get(v_n_2985_, 1);
lean_inc(v_exponent_2987_);
lean_dec_ref(v_n_2985_);
v_isNeg_2988_ = lean_int_dec_lt(v_mantissa_2986_, v_intZero_2967_);
if (v_isNeg_2988_ == 0)
{
uint8_t v___x_2989_; 
v___x_2989_ = lean_nat_dec_eq(v_exponent_2987_, v_natZero_2966_);
lean_dec(v_exponent_2987_);
if (v___x_2989_ == 0)
{
lean_dec(v_mantissa_2986_);
lean_dec(v_mantissa_2978_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2948_;
}
else
{
lean_object* v_a_2990_; lean_object* v_a_2991_; lean_object* v_a_2992_; uint8_t v_b_2994_; lean_object* v___x_3128_; lean_object* v___x_3129_; 
v_a_2990_ = lean_nat_abs(v_mantissa_2964_);
lean_dec(v_mantissa_2964_);
v_a_2991_ = lean_nat_abs(v_mantissa_2978_);
lean_dec(v_mantissa_2978_);
v_a_2992_ = lean_nat_abs(v_mantissa_2986_);
lean_dec(v_mantissa_2986_);
v___x_3128_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3));
v___x_3129_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2942_, v___x_3128_);
if (lean_obj_tag(v___x_3129_) == 0)
{
v_b_2994_ = v_isNeg_2988_;
goto v___jp_2993_;
}
else
{
lean_object* v_val_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3139_; 
v_val_3130_ = lean_ctor_get(v___x_3129_, 0);
v_isSharedCheck_3139_ = !lean_is_exclusive(v___x_3129_);
if (v_isSharedCheck_3139_ == 0)
{
v___x_3132_ = v___x_3129_;
v_isShared_3133_ = v_isSharedCheck_3139_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_val_3130_);
lean_dec(v___x_3129_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3139_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
if (lean_obj_tag(v_val_3130_) == 1)
{
uint8_t v_b_3134_; 
lean_del_object(v___x_3132_);
v_b_3134_ = lean_ctor_get_uint8(v_val_3130_, 0);
lean_dec_ref_known(v_val_3130_, 0);
v_b_2994_ = v_b_3134_;
goto v___jp_2993_;
}
else
{
lean_object* v___x_3135_; lean_object* v___x_3137_; 
lean_dec(v_val_3130_);
lean_dec(v_a_2992_);
lean_dec(v_a_2991_);
lean_dec(v_a_2990_);
lean_dec_ref(v_elems_2973_);
lean_dec_ref(v_a_2943_);
v___x_3135_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__1));
if (v_isShared_3133_ == 0)
{
lean_ctor_set(v___x_3132_, 0, v___x_3135_);
v___x_3137_ = v___x_3132_;
goto v_reusejp_3136_;
}
else
{
lean_object* v_reuseFailAlloc_3138_; 
v_reuseFailAlloc_3138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3138_, 0, v___x_3135_);
v___x_3137_ = v_reuseFailAlloc_3138_;
goto v_reusejp_3136_;
}
v_reusejp_3136_:
{
return v___x_3137_;
}
}
}
}
v___jp_2993_:
{
lean_object* v___x_2995_; lean_object* v___x_2996_; 
v___x_2995_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4));
v___x_2996_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_2942_, v___x_2995_);
if (lean_obj_tag(v___x_2996_) == 1)
{
lean_object* v_val_2997_; lean_object* v___x_2999_; uint8_t v_isShared_3000_; uint8_t v_isSharedCheck_3127_; 
v_val_2997_ = lean_ctor_get(v___x_2996_, 0);
v_isSharedCheck_3127_ = !lean_is_exclusive(v___x_2996_);
if (v_isSharedCheck_3127_ == 0)
{
v___x_2999_ = v___x_2996_;
v_isShared_3000_ = v_isSharedCheck_3127_;
goto v_resetjp_2998_;
}
else
{
lean_inc(v_val_2997_);
lean_dec(v___x_2996_);
v___x_2999_ = lean_box(0);
v_isShared_3000_ = v_isSharedCheck_3127_;
goto v_resetjp_2998_;
}
v_resetjp_2998_:
{
if (lean_obj_tag(v_val_2997_) == 4)
{
lean_object* v_elems_3001_; lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3126_; 
v_elems_3001_ = lean_ctor_get(v_val_2997_, 0);
v_isSharedCheck_3126_ = !lean_is_exclusive(v_val_2997_);
if (v_isSharedCheck_3126_ == 0)
{
v___x_3003_ = v_val_2997_;
v_isShared_3004_ = v_isSharedCheck_3126_;
goto v_resetjp_3002_;
}
else
{
lean_inc(v_elems_3001_);
lean_dec(v_val_2997_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3126_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
lean_object* v_nameMap_3005_; lean_object* v___x_3006_; 
v_nameMap_3005_ = lean_ctor_get(v_a_2943_, 1);
v___x_3006_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_3005_, v_a_2990_);
if (lean_obj_tag(v___x_3006_) == 1)
{
lean_object* v_val_3007_; lean_object* v___x_3009_; uint8_t v_isShared_3010_; uint8_t v_isSharedCheck_3116_; 
lean_del_object(v___x_3003_);
lean_del_object(v___x_2999_);
lean_dec(v_a_2990_);
v_val_3007_ = lean_ctor_get(v___x_3006_, 0);
v_isSharedCheck_3116_ = !lean_is_exclusive(v___x_3006_);
if (v_isSharedCheck_3116_ == 0)
{
v___x_3009_ = v___x_3006_;
v_isShared_3010_ = v_isSharedCheck_3116_;
goto v_resetjp_3008_;
}
else
{
lean_inc(v_val_3007_);
lean_dec(v___x_3006_);
v___x_3009_ = lean_box(0);
v_isShared_3010_ = v_isSharedCheck_3116_;
goto v_resetjp_3008_;
}
v_resetjp_3008_:
{
lean_object* v___x_3011_; 
v___x_3011_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_2973_, v_a_2943_);
if (lean_obj_tag(v___x_3011_) == 0)
{
lean_object* v_a_3012_; lean_object* v___x_3014_; uint8_t v_isShared_3015_; uint8_t v_isSharedCheck_3107_; 
v_a_3012_ = lean_ctor_get(v___x_3011_, 0);
v_isSharedCheck_3107_ = !lean_is_exclusive(v___x_3011_);
if (v_isSharedCheck_3107_ == 0)
{
v___x_3014_ = v___x_3011_;
v_isShared_3015_ = v_isSharedCheck_3107_;
goto v_resetjp_3013_;
}
else
{
lean_inc(v_a_3012_);
lean_dec(v___x_3011_);
v___x_3014_ = lean_box(0);
v_isShared_3015_ = v_isSharedCheck_3107_;
goto v_resetjp_3013_;
}
v_resetjp_3013_:
{
lean_object* v_snd_3016_; lean_object* v_fst_3017_; lean_object* v_exprMap_3018_; lean_object* v___x_3019_; 
v_snd_3016_ = lean_ctor_get(v_a_3012_, 1);
lean_inc(v_snd_3016_);
v_fst_3017_ = lean_ctor_get(v_a_3012_, 0);
lean_inc(v_fst_3017_);
lean_dec(v_a_3012_);
v_exprMap_3018_ = lean_ctor_get(v_snd_3016_, 3);
v___x_3019_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_3018_, v_a_2991_);
if (lean_obj_tag(v___x_3019_) == 1)
{
lean_object* v_val_3020_; lean_object* v___x_3022_; uint8_t v_isShared_3023_; uint8_t v_isSharedCheck_3097_; 
lean_del_object(v___x_3009_);
lean_dec(v_a_2991_);
v_val_3020_ = lean_ctor_get(v___x_3019_, 0);
v_isSharedCheck_3097_ = !lean_is_exclusive(v___x_3019_);
if (v_isSharedCheck_3097_ == 0)
{
v___x_3022_ = v___x_3019_;
v_isShared_3023_ = v_isSharedCheck_3097_;
goto v_resetjp_3021_;
}
else
{
lean_inc(v_val_3020_);
lean_dec(v___x_3019_);
v___x_3022_ = lean_box(0);
v_isShared_3023_ = v_isSharedCheck_3097_;
goto v_resetjp_3021_;
}
v_resetjp_3021_:
{
lean_object* v___x_3024_; 
v___x_3024_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_3018_, v_a_2992_);
if (lean_obj_tag(v___x_3024_) == 1)
{
lean_object* v_val_3025_; lean_object* v___x_3027_; uint8_t v_isShared_3028_; uint8_t v_isSharedCheck_3087_; 
lean_del_object(v___x_3022_);
lean_del_object(v___x_3014_);
lean_dec(v_a_2992_);
v_val_3025_ = lean_ctor_get(v___x_3024_, 0);
v_isSharedCheck_3087_ = !lean_is_exclusive(v___x_3024_);
if (v_isSharedCheck_3087_ == 0)
{
v___x_3027_ = v___x_3024_;
v_isShared_3028_ = v_isSharedCheck_3087_;
goto v_resetjp_3026_;
}
else
{
lean_inc(v_val_3025_);
lean_dec(v___x_3024_);
v___x_3027_ = lean_box(0);
v_isShared_3028_ = v_isSharedCheck_3087_;
goto v_resetjp_3026_;
}
v_resetjp_3026_:
{
lean_object* v___x_3029_; 
v___x_3029_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3001_, v_snd_3016_);
if (lean_obj_tag(v___x_3029_) == 0)
{
lean_object* v_a_3030_; lean_object* v___x_3032_; uint8_t v_isShared_3033_; uint8_t v_isSharedCheck_3078_; 
v_a_3030_ = lean_ctor_get(v___x_3029_, 0);
v_isSharedCheck_3078_ = !lean_is_exclusive(v___x_3029_);
if (v_isSharedCheck_3078_ == 0)
{
v___x_3032_ = v___x_3029_;
v_isShared_3033_ = v_isSharedCheck_3078_;
goto v_resetjp_3031_;
}
else
{
lean_inc(v_a_3030_);
lean_dec(v___x_3029_);
v___x_3032_ = lean_box(0);
v_isShared_3033_ = v_isSharedCheck_3078_;
goto v_resetjp_3031_;
}
v_resetjp_3031_:
{
lean_object* v_snd_3034_; lean_object* v_fst_3035_; lean_object* v___x_3037_; uint8_t v_isShared_3038_; uint8_t v_isSharedCheck_3077_; 
v_snd_3034_ = lean_ctor_get(v_a_3030_, 1);
v_fst_3035_ = lean_ctor_get(v_a_3030_, 0);
v_isSharedCheck_3077_ = !lean_is_exclusive(v_a_3030_);
if (v_isSharedCheck_3077_ == 0)
{
v___x_3037_ = v_a_3030_;
v_isShared_3038_ = v_isSharedCheck_3077_;
goto v_resetjp_3036_;
}
else
{
lean_inc(v_snd_3034_);
lean_inc(v_fst_3035_);
lean_dec(v_a_3030_);
v___x_3037_ = lean_box(0);
v_isShared_3038_ = v_isSharedCheck_3077_;
goto v_resetjp_3036_;
}
v_resetjp_3036_:
{
lean_object* v_stream_3039_; lean_object* v_nameMap_3040_; lean_object* v_levelMap_3041_; lean_object* v_exprMap_3042_; lean_object* v_recursorRuleMap_3043_; lean_object* v_constMap_3044_; lean_object* v_constOrder_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3076_; 
v_stream_3039_ = lean_ctor_get(v_snd_3034_, 0);
v_nameMap_3040_ = lean_ctor_get(v_snd_3034_, 1);
v_levelMap_3041_ = lean_ctor_get(v_snd_3034_, 2);
v_exprMap_3042_ = lean_ctor_get(v_snd_3034_, 3);
v_recursorRuleMap_3043_ = lean_ctor_get(v_snd_3034_, 4);
v_constMap_3044_ = lean_ctor_get(v_snd_3034_, 5);
v_constOrder_3045_ = lean_ctor_get(v_snd_3034_, 6);
v_isSharedCheck_3076_ = !lean_is_exclusive(v_snd_3034_);
if (v_isSharedCheck_3076_ == 0)
{
v___x_3047_ = v_snd_3034_;
v_isShared_3048_ = v_isSharedCheck_3076_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_constOrder_3045_);
lean_inc(v_constMap_3044_);
lean_inc(v_recursorRuleMap_3043_);
lean_inc(v_exprMap_3042_);
lean_inc(v_levelMap_3041_);
lean_inc(v_nameMap_3040_);
lean_inc(v_stream_3039_);
lean_dec(v_snd_3034_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3076_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
uint8_t v___x_3049_; 
v___x_3049_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_3044_, v_val_3007_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3053_; 
lean_inc(v_val_3007_);
v___x_3050_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3050_, 0, v_val_3007_);
lean_ctor_set(v___x_3050_, 1, v_fst_3017_);
lean_ctor_set(v___x_3050_, 2, v_val_3020_);
v___x_3051_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3051_, 0, v___x_3050_);
lean_ctor_set(v___x_3051_, 1, v_val_3025_);
lean_ctor_set(v___x_3051_, 2, v_fst_3035_);
lean_ctor_set_uint8(v___x_3051_, sizeof(void*)*3, v_b_2994_);
if (v_isShared_3028_ == 0)
{
lean_ctor_set_tag(v___x_3027_, 3);
lean_ctor_set(v___x_3027_, 0, v___x_3051_);
v___x_3053_ = v___x_3027_;
goto v_reusejp_3052_;
}
else
{
lean_object* v_reuseFailAlloc_3066_; 
v_reuseFailAlloc_3066_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3066_, 0, v___x_3051_);
v___x_3053_ = v_reuseFailAlloc_3066_;
goto v_reusejp_3052_;
}
v_reusejp_3052_:
{
lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3058_; 
v___x_3054_ = lean_box(0);
lean_inc(v_val_3007_);
v___x_3055_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_3044_, v_val_3007_, v___x_3053_);
v___x_3056_ = lean_array_push(v_constOrder_3045_, v_val_3007_);
if (v_isShared_3048_ == 0)
{
lean_ctor_set(v___x_3047_, 6, v___x_3056_);
lean_ctor_set(v___x_3047_, 5, v___x_3055_);
v___x_3058_ = v___x_3047_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v_stream_3039_);
lean_ctor_set(v_reuseFailAlloc_3065_, 1, v_nameMap_3040_);
lean_ctor_set(v_reuseFailAlloc_3065_, 2, v_levelMap_3041_);
lean_ctor_set(v_reuseFailAlloc_3065_, 3, v_exprMap_3042_);
lean_ctor_set(v_reuseFailAlloc_3065_, 4, v_recursorRuleMap_3043_);
lean_ctor_set(v_reuseFailAlloc_3065_, 5, v___x_3055_);
lean_ctor_set(v_reuseFailAlloc_3065_, 6, v___x_3056_);
v___x_3058_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
lean_object* v___x_3060_; 
if (v_isShared_3038_ == 0)
{
lean_ctor_set(v___x_3037_, 1, v___x_3058_);
lean_ctor_set(v___x_3037_, 0, v___x_3054_);
v___x_3060_ = v___x_3037_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v___x_3054_);
lean_ctor_set(v_reuseFailAlloc_3064_, 1, v___x_3058_);
v___x_3060_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
lean_object* v___x_3062_; 
if (v_isShared_3033_ == 0)
{
lean_ctor_set(v___x_3032_, 0, v___x_3060_);
v___x_3062_ = v___x_3032_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3063_; 
v_reuseFailAlloc_3063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3063_, 0, v___x_3060_);
v___x_3062_ = v_reuseFailAlloc_3063_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
return v___x_3062_;
}
}
}
}
}
else
{
lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3071_; 
lean_del_object(v___x_3047_);
lean_dec_ref(v_constOrder_3045_);
lean_dec_ref(v_constMap_3044_);
lean_dec_ref(v_recursorRuleMap_3043_);
lean_dec_ref(v_exprMap_3042_);
lean_dec_ref(v_levelMap_3041_);
lean_dec_ref(v_nameMap_3040_);
lean_dec_ref(v_stream_3039_);
lean_del_object(v___x_3037_);
lean_dec(v_fst_3035_);
lean_dec(v_val_3025_);
lean_dec(v_val_3020_);
lean_dec(v_fst_3017_);
v___x_3067_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_3068_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3007_, v___x_3049_);
v___x_3069_ = lean_string_append(v___x_3067_, v___x_3068_);
lean_dec_ref(v___x_3068_);
if (v_isShared_3028_ == 0)
{
lean_ctor_set_tag(v___x_3027_, 18);
lean_ctor_set(v___x_3027_, 0, v___x_3069_);
v___x_3071_ = v___x_3027_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3075_; 
v_reuseFailAlloc_3075_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3075_, 0, v___x_3069_);
v___x_3071_ = v_reuseFailAlloc_3075_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
lean_object* v___x_3073_; 
if (v_isShared_3033_ == 0)
{
lean_ctor_set_tag(v___x_3032_, 1);
lean_ctor_set(v___x_3032_, 0, v___x_3071_);
v___x_3073_ = v___x_3032_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v___x_3071_);
v___x_3073_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
return v___x_3073_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3079_; lean_object* v___x_3081_; uint8_t v_isShared_3082_; uint8_t v_isSharedCheck_3086_; 
lean_del_object(v___x_3027_);
lean_dec(v_val_3025_);
lean_dec(v_val_3020_);
lean_dec(v_fst_3017_);
lean_dec(v_val_3007_);
v_a_3079_ = lean_ctor_get(v___x_3029_, 0);
v_isSharedCheck_3086_ = !lean_is_exclusive(v___x_3029_);
if (v_isSharedCheck_3086_ == 0)
{
v___x_3081_ = v___x_3029_;
v_isShared_3082_ = v_isSharedCheck_3086_;
goto v_resetjp_3080_;
}
else
{
lean_inc(v_a_3079_);
lean_dec(v___x_3029_);
v___x_3081_ = lean_box(0);
v_isShared_3082_ = v_isSharedCheck_3086_;
goto v_resetjp_3080_;
}
v_resetjp_3080_:
{
lean_object* v___x_3084_; 
if (v_isShared_3082_ == 0)
{
v___x_3084_ = v___x_3081_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3085_; 
v_reuseFailAlloc_3085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3085_, 0, v_a_3079_);
v___x_3084_ = v_reuseFailAlloc_3085_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
return v___x_3084_;
}
}
}
}
}
else
{
lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3092_; 
lean_dec(v___x_3024_);
lean_dec(v_val_3020_);
lean_dec(v_fst_3017_);
lean_dec(v_snd_3016_);
lean_dec(v_val_3007_);
lean_dec_ref(v_elems_3001_);
v___x_3088_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_3089_ = l_Nat_reprFast(v_a_2992_);
v___x_3090_ = lean_string_append(v___x_3088_, v___x_3089_);
lean_dec_ref(v___x_3089_);
if (v_isShared_3023_ == 0)
{
lean_ctor_set_tag(v___x_3022_, 18);
lean_ctor_set(v___x_3022_, 0, v___x_3090_);
v___x_3092_ = v___x_3022_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v___x_3090_);
v___x_3092_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
lean_object* v___x_3094_; 
if (v_isShared_3015_ == 0)
{
lean_ctor_set_tag(v___x_3014_, 1);
lean_ctor_set(v___x_3014_, 0, v___x_3092_);
v___x_3094_ = v___x_3014_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v___x_3092_);
v___x_3094_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
return v___x_3094_;
}
}
}
}
}
else
{
lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3102_; 
lean_dec(v___x_3019_);
lean_dec(v_fst_3017_);
lean_dec(v_snd_3016_);
lean_dec(v_val_3007_);
lean_dec_ref(v_elems_3001_);
lean_dec(v_a_2992_);
v___x_3098_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_3099_ = l_Nat_reprFast(v_a_2991_);
v___x_3100_ = lean_string_append(v___x_3098_, v___x_3099_);
lean_dec_ref(v___x_3099_);
if (v_isShared_3010_ == 0)
{
lean_ctor_set_tag(v___x_3009_, 18);
lean_ctor_set(v___x_3009_, 0, v___x_3100_);
v___x_3102_ = v___x_3009_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3106_; 
v_reuseFailAlloc_3106_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3106_, 0, v___x_3100_);
v___x_3102_ = v_reuseFailAlloc_3106_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
lean_object* v___x_3104_; 
if (v_isShared_3015_ == 0)
{
lean_ctor_set_tag(v___x_3014_, 1);
lean_ctor_set(v___x_3014_, 0, v___x_3102_);
v___x_3104_ = v___x_3014_;
goto v_reusejp_3103_;
}
else
{
lean_object* v_reuseFailAlloc_3105_; 
v_reuseFailAlloc_3105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3105_, 0, v___x_3102_);
v___x_3104_ = v_reuseFailAlloc_3105_;
goto v_reusejp_3103_;
}
v_reusejp_3103_:
{
return v___x_3104_;
}
}
}
}
}
else
{
lean_object* v_a_3108_; lean_object* v___x_3110_; uint8_t v_isShared_3111_; uint8_t v_isSharedCheck_3115_; 
lean_del_object(v___x_3009_);
lean_dec(v_val_3007_);
lean_dec_ref(v_elems_3001_);
lean_dec(v_a_2992_);
lean_dec(v_a_2991_);
v_a_3108_ = lean_ctor_get(v___x_3011_, 0);
v_isSharedCheck_3115_ = !lean_is_exclusive(v___x_3011_);
if (v_isSharedCheck_3115_ == 0)
{
v___x_3110_ = v___x_3011_;
v_isShared_3111_ = v_isSharedCheck_3115_;
goto v_resetjp_3109_;
}
else
{
lean_inc(v_a_3108_);
lean_dec(v___x_3011_);
v___x_3110_ = lean_box(0);
v_isShared_3111_ = v_isSharedCheck_3115_;
goto v_resetjp_3109_;
}
v_resetjp_3109_:
{
lean_object* v___x_3113_; 
if (v_isShared_3111_ == 0)
{
v___x_3113_ = v___x_3110_;
goto v_reusejp_3112_;
}
else
{
lean_object* v_reuseFailAlloc_3114_; 
v_reuseFailAlloc_3114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3114_, 0, v_a_3108_);
v___x_3113_ = v_reuseFailAlloc_3114_;
goto v_reusejp_3112_;
}
v_reusejp_3112_:
{
return v___x_3113_;
}
}
}
}
}
else
{
lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3121_; 
lean_dec(v___x_3006_);
lean_dec_ref(v_elems_3001_);
lean_dec(v_a_2992_);
lean_dec(v_a_2991_);
lean_dec_ref(v_elems_2973_);
lean_dec_ref(v_a_2943_);
v___x_3117_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_3118_ = l_Nat_reprFast(v_a_2990_);
v___x_3119_ = lean_string_append(v___x_3117_, v___x_3118_);
lean_dec_ref(v___x_3118_);
if (v_isShared_3004_ == 0)
{
lean_ctor_set_tag(v___x_3003_, 18);
lean_ctor_set(v___x_3003_, 0, v___x_3119_);
v___x_3121_ = v___x_3003_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v___x_3119_);
v___x_3121_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
lean_object* v___x_3123_; 
if (v_isShared_3000_ == 0)
{
lean_ctor_set(v___x_2999_, 0, v___x_3121_);
v___x_3123_ = v___x_2999_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v___x_3121_);
v___x_3123_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
return v___x_3123_;
}
}
}
}
}
else
{
lean_del_object(v___x_2999_);
lean_dec(v_val_2997_);
lean_dec(v_a_2992_);
lean_dec(v_a_2991_);
lean_dec(v_a_2990_);
lean_dec_ref(v_elems_2973_);
lean_dec_ref(v_a_2943_);
goto v___jp_2945_;
}
}
}
else
{
lean_dec(v___x_2996_);
lean_dec(v_a_2992_);
lean_dec(v_a_2991_);
lean_dec(v_a_2990_);
lean_dec_ref(v_elems_2973_);
lean_dec_ref(v_a_2943_);
goto v___jp_2945_;
}
}
}
}
else
{
lean_dec(v_exponent_2987_);
lean_dec(v_mantissa_2986_);
lean_dec(v_mantissa_2978_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2948_;
}
}
else
{
lean_dec(v_val_2984_);
lean_dec(v_mantissa_2978_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2948_;
}
}
else
{
lean_dec(v___x_2983_);
lean_dec(v_mantissa_2978_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2948_;
}
}
}
else
{
lean_dec(v_exponent_2979_);
lean_dec(v_mantissa_2978_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2951_;
}
}
else
{
lean_dec(v_val_2976_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2951_;
}
}
else
{
lean_dec(v___x_2975_);
lean_dec_ref(v_elems_2973_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2951_;
}
}
else
{
lean_dec(v_val_2972_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2954_;
}
}
else
{
lean_dec(v___x_2971_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2954_;
}
}
}
else
{
lean_dec(v_exponent_2965_);
lean_dec(v_mantissa_2964_);
lean_dec_ref(v_a_2943_);
goto v___jp_2957_;
}
}
else
{
lean_dec(v_val_2962_);
lean_dec_ref(v_a_2943_);
goto v___jp_2957_;
}
}
else
{
lean_dec(v___x_2961_);
lean_dec_ref(v_a_2943_);
goto v___jp_2957_;
}
v___jp_2945_:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2946_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1));
v___x_2947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2946_);
return v___x_2947_;
}
v___jp_2948_:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2949_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1));
v___x_2950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2949_);
return v___x_2950_;
}
v___jp_2951_:
{
lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2952_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1));
v___x_2953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2952_);
return v___x_2953_;
}
v___jp_2954_:
{
lean_object* v___x_2955_; lean_object* v___x_2956_; 
v___x_2955_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1));
v___x_2956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2955_);
return v___x_2956_;
}
v___jp_2957_:
{
lean_object* v___x_2958_; lean_object* v___x_2959_; 
v___x_2958_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___closed__1));
v___x_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2958_);
return v___x_2959_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo___boxed(lean_object* v_data_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_){
_start:
{
lean_object* v_res_3143_; 
v_res_3143_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo(v_data_3140_, v_a_3141_);
lean_dec(v_data_3140_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo(lean_object* v_data_3152_, lean_object* v_a_3153_){
_start:
{
lean_object* v___x_3167_; lean_object* v___x_3168_; 
v___x_3167_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_3168_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_3152_, v___x_3167_);
if (lean_obj_tag(v___x_3168_) == 1)
{
lean_object* v_val_3169_; 
v_val_3169_ = lean_ctor_get(v___x_3168_, 0);
lean_inc(v_val_3169_);
lean_dec_ref_known(v___x_3168_, 1);
if (lean_obj_tag(v_val_3169_) == 2)
{
lean_object* v_n_3170_; lean_object* v_mantissa_3171_; lean_object* v_exponent_3172_; lean_object* v_natZero_3173_; lean_object* v_intZero_3174_; uint8_t v_isNeg_3175_; 
v_n_3170_ = lean_ctor_get(v_val_3169_, 0);
lean_inc_ref(v_n_3170_);
lean_dec_ref_known(v_val_3169_, 1);
v_mantissa_3171_ = lean_ctor_get(v_n_3170_, 0);
lean_inc(v_mantissa_3171_);
v_exponent_3172_ = lean_ctor_get(v_n_3170_, 1);
lean_inc(v_exponent_3172_);
lean_dec_ref(v_n_3170_);
v_natZero_3173_ = lean_unsigned_to_nat(0u);
v_intZero_3174_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_3175_ = lean_int_dec_lt(v_mantissa_3171_, v_intZero_3174_);
if (v_isNeg_3175_ == 0)
{
uint8_t v___x_3176_; 
v___x_3176_ = lean_nat_dec_eq(v_exponent_3172_, v_natZero_3173_);
lean_dec(v_exponent_3172_);
if (v___x_3176_ == 0)
{
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3164_;
}
else
{
lean_object* v___x_3177_; lean_object* v___x_3178_; 
v___x_3177_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_3178_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_3152_, v___x_3177_);
if (lean_obj_tag(v___x_3178_) == 1)
{
lean_object* v_val_3179_; 
v_val_3179_ = lean_ctor_get(v___x_3178_, 0);
lean_inc(v_val_3179_);
lean_dec_ref_known(v___x_3178_, 1);
if (lean_obj_tag(v_val_3179_) == 4)
{
lean_object* v_elems_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; 
v_elems_3180_ = lean_ctor_get(v_val_3179_, 0);
lean_inc_ref(v_elems_3180_);
lean_dec_ref_known(v_val_3179_, 1);
v___x_3181_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_3182_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_3152_, v___x_3181_);
if (lean_obj_tag(v___x_3182_) == 1)
{
lean_object* v_val_3183_; 
v_val_3183_ = lean_ctor_get(v___x_3182_, 0);
lean_inc(v_val_3183_);
lean_dec_ref_known(v___x_3182_, 1);
if (lean_obj_tag(v_val_3183_) == 2)
{
lean_object* v_n_3184_; lean_object* v_mantissa_3185_; lean_object* v_exponent_3186_; uint8_t v_isNeg_3187_; 
v_n_3184_ = lean_ctor_get(v_val_3183_, 0);
lean_inc_ref(v_n_3184_);
lean_dec_ref_known(v_val_3183_, 1);
v_mantissa_3185_ = lean_ctor_get(v_n_3184_, 0);
lean_inc(v_mantissa_3185_);
v_exponent_3186_ = lean_ctor_get(v_n_3184_, 1);
lean_inc(v_exponent_3186_);
lean_dec_ref(v_n_3184_);
v_isNeg_3187_ = lean_int_dec_lt(v_mantissa_3185_, v_intZero_3174_);
if (v_isNeg_3187_ == 0)
{
uint8_t v___x_3188_; 
v___x_3188_ = lean_nat_dec_eq(v_exponent_3186_, v_natZero_3173_);
lean_dec(v_exponent_3186_);
if (v___x_3188_ == 0)
{
lean_dec(v_mantissa_3185_);
lean_dec_ref(v_elems_3180_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3158_;
}
else
{
lean_object* v___x_3189_; lean_object* v___x_3190_; 
v___x_3189_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__2));
v___x_3190_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_3152_, v___x_3189_);
if (lean_obj_tag(v___x_3190_) == 1)
{
lean_object* v_val_3191_; lean_object* v___x_3193_; uint8_t v_isShared_3194_; uint8_t v_isSharedCheck_3319_; 
v_val_3191_ = lean_ctor_get(v___x_3190_, 0);
v_isSharedCheck_3319_ = !lean_is_exclusive(v___x_3190_);
if (v_isSharedCheck_3319_ == 0)
{
v___x_3193_ = v___x_3190_;
v_isShared_3194_ = v_isSharedCheck_3319_;
goto v_resetjp_3192_;
}
else
{
lean_inc(v_val_3191_);
lean_dec(v___x_3190_);
v___x_3193_ = lean_box(0);
v_isShared_3194_ = v_isSharedCheck_3319_;
goto v_resetjp_3192_;
}
v_resetjp_3192_:
{
if (lean_obj_tag(v_val_3191_) == 3)
{
lean_object* v_s_3195_; lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3318_; 
v_s_3195_ = lean_ctor_get(v_val_3191_, 0);
v_isSharedCheck_3318_ = !lean_is_exclusive(v_val_3191_);
if (v_isSharedCheck_3318_ == 0)
{
v___x_3197_ = v_val_3191_;
v_isShared_3198_ = v_isSharedCheck_3318_;
goto v_resetjp_3196_;
}
else
{
lean_inc(v_s_3195_);
lean_dec(v_val_3191_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3318_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v_nameMap_3199_; lean_object* v_a_3200_; lean_object* v___x_3201_; 
v_nameMap_3199_ = lean_ctor_get(v_a_3153_, 1);
v_a_3200_ = lean_nat_abs(v_mantissa_3171_);
lean_dec(v_mantissa_3171_);
v___x_3201_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_3199_, v_a_3200_);
if (lean_obj_tag(v___x_3201_) == 1)
{
lean_object* v_val_3202_; lean_object* v___x_3204_; uint8_t v_isShared_3205_; uint8_t v_isSharedCheck_3308_; 
lean_dec(v_a_3200_);
lean_del_object(v___x_3193_);
v_val_3202_ = lean_ctor_get(v___x_3201_, 0);
v_isSharedCheck_3308_ = !lean_is_exclusive(v___x_3201_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3204_ = v___x_3201_;
v_isShared_3205_ = v_isSharedCheck_3308_;
goto v_resetjp_3203_;
}
else
{
lean_inc(v_val_3202_);
lean_dec(v___x_3201_);
v___x_3204_ = lean_box(0);
v_isShared_3205_ = v_isSharedCheck_3308_;
goto v_resetjp_3203_;
}
v_resetjp_3203_:
{
lean_object* v_a_3206_; lean_object* v___x_3207_; 
v_a_3206_ = lean_nat_abs(v_mantissa_3185_);
lean_dec(v_mantissa_3185_);
v___x_3207_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3180_, v_a_3153_);
if (lean_obj_tag(v___x_3207_) == 0)
{
lean_object* v_a_3208_; lean_object* v___x_3210_; uint8_t v_isShared_3211_; uint8_t v_isSharedCheck_3299_; 
v_a_3208_ = lean_ctor_get(v___x_3207_, 0);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___x_3207_);
if (v_isSharedCheck_3299_ == 0)
{
v___x_3210_ = v___x_3207_;
v_isShared_3211_ = v_isSharedCheck_3299_;
goto v_resetjp_3209_;
}
else
{
lean_inc(v_a_3208_);
lean_dec(v___x_3207_);
v___x_3210_ = lean_box(0);
v_isShared_3211_ = v_isSharedCheck_3299_;
goto v_resetjp_3209_;
}
v_resetjp_3209_:
{
lean_object* v_snd_3212_; lean_object* v_fst_3213_; lean_object* v___x_3215_; uint8_t v_isShared_3216_; uint8_t v_isSharedCheck_3298_; 
v_snd_3212_ = lean_ctor_get(v_a_3208_, 1);
v_fst_3213_ = lean_ctor_get(v_a_3208_, 0);
v_isSharedCheck_3298_ = !lean_is_exclusive(v_a_3208_);
if (v_isSharedCheck_3298_ == 0)
{
v___x_3215_ = v_a_3208_;
v_isShared_3216_ = v_isSharedCheck_3298_;
goto v_resetjp_3214_;
}
else
{
lean_inc(v_snd_3212_);
lean_inc(v_fst_3213_);
lean_dec(v_a_3208_);
v___x_3215_ = lean_box(0);
v_isShared_3216_ = v_isSharedCheck_3298_;
goto v_resetjp_3214_;
}
v_resetjp_3214_:
{
lean_object* v_stream_3217_; lean_object* v_nameMap_3218_; lean_object* v_levelMap_3219_; lean_object* v_exprMap_3220_; lean_object* v_recursorRuleMap_3221_; lean_object* v_constMap_3222_; lean_object* v_constOrder_3223_; lean_object* v___x_3225_; uint8_t v_isShared_3226_; uint8_t v_isSharedCheck_3297_; 
v_stream_3217_ = lean_ctor_get(v_snd_3212_, 0);
v_nameMap_3218_ = lean_ctor_get(v_snd_3212_, 1);
v_levelMap_3219_ = lean_ctor_get(v_snd_3212_, 2);
v_exprMap_3220_ = lean_ctor_get(v_snd_3212_, 3);
v_recursorRuleMap_3221_ = lean_ctor_get(v_snd_3212_, 4);
v_constMap_3222_ = lean_ctor_get(v_snd_3212_, 5);
v_constOrder_3223_ = lean_ctor_get(v_snd_3212_, 6);
v_isSharedCheck_3297_ = !lean_is_exclusive(v_snd_3212_);
if (v_isSharedCheck_3297_ == 0)
{
v___x_3225_ = v_snd_3212_;
v_isShared_3226_ = v_isSharedCheck_3297_;
goto v_resetjp_3224_;
}
else
{
lean_inc(v_constOrder_3223_);
lean_inc(v_constMap_3222_);
lean_inc(v_recursorRuleMap_3221_);
lean_inc(v_exprMap_3220_);
lean_inc(v_levelMap_3219_);
lean_inc(v_nameMap_3218_);
lean_inc(v_stream_3217_);
lean_dec(v_snd_3212_);
v___x_3225_ = lean_box(0);
v_isShared_3226_ = v_isSharedCheck_3297_;
goto v_resetjp_3224_;
}
v_resetjp_3224_:
{
lean_object* v___x_3227_; 
v___x_3227_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_3220_, v_a_3206_);
if (lean_obj_tag(v___x_3227_) == 1)
{
lean_object* v_val_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3287_; 
lean_dec(v_a_3206_);
v_val_3228_ = lean_ctor_get(v___x_3227_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v___x_3227_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3230_ = v___x_3227_;
v_isShared_3231_ = v_isSharedCheck_3287_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_val_3228_);
lean_dec(v___x_3227_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3287_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
uint8_t v_kind_3233_; lean_object* v_stream_3234_; lean_object* v_nameMap_3235_; lean_object* v_levelMap_3236_; lean_object* v_exprMap_3237_; lean_object* v_recursorRuleMap_3238_; lean_object* v_constMap_3239_; lean_object* v_constOrder_3240_; uint8_t v___x_3268_; 
v___x_3268_ = lean_string_dec_eq(v_s_3195_, v___x_3181_);
if (v___x_3268_ == 0)
{
lean_object* v___x_3269_; uint8_t v___x_3270_; 
v___x_3269_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__3));
v___x_3270_ = lean_string_dec_eq(v_s_3195_, v___x_3269_);
if (v___x_3270_ == 0)
{
lean_object* v___x_3271_; uint8_t v___x_3272_; 
v___x_3271_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__4));
v___x_3272_ = lean_string_dec_eq(v_s_3195_, v___x_3271_);
if (v___x_3272_ == 0)
{
lean_object* v___x_3273_; uint8_t v___x_3274_; 
v___x_3273_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__5));
v___x_3274_ = lean_string_dec_eq(v_s_3195_, v___x_3273_);
if (v___x_3274_ == 0)
{
lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3278_; 
lean_del_object(v___x_3230_);
lean_dec(v_val_3228_);
lean_del_object(v___x_3225_);
lean_dec_ref(v_constOrder_3223_);
lean_dec_ref(v_constMap_3222_);
lean_dec_ref(v_recursorRuleMap_3221_);
lean_dec_ref(v_exprMap_3220_);
lean_dec_ref(v_levelMap_3219_);
lean_dec_ref(v_nameMap_3218_);
lean_dec_ref(v_stream_3217_);
lean_del_object(v___x_3215_);
lean_dec(v_fst_3213_);
lean_del_object(v___x_3210_);
lean_dec(v_val_3202_);
v___x_3275_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__6));
v___x_3276_ = lean_string_append(v___x_3275_, v_s_3195_);
lean_dec_ref(v_s_3195_);
if (v_isShared_3205_ == 0)
{
lean_ctor_set_tag(v___x_3204_, 18);
lean_ctor_set(v___x_3204_, 0, v___x_3276_);
v___x_3278_ = v___x_3204_;
goto v_reusejp_3277_;
}
else
{
lean_object* v_reuseFailAlloc_3282_; 
v_reuseFailAlloc_3282_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3282_, 0, v___x_3276_);
v___x_3278_ = v_reuseFailAlloc_3282_;
goto v_reusejp_3277_;
}
v_reusejp_3277_:
{
lean_object* v___x_3280_; 
if (v_isShared_3198_ == 0)
{
lean_ctor_set_tag(v___x_3197_, 1);
lean_ctor_set(v___x_3197_, 0, v___x_3278_);
v___x_3280_ = v___x_3197_;
goto v_reusejp_3279_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v___x_3278_);
v___x_3280_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3279_;
}
v_reusejp_3279_:
{
return v___x_3280_;
}
}
}
else
{
uint8_t v___x_3283_; 
lean_del_object(v___x_3204_);
lean_del_object(v___x_3197_);
lean_dec_ref(v_s_3195_);
v___x_3283_ = 3;
v_kind_3233_ = v___x_3283_;
v_stream_3234_ = v_stream_3217_;
v_nameMap_3235_ = v_nameMap_3218_;
v_levelMap_3236_ = v_levelMap_3219_;
v_exprMap_3237_ = v_exprMap_3220_;
v_recursorRuleMap_3238_ = v_recursorRuleMap_3221_;
v_constMap_3239_ = v_constMap_3222_;
v_constOrder_3240_ = v_constOrder_3223_;
goto v___jp_3232_;
}
}
else
{
uint8_t v___x_3284_; 
lean_del_object(v___x_3204_);
lean_del_object(v___x_3197_);
lean_dec_ref(v_s_3195_);
v___x_3284_ = 2;
v_kind_3233_ = v___x_3284_;
v_stream_3234_ = v_stream_3217_;
v_nameMap_3235_ = v_nameMap_3218_;
v_levelMap_3236_ = v_levelMap_3219_;
v_exprMap_3237_ = v_exprMap_3220_;
v_recursorRuleMap_3238_ = v_recursorRuleMap_3221_;
v_constMap_3239_ = v_constMap_3222_;
v_constOrder_3240_ = v_constOrder_3223_;
goto v___jp_3232_;
}
}
else
{
uint8_t v___x_3285_; 
lean_del_object(v___x_3204_);
lean_del_object(v___x_3197_);
lean_dec_ref(v_s_3195_);
v___x_3285_ = 1;
v_kind_3233_ = v___x_3285_;
v_stream_3234_ = v_stream_3217_;
v_nameMap_3235_ = v_nameMap_3218_;
v_levelMap_3236_ = v_levelMap_3219_;
v_exprMap_3237_ = v_exprMap_3220_;
v_recursorRuleMap_3238_ = v_recursorRuleMap_3221_;
v_constMap_3239_ = v_constMap_3222_;
v_constOrder_3240_ = v_constOrder_3223_;
goto v___jp_3232_;
}
}
else
{
uint8_t v___x_3286_; 
lean_del_object(v___x_3204_);
lean_del_object(v___x_3197_);
lean_dec_ref(v_s_3195_);
v___x_3286_ = 0;
v_kind_3233_ = v___x_3286_;
v_stream_3234_ = v_stream_3217_;
v_nameMap_3235_ = v_nameMap_3218_;
v_levelMap_3236_ = v_levelMap_3219_;
v_exprMap_3237_ = v_exprMap_3220_;
v_recursorRuleMap_3238_ = v_recursorRuleMap_3221_;
v_constMap_3239_ = v_constMap_3222_;
v_constOrder_3240_ = v_constOrder_3223_;
goto v___jp_3232_;
}
v___jp_3232_:
{
uint8_t v___x_3241_; 
v___x_3241_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_3239_, v_val_3202_);
if (v___x_3241_ == 0)
{
lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3245_; 
lean_inc(v_val_3202_);
v___x_3242_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3242_, 0, v_val_3202_);
lean_ctor_set(v___x_3242_, 1, v_fst_3213_);
lean_ctor_set(v___x_3242_, 2, v_val_3228_);
v___x_3243_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3243_, 0, v___x_3242_);
lean_ctor_set_uint8(v___x_3243_, sizeof(void*)*1, v_kind_3233_);
if (v_isShared_3231_ == 0)
{
lean_ctor_set_tag(v___x_3230_, 4);
lean_ctor_set(v___x_3230_, 0, v___x_3243_);
v___x_3245_ = v___x_3230_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3243_);
v___x_3245_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3250_; 
v___x_3246_ = lean_box(0);
lean_inc(v_val_3202_);
v___x_3247_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_3239_, v_val_3202_, v___x_3245_);
v___x_3248_ = lean_array_push(v_constOrder_3240_, v_val_3202_);
if (v_isShared_3226_ == 0)
{
lean_ctor_set(v___x_3225_, 6, v___x_3248_);
lean_ctor_set(v___x_3225_, 5, v___x_3247_);
lean_ctor_set(v___x_3225_, 4, v_recursorRuleMap_3238_);
lean_ctor_set(v___x_3225_, 3, v_exprMap_3237_);
lean_ctor_set(v___x_3225_, 2, v_levelMap_3236_);
lean_ctor_set(v___x_3225_, 1, v_nameMap_3235_);
lean_ctor_set(v___x_3225_, 0, v_stream_3234_);
v___x_3250_ = v___x_3225_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_stream_3234_);
lean_ctor_set(v_reuseFailAlloc_3257_, 1, v_nameMap_3235_);
lean_ctor_set(v_reuseFailAlloc_3257_, 2, v_levelMap_3236_);
lean_ctor_set(v_reuseFailAlloc_3257_, 3, v_exprMap_3237_);
lean_ctor_set(v_reuseFailAlloc_3257_, 4, v_recursorRuleMap_3238_);
lean_ctor_set(v_reuseFailAlloc_3257_, 5, v___x_3247_);
lean_ctor_set(v_reuseFailAlloc_3257_, 6, v___x_3248_);
v___x_3250_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
lean_object* v___x_3252_; 
if (v_isShared_3216_ == 0)
{
lean_ctor_set(v___x_3215_, 1, v___x_3250_);
lean_ctor_set(v___x_3215_, 0, v___x_3246_);
v___x_3252_ = v___x_3215_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v___x_3246_);
lean_ctor_set(v_reuseFailAlloc_3256_, 1, v___x_3250_);
v___x_3252_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
lean_object* v___x_3254_; 
if (v_isShared_3211_ == 0)
{
lean_ctor_set(v___x_3210_, 0, v___x_3252_);
v___x_3254_ = v___x_3210_;
goto v_reusejp_3253_;
}
else
{
lean_object* v_reuseFailAlloc_3255_; 
v_reuseFailAlloc_3255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3255_, 0, v___x_3252_);
v___x_3254_ = v_reuseFailAlloc_3255_;
goto v_reusejp_3253_;
}
v_reusejp_3253_:
{
return v___x_3254_;
}
}
}
}
}
else
{
lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3263_; 
lean_dec_ref(v_constOrder_3240_);
lean_dec_ref(v_constMap_3239_);
lean_dec_ref(v_recursorRuleMap_3238_);
lean_dec_ref(v_exprMap_3237_);
lean_dec_ref(v_levelMap_3236_);
lean_dec_ref(v_nameMap_3235_);
lean_dec_ref(v_stream_3234_);
lean_dec(v_val_3228_);
lean_del_object(v___x_3225_);
lean_del_object(v___x_3215_);
lean_dec(v_fst_3213_);
v___x_3259_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_3260_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3202_, v___x_3241_);
v___x_3261_ = lean_string_append(v___x_3259_, v___x_3260_);
lean_dec_ref(v___x_3260_);
if (v_isShared_3231_ == 0)
{
lean_ctor_set_tag(v___x_3230_, 18);
lean_ctor_set(v___x_3230_, 0, v___x_3261_);
v___x_3263_ = v___x_3230_;
goto v_reusejp_3262_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v___x_3261_);
v___x_3263_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3262_;
}
v_reusejp_3262_:
{
lean_object* v___x_3265_; 
if (v_isShared_3211_ == 0)
{
lean_ctor_set_tag(v___x_3210_, 1);
lean_ctor_set(v___x_3210_, 0, v___x_3263_);
v___x_3265_ = v___x_3210_;
goto v_reusejp_3264_;
}
else
{
lean_object* v_reuseFailAlloc_3266_; 
v_reuseFailAlloc_3266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3266_, 0, v___x_3263_);
v___x_3265_ = v_reuseFailAlloc_3266_;
goto v_reusejp_3264_;
}
v_reusejp_3264_:
{
return v___x_3265_;
}
}
}
}
}
}
else
{
lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3292_; 
lean_dec(v___x_3227_);
lean_del_object(v___x_3225_);
lean_dec_ref(v_constOrder_3223_);
lean_dec_ref(v_constMap_3222_);
lean_dec_ref(v_recursorRuleMap_3221_);
lean_dec_ref(v_exprMap_3220_);
lean_dec_ref(v_levelMap_3219_);
lean_dec_ref(v_nameMap_3218_);
lean_dec_ref(v_stream_3217_);
lean_del_object(v___x_3215_);
lean_dec(v_fst_3213_);
lean_dec(v_val_3202_);
lean_del_object(v___x_3197_);
lean_dec_ref(v_s_3195_);
v___x_3288_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_3289_ = l_Nat_reprFast(v_a_3206_);
v___x_3290_ = lean_string_append(v___x_3288_, v___x_3289_);
lean_dec_ref(v___x_3289_);
if (v_isShared_3205_ == 0)
{
lean_ctor_set_tag(v___x_3204_, 18);
lean_ctor_set(v___x_3204_, 0, v___x_3290_);
v___x_3292_ = v___x_3204_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3296_; 
v_reuseFailAlloc_3296_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3296_, 0, v___x_3290_);
v___x_3292_ = v_reuseFailAlloc_3296_;
goto v_reusejp_3291_;
}
v_reusejp_3291_:
{
lean_object* v___x_3294_; 
if (v_isShared_3211_ == 0)
{
lean_ctor_set_tag(v___x_3210_, 1);
lean_ctor_set(v___x_3210_, 0, v___x_3292_);
v___x_3294_ = v___x_3210_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v___x_3292_);
v___x_3294_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
return v___x_3294_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3300_; lean_object* v___x_3302_; uint8_t v_isShared_3303_; uint8_t v_isSharedCheck_3307_; 
lean_dec(v_a_3206_);
lean_del_object(v___x_3204_);
lean_dec(v_val_3202_);
lean_del_object(v___x_3197_);
lean_dec_ref(v_s_3195_);
v_a_3300_ = lean_ctor_get(v___x_3207_, 0);
v_isSharedCheck_3307_ = !lean_is_exclusive(v___x_3207_);
if (v_isSharedCheck_3307_ == 0)
{
v___x_3302_ = v___x_3207_;
v_isShared_3303_ = v_isSharedCheck_3307_;
goto v_resetjp_3301_;
}
else
{
lean_inc(v_a_3300_);
lean_dec(v___x_3207_);
v___x_3302_ = lean_box(0);
v_isShared_3303_ = v_isSharedCheck_3307_;
goto v_resetjp_3301_;
}
v_resetjp_3301_:
{
lean_object* v___x_3305_; 
if (v_isShared_3303_ == 0)
{
v___x_3305_ = v___x_3302_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3306_; 
v_reuseFailAlloc_3306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3306_, 0, v_a_3300_);
v___x_3305_ = v_reuseFailAlloc_3306_;
goto v_reusejp_3304_;
}
v_reusejp_3304_:
{
return v___x_3305_;
}
}
}
}
}
else
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3313_; 
lean_dec(v___x_3201_);
lean_dec_ref(v_s_3195_);
lean_dec(v_mantissa_3185_);
lean_dec_ref(v_elems_3180_);
lean_dec_ref(v_a_3153_);
v___x_3309_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_3310_ = l_Nat_reprFast(v_a_3200_);
v___x_3311_ = lean_string_append(v___x_3309_, v___x_3310_);
lean_dec_ref(v___x_3310_);
if (v_isShared_3198_ == 0)
{
lean_ctor_set_tag(v___x_3197_, 18);
lean_ctor_set(v___x_3197_, 0, v___x_3311_);
v___x_3313_ = v___x_3197_;
goto v_reusejp_3312_;
}
else
{
lean_object* v_reuseFailAlloc_3317_; 
v_reuseFailAlloc_3317_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3317_, 0, v___x_3311_);
v___x_3313_ = v_reuseFailAlloc_3317_;
goto v_reusejp_3312_;
}
v_reusejp_3312_:
{
lean_object* v___x_3315_; 
if (v_isShared_3194_ == 0)
{
lean_ctor_set(v___x_3193_, 0, v___x_3313_);
v___x_3315_ = v___x_3193_;
goto v_reusejp_3314_;
}
else
{
lean_object* v_reuseFailAlloc_3316_; 
v_reuseFailAlloc_3316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3316_, 0, v___x_3313_);
v___x_3315_ = v_reuseFailAlloc_3316_;
goto v_reusejp_3314_;
}
v_reusejp_3314_:
{
return v___x_3315_;
}
}
}
}
}
else
{
lean_del_object(v___x_3193_);
lean_dec(v_val_3191_);
lean_dec(v_mantissa_3185_);
lean_dec_ref(v_elems_3180_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3155_;
}
}
}
else
{
lean_dec(v___x_3190_);
lean_dec(v_mantissa_3185_);
lean_dec_ref(v_elems_3180_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3155_;
}
}
}
else
{
lean_dec(v_exponent_3186_);
lean_dec(v_mantissa_3185_);
lean_dec_ref(v_elems_3180_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3158_;
}
}
else
{
lean_dec(v_val_3183_);
lean_dec_ref(v_elems_3180_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3158_;
}
}
else
{
lean_dec(v___x_3182_);
lean_dec_ref(v_elems_3180_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3158_;
}
}
else
{
lean_dec(v_val_3179_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3161_;
}
}
else
{
lean_dec(v___x_3178_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3161_;
}
}
}
else
{
lean_dec(v_exponent_3172_);
lean_dec(v_mantissa_3171_);
lean_dec_ref(v_a_3153_);
goto v___jp_3164_;
}
}
else
{
lean_dec(v_val_3169_);
lean_dec_ref(v_a_3153_);
goto v___jp_3164_;
}
}
else
{
lean_dec(v___x_3168_);
lean_dec_ref(v_a_3153_);
goto v___jp_3164_;
}
v___jp_3155_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__1));
v___x_3157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3156_);
return v___x_3157_;
}
v___jp_3158_:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3159_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__1));
v___x_3160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3159_);
return v___x_3160_;
}
v___jp_3161_:
{
lean_object* v___x_3162_; lean_object* v___x_3163_; 
v___x_3162_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__1));
v___x_3163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3163_, 0, v___x_3162_);
return v___x_3163_;
}
v___jp_3164_:
{
lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3165_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__1));
v___x_3166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3165_);
return v___x_3166_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___boxed(lean_object* v_data_3320_, lean_object* v_a_3321_, lean_object* v_a_3322_){
_start:
{
lean_object* v_res_3323_; 
v_res_3323_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo(v_data_3320_, v_a_3321_);
lean_dec(v_data_3320_);
return v_res_3323_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo(lean_object* v_json_3340_, lean_object* v_a_3341_){
_start:
{
if (lean_obj_tag(v_json_3340_) == 5)
{
lean_object* v_kvPairs_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; 
v_kvPairs_3388_ = lean_ctor_get(v_json_3340_, 0);
v___x_3389_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_3390_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3389_);
if (lean_obj_tag(v___x_3390_) == 1)
{
lean_object* v_val_3391_; 
v_val_3391_ = lean_ctor_get(v___x_3390_, 0);
lean_inc(v_val_3391_);
lean_dec_ref_known(v___x_3390_, 1);
if (lean_obj_tag(v_val_3391_) == 2)
{
lean_object* v_n_3392_; lean_object* v_mantissa_3393_; lean_object* v_exponent_3394_; lean_object* v_natZero_3395_; lean_object* v_intZero_3396_; uint8_t v_isNeg_3397_; 
v_n_3392_ = lean_ctor_get(v_val_3391_, 0);
lean_inc_ref(v_n_3392_);
lean_dec_ref_known(v_val_3391_, 1);
v_mantissa_3393_ = lean_ctor_get(v_n_3392_, 0);
lean_inc(v_mantissa_3393_);
v_exponent_3394_ = lean_ctor_get(v_n_3392_, 1);
lean_inc(v_exponent_3394_);
lean_dec_ref(v_n_3392_);
v_natZero_3395_ = lean_unsigned_to_nat(0u);
v_intZero_3396_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_3397_ = lean_int_dec_lt(v_mantissa_3393_, v_intZero_3396_);
if (v_isNeg_3397_ == 0)
{
uint8_t v___x_3398_; 
v___x_3398_ = lean_nat_dec_eq(v_exponent_3394_, v_natZero_3395_);
lean_dec(v_exponent_3394_);
if (v___x_3398_ == 0)
{
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3343_;
}
else
{
lean_object* v___x_3399_; lean_object* v___x_3400_; 
v___x_3399_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_3400_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3399_);
if (lean_obj_tag(v___x_3400_) == 1)
{
lean_object* v_val_3401_; 
v_val_3401_ = lean_ctor_get(v___x_3400_, 0);
lean_inc(v_val_3401_);
lean_dec_ref_known(v___x_3400_, 1);
if (lean_obj_tag(v_val_3401_) == 4)
{
lean_object* v_elems_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; 
v_elems_3402_ = lean_ctor_get(v_val_3401_, 0);
lean_inc_ref(v_elems_3402_);
lean_dec_ref_known(v_val_3401_, 1);
v___x_3403_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_3404_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3403_);
if (lean_obj_tag(v___x_3404_) == 1)
{
lean_object* v_val_3405_; 
v_val_3405_ = lean_ctor_get(v___x_3404_, 0);
lean_inc(v_val_3405_);
lean_dec_ref_known(v___x_3404_, 1);
if (lean_obj_tag(v_val_3405_) == 2)
{
lean_object* v_n_3406_; lean_object* v_mantissa_3407_; lean_object* v_exponent_3408_; uint8_t v_isNeg_3409_; 
v_n_3406_ = lean_ctor_get(v_val_3405_, 0);
lean_inc_ref(v_n_3406_);
lean_dec_ref_known(v_val_3405_, 1);
v_mantissa_3407_ = lean_ctor_get(v_n_3406_, 0);
lean_inc(v_mantissa_3407_);
v_exponent_3408_ = lean_ctor_get(v_n_3406_, 1);
lean_inc(v_exponent_3408_);
lean_dec_ref(v_n_3406_);
v_isNeg_3409_ = lean_int_dec_lt(v_mantissa_3407_, v_intZero_3396_);
if (v_isNeg_3409_ == 0)
{
uint8_t v___x_3410_; 
v___x_3410_ = lean_nat_dec_eq(v_exponent_3408_, v_natZero_3395_);
lean_dec(v_exponent_3408_);
if (v___x_3410_ == 0)
{
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3349_;
}
else
{
lean_object* v___x_3411_; lean_object* v___x_3412_; 
v___x_3411_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__2));
v___x_3412_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3411_);
if (lean_obj_tag(v___x_3412_) == 1)
{
lean_object* v_val_3413_; 
v_val_3413_ = lean_ctor_get(v___x_3412_, 0);
lean_inc(v_val_3413_);
lean_dec_ref_known(v___x_3412_, 1);
if (lean_obj_tag(v_val_3413_) == 2)
{
lean_object* v_n_3414_; lean_object* v_mantissa_3415_; lean_object* v_exponent_3416_; uint8_t v_isNeg_3417_; 
v_n_3414_ = lean_ctor_get(v_val_3413_, 0);
lean_inc_ref(v_n_3414_);
lean_dec_ref_known(v_val_3413_, 1);
v_mantissa_3415_ = lean_ctor_get(v_n_3414_, 0);
lean_inc(v_mantissa_3415_);
v_exponent_3416_ = lean_ctor_get(v_n_3414_, 1);
lean_inc(v_exponent_3416_);
lean_dec_ref(v_n_3414_);
v_isNeg_3417_ = lean_int_dec_lt(v_mantissa_3415_, v_intZero_3396_);
if (v_isNeg_3417_ == 0)
{
uint8_t v___x_3418_; 
v___x_3418_ = lean_nat_dec_eq(v_exponent_3416_, v_natZero_3395_);
lean_dec(v_exponent_3416_);
if (v___x_3418_ == 0)
{
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3352_;
}
else
{
lean_object* v___x_3419_; lean_object* v___x_3420_; 
v___x_3419_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__3));
v___x_3420_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3419_);
if (lean_obj_tag(v___x_3420_) == 1)
{
lean_object* v_val_3421_; 
v_val_3421_ = lean_ctor_get(v___x_3420_, 0);
lean_inc(v_val_3421_);
lean_dec_ref_known(v___x_3420_, 1);
if (lean_obj_tag(v_val_3421_) == 2)
{
lean_object* v_n_3422_; lean_object* v_mantissa_3423_; lean_object* v_exponent_3424_; uint8_t v_isNeg_3425_; 
v_n_3422_ = lean_ctor_get(v_val_3421_, 0);
lean_inc_ref(v_n_3422_);
lean_dec_ref_known(v_val_3421_, 1);
v_mantissa_3423_ = lean_ctor_get(v_n_3422_, 0);
lean_inc(v_mantissa_3423_);
v_exponent_3424_ = lean_ctor_get(v_n_3422_, 1);
lean_inc(v_exponent_3424_);
lean_dec_ref(v_n_3422_);
v_isNeg_3425_ = lean_int_dec_lt(v_mantissa_3423_, v_intZero_3396_);
if (v_isNeg_3425_ == 0)
{
uint8_t v___x_3426_; 
v___x_3426_ = lean_nat_dec_eq(v_exponent_3424_, v_natZero_3395_);
lean_dec(v_exponent_3424_);
if (v___x_3426_ == 0)
{
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3355_;
}
else
{
lean_object* v___x_3427_; lean_object* v___x_3428_; 
v___x_3427_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4));
v___x_3428_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3427_);
if (lean_obj_tag(v___x_3428_) == 1)
{
lean_object* v_val_3429_; 
v_val_3429_ = lean_ctor_get(v___x_3428_, 0);
lean_inc(v_val_3429_);
lean_dec_ref_known(v___x_3428_, 1);
if (lean_obj_tag(v_val_3429_) == 4)
{
lean_object* v_elems_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; 
v_elems_3430_ = lean_ctor_get(v_val_3429_, 0);
lean_inc_ref(v_elems_3430_);
lean_dec_ref_known(v_val_3429_, 1);
v___x_3431_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__4));
v___x_3432_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3431_);
if (lean_obj_tag(v___x_3432_) == 1)
{
lean_object* v_val_3433_; 
v_val_3433_ = lean_ctor_get(v___x_3432_, 0);
lean_inc(v_val_3433_);
lean_dec_ref_known(v___x_3432_, 1);
if (lean_obj_tag(v_val_3433_) == 4)
{
lean_object* v_elems_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; 
v_elems_3434_ = lean_ctor_get(v_val_3433_, 0);
lean_inc_ref(v_elems_3434_);
lean_dec_ref_known(v_val_3433_, 1);
v___x_3435_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__5));
v___x_3436_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3435_);
if (lean_obj_tag(v___x_3436_) == 1)
{
lean_object* v_val_3437_; 
v_val_3437_ = lean_ctor_get(v___x_3436_, 0);
lean_inc(v_val_3437_);
lean_dec_ref_known(v___x_3436_, 1);
if (lean_obj_tag(v_val_3437_) == 2)
{
lean_object* v_n_3438_; lean_object* v_mantissa_3439_; lean_object* v_exponent_3440_; uint8_t v_isNeg_3441_; 
v_n_3438_ = lean_ctor_get(v_val_3437_, 0);
lean_inc_ref(v_n_3438_);
lean_dec_ref_known(v_val_3437_, 1);
v_mantissa_3439_ = lean_ctor_get(v_n_3438_, 0);
lean_inc(v_mantissa_3439_);
v_exponent_3440_ = lean_ctor_get(v_n_3438_, 1);
lean_inc(v_exponent_3440_);
lean_dec_ref(v_n_3438_);
v_isNeg_3441_ = lean_int_dec_lt(v_mantissa_3439_, v_intZero_3396_);
if (v_isNeg_3441_ == 0)
{
uint8_t v___x_3442_; 
v___x_3442_ = lean_nat_dec_eq(v_exponent_3440_, v_natZero_3395_);
lean_dec(v_exponent_3440_);
if (v___x_3442_ == 0)
{
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3364_;
}
else
{
lean_object* v___x_3443_; lean_object* v___x_3444_; 
v___x_3443_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__6));
v___x_3444_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3443_);
if (lean_obj_tag(v___x_3444_) == 1)
{
lean_object* v_val_3445_; 
v_val_3445_ = lean_ctor_get(v___x_3444_, 0);
lean_inc(v_val_3445_);
lean_dec_ref_known(v___x_3444_, 1);
if (lean_obj_tag(v_val_3445_) == 1)
{
uint8_t v_b_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; 
v_b_3446_ = lean_ctor_get_uint8(v_val_3445_, 0);
lean_dec_ref_known(v_val_3445_, 0);
v___x_3447_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3));
v___x_3448_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3447_);
if (lean_obj_tag(v___x_3448_) == 1)
{
lean_object* v_val_3449_; 
v_val_3449_ = lean_ctor_get(v___x_3448_, 0);
lean_inc(v_val_3449_);
lean_dec_ref_known(v___x_3448_, 1);
if (lean_obj_tag(v_val_3449_) == 1)
{
uint8_t v_b_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; 
v_b_3450_ = lean_ctor_get_uint8(v_val_3449_, 0);
lean_dec_ref_known(v_val_3449_, 0);
v___x_3451_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__7));
v___x_3452_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3451_);
if (lean_obj_tag(v___x_3452_) == 1)
{
lean_object* v_val_3453_; 
v_val_3453_ = lean_ctor_get(v___x_3452_, 0);
lean_inc(v_val_3453_);
lean_dec_ref_known(v___x_3452_, 1);
if (lean_obj_tag(v_val_3453_) == 1)
{
uint8_t v_b_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
v_b_3454_ = lean_ctor_get_uint8(v_val_3453_, 0);
lean_dec_ref_known(v_val_3453_, 0);
v___x_3455_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__8));
v___x_3456_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3455_);
if (lean_obj_tag(v___x_3456_) == 1)
{
lean_object* v_val_3457_; 
v_val_3457_ = lean_ctor_get(v___x_3456_, 0);
lean_inc(v_val_3457_);
lean_dec_ref_known(v___x_3456_, 1);
if (lean_obj_tag(v_val_3457_) == 1)
{
uint8_t v_b_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; 
v_b_3458_ = lean_ctor_get_uint8(v_val_3457_, 0);
lean_dec_ref_known(v_val_3457_, 0);
v___x_3459_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__9));
v___x_3460_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3459_);
if (lean_obj_tag(v___x_3460_) == 1)
{
lean_object* v_val_3461_; 
v_val_3461_ = lean_ctor_get(v___x_3460_, 0);
lean_inc(v_val_3461_);
lean_dec_ref_known(v___x_3460_, 1);
if (lean_obj_tag(v_val_3461_) == 1)
{
uint8_t v_b_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; 
v_b_3462_ = lean_ctor_get_uint8(v_val_3461_, 0);
lean_dec_ref_known(v_val_3461_, 0);
v___x_3463_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__10));
v___x_3464_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3463_);
if (lean_obj_tag(v___x_3464_) == 1)
{
lean_object* v_val_3465_; lean_object* v___x_3467_; uint8_t v_isShared_3468_; uint8_t v_isSharedCheck_3601_; 
v_val_3465_ = lean_ctor_get(v___x_3464_, 0);
v_isSharedCheck_3601_ = !lean_is_exclusive(v___x_3464_);
if (v_isSharedCheck_3601_ == 0)
{
v___x_3467_ = v___x_3464_;
v_isShared_3468_ = v_isSharedCheck_3601_;
goto v_resetjp_3466_;
}
else
{
lean_inc(v_val_3465_);
lean_dec(v___x_3464_);
v___x_3467_ = lean_box(0);
v_isShared_3468_ = v_isSharedCheck_3601_;
goto v_resetjp_3466_;
}
v_resetjp_3466_:
{
if (lean_obj_tag(v_val_3465_) == 1)
{
uint8_t v_b_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; 
v_b_3469_ = lean_ctor_get_uint8(v_val_3465_, 0);
lean_dec_ref_known(v_val_3465_, 0);
v___x_3470_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__11));
v___x_3471_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3388_, v___x_3470_);
if (lean_obj_tag(v___x_3471_) == 1)
{
lean_object* v_val_3472_; lean_object* v___x_3474_; uint8_t v_isShared_3475_; uint8_t v_isSharedCheck_3600_; 
v_val_3472_ = lean_ctor_get(v___x_3471_, 0);
v_isSharedCheck_3600_ = !lean_is_exclusive(v___x_3471_);
if (v_isSharedCheck_3600_ == 0)
{
v___x_3474_ = v___x_3471_;
v_isShared_3475_ = v_isSharedCheck_3600_;
goto v_resetjp_3473_;
}
else
{
lean_inc(v_val_3472_);
lean_dec(v___x_3471_);
v___x_3474_ = lean_box(0);
v_isShared_3475_ = v_isSharedCheck_3600_;
goto v_resetjp_3473_;
}
v_resetjp_3473_:
{
if (lean_obj_tag(v_val_3472_) == 1)
{
uint8_t v_b_3476_; lean_object* v_nameMap_3477_; lean_object* v_a_3478_; lean_object* v___x_3479_; 
v_b_3476_ = lean_ctor_get_uint8(v_val_3472_, 0);
lean_dec_ref_known(v_val_3472_, 0);
v_nameMap_3477_ = lean_ctor_get(v_a_3341_, 1);
v_a_3478_ = lean_nat_abs(v_mantissa_3393_);
lean_dec(v_mantissa_3393_);
v___x_3479_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_3477_, v_a_3478_);
if (lean_obj_tag(v___x_3479_) == 1)
{
lean_object* v_val_3480_; lean_object* v___x_3482_; uint8_t v_isShared_3483_; uint8_t v_isSharedCheck_3590_; 
lean_dec(v_a_3478_);
lean_del_object(v___x_3474_);
lean_del_object(v___x_3467_);
v_val_3480_ = lean_ctor_get(v___x_3479_, 0);
v_isSharedCheck_3590_ = !lean_is_exclusive(v___x_3479_);
if (v_isSharedCheck_3590_ == 0)
{
v___x_3482_ = v___x_3479_;
v_isShared_3483_ = v_isSharedCheck_3590_;
goto v_resetjp_3481_;
}
else
{
lean_inc(v_val_3480_);
lean_dec(v___x_3479_);
v___x_3482_ = lean_box(0);
v_isShared_3483_ = v_isSharedCheck_3590_;
goto v_resetjp_3481_;
}
v_resetjp_3481_:
{
lean_object* v_a_3484_; lean_object* v_a_3485_; lean_object* v_a_3486_; lean_object* v_a_3487_; lean_object* v___x_3488_; 
v_a_3484_ = lean_nat_abs(v_mantissa_3407_);
lean_dec(v_mantissa_3407_);
v_a_3485_ = lean_nat_abs(v_mantissa_3415_);
lean_dec(v_mantissa_3415_);
v_a_3486_ = lean_nat_abs(v_mantissa_3423_);
lean_dec(v_mantissa_3423_);
v_a_3487_ = lean_nat_abs(v_mantissa_3439_);
lean_dec(v_mantissa_3439_);
v___x_3488_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3402_, v_a_3341_);
if (lean_obj_tag(v___x_3488_) == 0)
{
lean_object* v_a_3489_; lean_object* v___x_3491_; uint8_t v_isShared_3492_; uint8_t v_isSharedCheck_3581_; 
v_a_3489_ = lean_ctor_get(v___x_3488_, 0);
v_isSharedCheck_3581_ = !lean_is_exclusive(v___x_3488_);
if (v_isSharedCheck_3581_ == 0)
{
v___x_3491_ = v___x_3488_;
v_isShared_3492_ = v_isSharedCheck_3581_;
goto v_resetjp_3490_;
}
else
{
lean_inc(v_a_3489_);
lean_dec(v___x_3488_);
v___x_3491_ = lean_box(0);
v_isShared_3492_ = v_isSharedCheck_3581_;
goto v_resetjp_3490_;
}
v_resetjp_3490_:
{
lean_object* v_snd_3493_; lean_object* v_fst_3494_; lean_object* v_exprMap_3495_; lean_object* v___x_3496_; 
v_snd_3493_ = lean_ctor_get(v_a_3489_, 1);
lean_inc(v_snd_3493_);
v_fst_3494_ = lean_ctor_get(v_a_3489_, 0);
lean_inc(v_fst_3494_);
lean_dec(v_a_3489_);
v_exprMap_3495_ = lean_ctor_get(v_snd_3493_, 3);
v___x_3496_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_3495_, v_a_3484_);
if (lean_obj_tag(v___x_3496_) == 1)
{
lean_object* v_val_3497_; lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3571_; 
lean_del_object(v___x_3491_);
lean_dec(v_a_3484_);
lean_del_object(v___x_3482_);
v_val_3497_ = lean_ctor_get(v___x_3496_, 0);
v_isSharedCheck_3571_ = !lean_is_exclusive(v___x_3496_);
if (v_isSharedCheck_3571_ == 0)
{
v___x_3499_ = v___x_3496_;
v_isShared_3500_ = v_isSharedCheck_3571_;
goto v_resetjp_3498_;
}
else
{
lean_inc(v_val_3497_);
lean_dec(v___x_3496_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3571_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
lean_object* v___x_3501_; 
v___x_3501_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3430_, v_snd_3493_);
if (lean_obj_tag(v___x_3501_) == 0)
{
lean_object* v_a_3502_; lean_object* v_fst_3503_; lean_object* v_snd_3504_; lean_object* v___x_3505_; 
v_a_3502_ = lean_ctor_get(v___x_3501_, 0);
lean_inc(v_a_3502_);
lean_dec_ref_known(v___x_3501_, 1);
v_fst_3503_ = lean_ctor_get(v_a_3502_, 0);
lean_inc(v_fst_3503_);
v_snd_3504_ = lean_ctor_get(v_a_3502_, 1);
lean_inc(v_snd_3504_);
lean_dec(v_a_3502_);
v___x_3505_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3434_, v_snd_3504_);
if (lean_obj_tag(v___x_3505_) == 0)
{
lean_object* v_a_3506_; lean_object* v___x_3508_; uint8_t v_isShared_3509_; uint8_t v_isSharedCheck_3554_; 
v_a_3506_ = lean_ctor_get(v___x_3505_, 0);
v_isSharedCheck_3554_ = !lean_is_exclusive(v___x_3505_);
if (v_isSharedCheck_3554_ == 0)
{
v___x_3508_ = v___x_3505_;
v_isShared_3509_ = v_isSharedCheck_3554_;
goto v_resetjp_3507_;
}
else
{
lean_inc(v_a_3506_);
lean_dec(v___x_3505_);
v___x_3508_ = lean_box(0);
v_isShared_3509_ = v_isSharedCheck_3554_;
goto v_resetjp_3507_;
}
v_resetjp_3507_:
{
lean_object* v_snd_3510_; lean_object* v_fst_3511_; lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3553_; 
v_snd_3510_ = lean_ctor_get(v_a_3506_, 1);
v_fst_3511_ = lean_ctor_get(v_a_3506_, 0);
v_isSharedCheck_3553_ = !lean_is_exclusive(v_a_3506_);
if (v_isSharedCheck_3553_ == 0)
{
v___x_3513_ = v_a_3506_;
v_isShared_3514_ = v_isSharedCheck_3553_;
goto v_resetjp_3512_;
}
else
{
lean_inc(v_snd_3510_);
lean_inc(v_fst_3511_);
lean_dec(v_a_3506_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3553_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
lean_object* v_stream_3515_; lean_object* v_nameMap_3516_; lean_object* v_levelMap_3517_; lean_object* v_exprMap_3518_; lean_object* v_recursorRuleMap_3519_; lean_object* v_constMap_3520_; lean_object* v_constOrder_3521_; lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3552_; 
v_stream_3515_ = lean_ctor_get(v_snd_3510_, 0);
v_nameMap_3516_ = lean_ctor_get(v_snd_3510_, 1);
v_levelMap_3517_ = lean_ctor_get(v_snd_3510_, 2);
v_exprMap_3518_ = lean_ctor_get(v_snd_3510_, 3);
v_recursorRuleMap_3519_ = lean_ctor_get(v_snd_3510_, 4);
v_constMap_3520_ = lean_ctor_get(v_snd_3510_, 5);
v_constOrder_3521_ = lean_ctor_get(v_snd_3510_, 6);
v_isSharedCheck_3552_ = !lean_is_exclusive(v_snd_3510_);
if (v_isSharedCheck_3552_ == 0)
{
v___x_3523_ = v_snd_3510_;
v_isShared_3524_ = v_isSharedCheck_3552_;
goto v_resetjp_3522_;
}
else
{
lean_inc(v_constOrder_3521_);
lean_inc(v_constMap_3520_);
lean_inc(v_recursorRuleMap_3519_);
lean_inc(v_exprMap_3518_);
lean_inc(v_levelMap_3517_);
lean_inc(v_nameMap_3516_);
lean_inc(v_stream_3515_);
lean_dec(v_snd_3510_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3552_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
uint8_t v___x_3525_; 
v___x_3525_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_3520_, v_val_3480_);
if (v___x_3525_ == 0)
{
lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3529_; 
lean_inc(v_val_3480_);
v___x_3526_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3526_, 0, v_val_3480_);
lean_ctor_set(v___x_3526_, 1, v_fst_3494_);
lean_ctor_set(v___x_3526_, 2, v_val_3497_);
v___x_3527_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v___x_3527_, 0, v___x_3526_);
lean_ctor_set(v___x_3527_, 1, v_a_3485_);
lean_ctor_set(v___x_3527_, 2, v_a_3486_);
lean_ctor_set(v___x_3527_, 3, v_fst_3503_);
lean_ctor_set(v___x_3527_, 4, v_fst_3511_);
lean_ctor_set(v___x_3527_, 5, v_a_3487_);
lean_ctor_set_uint8(v___x_3527_, sizeof(void*)*6, v_b_3446_);
lean_ctor_set_uint8(v___x_3527_, sizeof(void*)*6 + 1, v_b_3450_);
lean_ctor_set_uint8(v___x_3527_, sizeof(void*)*6 + 2, v_b_3454_);
lean_ctor_set_uint8(v___x_3527_, sizeof(void*)*6 + 3, v_b_3458_);
lean_ctor_set_uint8(v___x_3527_, sizeof(void*)*6 + 4, v_b_3462_);
lean_ctor_set_uint8(v___x_3527_, sizeof(void*)*6 + 5, v_b_3469_);
lean_ctor_set_uint8(v___x_3527_, sizeof(void*)*6 + 6, v_b_3476_);
if (v_isShared_3500_ == 0)
{
lean_ctor_set_tag(v___x_3499_, 5);
lean_ctor_set(v___x_3499_, 0, v___x_3527_);
v___x_3529_ = v___x_3499_;
goto v_reusejp_3528_;
}
else
{
lean_object* v_reuseFailAlloc_3542_; 
v_reuseFailAlloc_3542_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3542_, 0, v___x_3527_);
v___x_3529_ = v_reuseFailAlloc_3542_;
goto v_reusejp_3528_;
}
v_reusejp_3528_:
{
lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3534_; 
v___x_3530_ = lean_box(0);
lean_inc(v_val_3480_);
v___x_3531_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_3520_, v_val_3480_, v___x_3529_);
v___x_3532_ = lean_array_push(v_constOrder_3521_, v_val_3480_);
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 6, v___x_3532_);
lean_ctor_set(v___x_3523_, 5, v___x_3531_);
v___x_3534_ = v___x_3523_;
goto v_reusejp_3533_;
}
else
{
lean_object* v_reuseFailAlloc_3541_; 
v_reuseFailAlloc_3541_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3541_, 0, v_stream_3515_);
lean_ctor_set(v_reuseFailAlloc_3541_, 1, v_nameMap_3516_);
lean_ctor_set(v_reuseFailAlloc_3541_, 2, v_levelMap_3517_);
lean_ctor_set(v_reuseFailAlloc_3541_, 3, v_exprMap_3518_);
lean_ctor_set(v_reuseFailAlloc_3541_, 4, v_recursorRuleMap_3519_);
lean_ctor_set(v_reuseFailAlloc_3541_, 5, v___x_3531_);
lean_ctor_set(v_reuseFailAlloc_3541_, 6, v___x_3532_);
v___x_3534_ = v_reuseFailAlloc_3541_;
goto v_reusejp_3533_;
}
v_reusejp_3533_:
{
lean_object* v___x_3536_; 
if (v_isShared_3514_ == 0)
{
lean_ctor_set(v___x_3513_, 1, v___x_3534_);
lean_ctor_set(v___x_3513_, 0, v___x_3530_);
v___x_3536_ = v___x_3513_;
goto v_reusejp_3535_;
}
else
{
lean_object* v_reuseFailAlloc_3540_; 
v_reuseFailAlloc_3540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3540_, 0, v___x_3530_);
lean_ctor_set(v_reuseFailAlloc_3540_, 1, v___x_3534_);
v___x_3536_ = v_reuseFailAlloc_3540_;
goto v_reusejp_3535_;
}
v_reusejp_3535_:
{
lean_object* v___x_3538_; 
if (v_isShared_3509_ == 0)
{
lean_ctor_set(v___x_3508_, 0, v___x_3536_);
v___x_3538_ = v___x_3508_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3539_; 
v_reuseFailAlloc_3539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3539_, 0, v___x_3536_);
v___x_3538_ = v_reuseFailAlloc_3539_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
return v___x_3538_;
}
}
}
}
}
else
{
lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3547_; 
lean_del_object(v___x_3523_);
lean_dec_ref(v_constOrder_3521_);
lean_dec_ref(v_constMap_3520_);
lean_dec_ref(v_recursorRuleMap_3519_);
lean_dec_ref(v_exprMap_3518_);
lean_dec_ref(v_levelMap_3517_);
lean_dec_ref(v_nameMap_3516_);
lean_dec_ref(v_stream_3515_);
lean_del_object(v___x_3513_);
lean_dec(v_fst_3511_);
lean_dec(v_fst_3503_);
lean_dec(v_val_3497_);
lean_dec(v_fst_3494_);
lean_dec(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec(v_a_3485_);
v___x_3543_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_3544_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3480_, v___x_3525_);
v___x_3545_ = lean_string_append(v___x_3543_, v___x_3544_);
lean_dec_ref(v___x_3544_);
if (v_isShared_3500_ == 0)
{
lean_ctor_set_tag(v___x_3499_, 18);
lean_ctor_set(v___x_3499_, 0, v___x_3545_);
v___x_3547_ = v___x_3499_;
goto v_reusejp_3546_;
}
else
{
lean_object* v_reuseFailAlloc_3551_; 
v_reuseFailAlloc_3551_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3551_, 0, v___x_3545_);
v___x_3547_ = v_reuseFailAlloc_3551_;
goto v_reusejp_3546_;
}
v_reusejp_3546_:
{
lean_object* v___x_3549_; 
if (v_isShared_3509_ == 0)
{
lean_ctor_set_tag(v___x_3508_, 1);
lean_ctor_set(v___x_3508_, 0, v___x_3547_);
v___x_3549_ = v___x_3508_;
goto v_reusejp_3548_;
}
else
{
lean_object* v_reuseFailAlloc_3550_; 
v_reuseFailAlloc_3550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3550_, 0, v___x_3547_);
v___x_3549_ = v_reuseFailAlloc_3550_;
goto v_reusejp_3548_;
}
v_reusejp_3548_:
{
return v___x_3549_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3562_; 
lean_dec(v_fst_3503_);
lean_del_object(v___x_3499_);
lean_dec(v_val_3497_);
lean_dec(v_fst_3494_);
lean_dec(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec(v_a_3485_);
lean_dec(v_val_3480_);
v_a_3555_ = lean_ctor_get(v___x_3505_, 0);
v_isSharedCheck_3562_ = !lean_is_exclusive(v___x_3505_);
if (v_isSharedCheck_3562_ == 0)
{
v___x_3557_ = v___x_3505_;
v_isShared_3558_ = v_isSharedCheck_3562_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_a_3555_);
lean_dec(v___x_3505_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3562_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3560_; 
if (v_isShared_3558_ == 0)
{
v___x_3560_ = v___x_3557_;
goto v_reusejp_3559_;
}
else
{
lean_object* v_reuseFailAlloc_3561_; 
v_reuseFailAlloc_3561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3561_, 0, v_a_3555_);
v___x_3560_ = v_reuseFailAlloc_3561_;
goto v_reusejp_3559_;
}
v_reusejp_3559_:
{
return v___x_3560_;
}
}
}
}
else
{
lean_object* v_a_3563_; lean_object* v___x_3565_; uint8_t v_isShared_3566_; uint8_t v_isSharedCheck_3570_; 
lean_del_object(v___x_3499_);
lean_dec(v_val_3497_);
lean_dec(v_fst_3494_);
lean_dec(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec(v_a_3485_);
lean_dec(v_val_3480_);
lean_dec_ref(v_elems_3434_);
v_a_3563_ = lean_ctor_get(v___x_3501_, 0);
v_isSharedCheck_3570_ = !lean_is_exclusive(v___x_3501_);
if (v_isSharedCheck_3570_ == 0)
{
v___x_3565_ = v___x_3501_;
v_isShared_3566_ = v_isSharedCheck_3570_;
goto v_resetjp_3564_;
}
else
{
lean_inc(v_a_3563_);
lean_dec(v___x_3501_);
v___x_3565_ = lean_box(0);
v_isShared_3566_ = v_isSharedCheck_3570_;
goto v_resetjp_3564_;
}
v_resetjp_3564_:
{
lean_object* v___x_3568_; 
if (v_isShared_3566_ == 0)
{
v___x_3568_ = v___x_3565_;
goto v_reusejp_3567_;
}
else
{
lean_object* v_reuseFailAlloc_3569_; 
v_reuseFailAlloc_3569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3569_, 0, v_a_3563_);
v___x_3568_ = v_reuseFailAlloc_3569_;
goto v_reusejp_3567_;
}
v_reusejp_3567_:
{
return v___x_3568_;
}
}
}
}
}
else
{
lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3576_; 
lean_dec(v___x_3496_);
lean_dec(v_fst_3494_);
lean_dec(v_snd_3493_);
lean_dec(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec(v_a_3485_);
lean_dec(v_val_3480_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
v___x_3572_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_3573_ = l_Nat_reprFast(v_a_3484_);
v___x_3574_ = lean_string_append(v___x_3572_, v___x_3573_);
lean_dec_ref(v___x_3573_);
if (v_isShared_3483_ == 0)
{
lean_ctor_set_tag(v___x_3482_, 18);
lean_ctor_set(v___x_3482_, 0, v___x_3574_);
v___x_3576_ = v___x_3482_;
goto v_reusejp_3575_;
}
else
{
lean_object* v_reuseFailAlloc_3580_; 
v_reuseFailAlloc_3580_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3580_, 0, v___x_3574_);
v___x_3576_ = v_reuseFailAlloc_3580_;
goto v_reusejp_3575_;
}
v_reusejp_3575_:
{
lean_object* v___x_3578_; 
if (v_isShared_3492_ == 0)
{
lean_ctor_set_tag(v___x_3491_, 1);
lean_ctor_set(v___x_3491_, 0, v___x_3576_);
v___x_3578_ = v___x_3491_;
goto v_reusejp_3577_;
}
else
{
lean_object* v_reuseFailAlloc_3579_; 
v_reuseFailAlloc_3579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3579_, 0, v___x_3576_);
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
}
else
{
lean_object* v_a_3582_; lean_object* v___x_3584_; uint8_t v_isShared_3585_; uint8_t v_isSharedCheck_3589_; 
lean_dec(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec(v_a_3485_);
lean_dec(v_a_3484_);
lean_del_object(v___x_3482_);
lean_dec(v_val_3480_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
v_a_3582_ = lean_ctor_get(v___x_3488_, 0);
v_isSharedCheck_3589_ = !lean_is_exclusive(v___x_3488_);
if (v_isSharedCheck_3589_ == 0)
{
v___x_3584_ = v___x_3488_;
v_isShared_3585_ = v_isSharedCheck_3589_;
goto v_resetjp_3583_;
}
else
{
lean_inc(v_a_3582_);
lean_dec(v___x_3488_);
v___x_3584_ = lean_box(0);
v_isShared_3585_ = v_isSharedCheck_3589_;
goto v_resetjp_3583_;
}
v_resetjp_3583_:
{
lean_object* v___x_3587_; 
if (v_isShared_3585_ == 0)
{
v___x_3587_ = v___x_3584_;
goto v_reusejp_3586_;
}
else
{
lean_object* v_reuseFailAlloc_3588_; 
v_reuseFailAlloc_3588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3588_, 0, v_a_3582_);
v___x_3587_ = v_reuseFailAlloc_3588_;
goto v_reusejp_3586_;
}
v_reusejp_3586_:
{
return v___x_3587_;
}
}
}
}
}
else
{
lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3595_; 
lean_dec(v___x_3479_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec_ref(v_a_3341_);
v___x_3591_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_3592_ = l_Nat_reprFast(v_a_3478_);
v___x_3593_ = lean_string_append(v___x_3591_, v___x_3592_);
lean_dec_ref(v___x_3592_);
if (v_isShared_3475_ == 0)
{
lean_ctor_set_tag(v___x_3474_, 18);
lean_ctor_set(v___x_3474_, 0, v___x_3593_);
v___x_3595_ = v___x_3474_;
goto v_reusejp_3594_;
}
else
{
lean_object* v_reuseFailAlloc_3599_; 
v_reuseFailAlloc_3599_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3599_, 0, v___x_3593_);
v___x_3595_ = v_reuseFailAlloc_3599_;
goto v_reusejp_3594_;
}
v_reusejp_3594_:
{
lean_object* v___x_3597_; 
if (v_isShared_3468_ == 0)
{
lean_ctor_set(v___x_3467_, 0, v___x_3595_);
v___x_3597_ = v___x_3467_;
goto v_reusejp_3596_;
}
else
{
lean_object* v_reuseFailAlloc_3598_; 
v_reuseFailAlloc_3598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3598_, 0, v___x_3595_);
v___x_3597_ = v_reuseFailAlloc_3598_;
goto v_reusejp_3596_;
}
v_reusejp_3596_:
{
return v___x_3597_;
}
}
}
}
else
{
lean_del_object(v___x_3474_);
lean_dec(v_val_3472_);
lean_del_object(v___x_3467_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3385_;
}
}
}
else
{
lean_dec(v___x_3471_);
lean_del_object(v___x_3467_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3385_;
}
}
else
{
lean_del_object(v___x_3467_);
lean_dec(v_val_3465_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3382_;
}
}
}
else
{
lean_dec(v___x_3464_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3382_;
}
}
else
{
lean_dec(v_val_3461_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3379_;
}
}
else
{
lean_dec(v___x_3460_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3379_;
}
}
else
{
lean_dec(v_val_3457_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3376_;
}
}
else
{
lean_dec(v___x_3456_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3376_;
}
}
else
{
lean_dec(v_val_3453_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3373_;
}
}
else
{
lean_dec(v___x_3452_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3373_;
}
}
else
{
lean_dec(v_val_3449_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3370_;
}
}
else
{
lean_dec(v___x_3448_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3370_;
}
}
else
{
lean_dec(v_val_3445_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3367_;
}
}
else
{
lean_dec(v___x_3444_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3367_;
}
}
}
else
{
lean_dec(v_exponent_3440_);
lean_dec(v_mantissa_3439_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3364_;
}
}
else
{
lean_dec(v_val_3437_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3364_;
}
}
else
{
lean_dec(v___x_3436_);
lean_dec_ref(v_elems_3434_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3364_;
}
}
else
{
lean_dec(v_val_3433_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3361_;
}
}
else
{
lean_dec(v___x_3432_);
lean_dec_ref(v_elems_3430_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3361_;
}
}
else
{
lean_dec(v_val_3429_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3358_;
}
}
else
{
lean_dec(v___x_3428_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3358_;
}
}
}
else
{
lean_dec(v_exponent_3424_);
lean_dec(v_mantissa_3423_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3355_;
}
}
else
{
lean_dec(v_val_3421_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3355_;
}
}
else
{
lean_dec(v___x_3420_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3355_;
}
}
}
else
{
lean_dec(v_exponent_3416_);
lean_dec(v_mantissa_3415_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3352_;
}
}
else
{
lean_dec(v_val_3413_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3352_;
}
}
else
{
lean_dec(v___x_3412_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3352_;
}
}
}
else
{
lean_dec(v_exponent_3408_);
lean_dec(v_mantissa_3407_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3349_;
}
}
else
{
lean_dec(v_val_3405_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3349_;
}
}
else
{
lean_dec(v___x_3404_);
lean_dec_ref(v_elems_3402_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3349_;
}
}
else
{
lean_dec(v_val_3401_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3346_;
}
}
else
{
lean_dec(v___x_3400_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3346_;
}
}
}
else
{
lean_dec(v_exponent_3394_);
lean_dec(v_mantissa_3393_);
lean_dec_ref(v_a_3341_);
goto v___jp_3343_;
}
}
else
{
lean_dec(v_val_3391_);
lean_dec_ref(v_a_3341_);
goto v___jp_3343_;
}
}
else
{
lean_dec(v___x_3390_);
lean_dec_ref(v_a_3341_);
goto v___jp_3343_;
}
}
else
{
lean_object* v___x_3602_; lean_object* v___x_3603_; 
lean_dec_ref(v_a_3341_);
v___x_3602_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__13));
v___x_3603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3603_, 0, v___x_3602_);
return v___x_3603_;
}
v___jp_3343_:
{
lean_object* v___x_3344_; lean_object* v___x_3345_; 
v___x_3344_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3345_, 0, v___x_3344_);
return v___x_3345_;
}
v___jp_3346_:
{
lean_object* v___x_3347_; lean_object* v___x_3348_; 
v___x_3347_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3347_);
return v___x_3348_;
}
v___jp_3349_:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; 
v___x_3350_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3351_, 0, v___x_3350_);
return v___x_3351_;
}
v___jp_3352_:
{
lean_object* v___x_3353_; lean_object* v___x_3354_; 
v___x_3353_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3354_, 0, v___x_3353_);
return v___x_3354_;
}
v___jp_3355_:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; 
v___x_3356_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3357_, 0, v___x_3356_);
return v___x_3357_;
}
v___jp_3358_:
{
lean_object* v___x_3359_; lean_object* v___x_3360_; 
v___x_3359_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3360_, 0, v___x_3359_);
return v___x_3360_;
}
v___jp_3361_:
{
lean_object* v___x_3362_; lean_object* v___x_3363_; 
v___x_3362_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3363_, 0, v___x_3362_);
return v___x_3363_;
}
v___jp_3364_:
{
lean_object* v___x_3365_; lean_object* v___x_3366_; 
v___x_3365_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3366_, 0, v___x_3365_);
return v___x_3366_;
}
v___jp_3367_:
{
lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3368_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3369_, 0, v___x_3368_);
return v___x_3369_;
}
v___jp_3370_:
{
lean_object* v___x_3371_; lean_object* v___x_3372_; 
v___x_3371_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3372_, 0, v___x_3371_);
return v___x_3372_;
}
v___jp_3373_:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; 
v___x_3374_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3375_, 0, v___x_3374_);
return v___x_3375_;
}
v___jp_3376_:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
v___x_3377_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3378_, 0, v___x_3377_);
return v___x_3378_;
}
v___jp_3379_:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; 
v___x_3380_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3381_, 0, v___x_3380_);
return v___x_3381_;
}
v___jp_3382_:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3383_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3383_);
return v___x_3384_;
}
v___jp_3385_:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; 
v___x_3386_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__1));
v___x_3387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3386_);
return v___x_3387_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___boxed(lean_object* v_json_3604_, lean_object* v_a_3605_, lean_object* v_a_3606_){
_start:
{
lean_object* v_res_3607_; 
v_res_3607_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo(v_json_3604_, v_a_3605_);
lean_dec(v_json_3604_);
return v_res_3607_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo(lean_object* v_json_3614_, lean_object* v_a_3615_){
_start:
{
if (lean_obj_tag(v_json_3614_) == 5)
{
lean_object* v_kvPairs_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; 
v_kvPairs_3641_ = lean_ctor_get(v_json_3614_, 0);
v___x_3642_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_3643_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3642_);
if (lean_obj_tag(v___x_3643_) == 1)
{
lean_object* v_val_3644_; 
v_val_3644_ = lean_ctor_get(v___x_3643_, 0);
lean_inc(v_val_3644_);
lean_dec_ref_known(v___x_3643_, 1);
if (lean_obj_tag(v_val_3644_) == 2)
{
lean_object* v_n_3645_; lean_object* v_mantissa_3646_; lean_object* v_exponent_3647_; lean_object* v_natZero_3648_; lean_object* v_intZero_3649_; uint8_t v_isNeg_3650_; 
v_n_3645_ = lean_ctor_get(v_val_3644_, 0);
lean_inc_ref(v_n_3645_);
lean_dec_ref_known(v_val_3644_, 1);
v_mantissa_3646_ = lean_ctor_get(v_n_3645_, 0);
lean_inc(v_mantissa_3646_);
v_exponent_3647_ = lean_ctor_get(v_n_3645_, 1);
lean_inc(v_exponent_3647_);
lean_dec_ref(v_n_3645_);
v_natZero_3648_ = lean_unsigned_to_nat(0u);
v_intZero_3649_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_3650_ = lean_int_dec_lt(v_mantissa_3646_, v_intZero_3649_);
if (v_isNeg_3650_ == 0)
{
uint8_t v___x_3651_; 
v___x_3651_ = lean_nat_dec_eq(v_exponent_3647_, v_natZero_3648_);
lean_dec(v_exponent_3647_);
if (v___x_3651_ == 0)
{
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3617_;
}
else
{
lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3652_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_3653_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3652_);
if (lean_obj_tag(v___x_3653_) == 1)
{
lean_object* v_val_3654_; 
v_val_3654_ = lean_ctor_get(v___x_3653_, 0);
lean_inc(v_val_3654_);
lean_dec_ref_known(v___x_3653_, 1);
if (lean_obj_tag(v_val_3654_) == 4)
{
lean_object* v_elems_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; 
v_elems_3655_ = lean_ctor_get(v_val_3654_, 0);
lean_inc_ref(v_elems_3655_);
lean_dec_ref_known(v_val_3654_, 1);
v___x_3656_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_3657_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3656_);
if (lean_obj_tag(v___x_3657_) == 1)
{
lean_object* v_val_3658_; 
v_val_3658_ = lean_ctor_get(v___x_3657_, 0);
lean_inc(v_val_3658_);
lean_dec_ref_known(v___x_3657_, 1);
if (lean_obj_tag(v_val_3658_) == 2)
{
lean_object* v_n_3659_; lean_object* v_mantissa_3660_; lean_object* v_exponent_3661_; uint8_t v_isNeg_3662_; 
v_n_3659_ = lean_ctor_get(v_val_3658_, 0);
lean_inc_ref(v_n_3659_);
lean_dec_ref_known(v_val_3658_, 1);
v_mantissa_3660_ = lean_ctor_get(v_n_3659_, 0);
lean_inc(v_mantissa_3660_);
v_exponent_3661_ = lean_ctor_get(v_n_3659_, 1);
lean_inc(v_exponent_3661_);
lean_dec_ref(v_n_3659_);
v_isNeg_3662_ = lean_int_dec_lt(v_mantissa_3660_, v_intZero_3649_);
if (v_isNeg_3662_ == 0)
{
uint8_t v___x_3663_; 
v___x_3663_ = lean_nat_dec_eq(v_exponent_3661_, v_natZero_3648_);
lean_dec(v_exponent_3661_);
if (v___x_3663_ == 0)
{
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3623_;
}
else
{
lean_object* v___x_3664_; lean_object* v___x_3665_; 
v___x_3664_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__2));
v___x_3665_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3664_);
if (lean_obj_tag(v___x_3665_) == 1)
{
lean_object* v_val_3666_; 
v_val_3666_ = lean_ctor_get(v___x_3665_, 0);
lean_inc(v_val_3666_);
lean_dec_ref_known(v___x_3665_, 1);
if (lean_obj_tag(v_val_3666_) == 2)
{
lean_object* v_n_3667_; lean_object* v_mantissa_3668_; lean_object* v_exponent_3669_; uint8_t v_isNeg_3670_; 
v_n_3667_ = lean_ctor_get(v_val_3666_, 0);
lean_inc_ref(v_n_3667_);
lean_dec_ref_known(v_val_3666_, 1);
v_mantissa_3668_ = lean_ctor_get(v_n_3667_, 0);
lean_inc(v_mantissa_3668_);
v_exponent_3669_ = lean_ctor_get(v_n_3667_, 1);
lean_inc(v_exponent_3669_);
lean_dec_ref(v_n_3667_);
v_isNeg_3670_ = lean_int_dec_lt(v_mantissa_3668_, v_intZero_3649_);
if (v_isNeg_3670_ == 0)
{
uint8_t v___x_3671_; 
v___x_3671_ = lean_nat_dec_eq(v_exponent_3669_, v_natZero_3648_);
lean_dec(v_exponent_3669_);
if (v___x_3671_ == 0)
{
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3626_;
}
else
{
lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3672_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__3));
v___x_3673_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3672_);
if (lean_obj_tag(v___x_3673_) == 1)
{
lean_object* v_val_3674_; 
v_val_3674_ = lean_ctor_get(v___x_3673_, 0);
lean_inc(v_val_3674_);
lean_dec_ref_known(v___x_3673_, 1);
if (lean_obj_tag(v_val_3674_) == 2)
{
lean_object* v_n_3675_; lean_object* v_mantissa_3676_; lean_object* v_exponent_3677_; uint8_t v_isNeg_3678_; 
v_n_3675_ = lean_ctor_get(v_val_3674_, 0);
lean_inc_ref(v_n_3675_);
lean_dec_ref_known(v_val_3674_, 1);
v_mantissa_3676_ = lean_ctor_get(v_n_3675_, 0);
lean_inc(v_mantissa_3676_);
v_exponent_3677_ = lean_ctor_get(v_n_3675_, 1);
lean_inc(v_exponent_3677_);
lean_dec_ref(v_n_3675_);
v_isNeg_3678_ = lean_int_dec_lt(v_mantissa_3676_, v_intZero_3649_);
if (v_isNeg_3678_ == 0)
{
uint8_t v___x_3679_; 
v___x_3679_ = lean_nat_dec_eq(v_exponent_3677_, v_natZero_3648_);
lean_dec(v_exponent_3677_);
if (v___x_3679_ == 0)
{
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3629_;
}
else
{
lean_object* v___x_3680_; lean_object* v___x_3681_; 
v___x_3680_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__2));
v___x_3681_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3680_);
if (lean_obj_tag(v___x_3681_) == 1)
{
lean_object* v_val_3682_; 
v_val_3682_ = lean_ctor_get(v___x_3681_, 0);
lean_inc(v_val_3682_);
lean_dec_ref_known(v___x_3681_, 1);
if (lean_obj_tag(v_val_3682_) == 2)
{
lean_object* v_n_3683_; lean_object* v_mantissa_3684_; lean_object* v_exponent_3685_; uint8_t v_isNeg_3686_; 
v_n_3683_ = lean_ctor_get(v_val_3682_, 0);
lean_inc_ref(v_n_3683_);
lean_dec_ref_known(v_val_3682_, 1);
v_mantissa_3684_ = lean_ctor_get(v_n_3683_, 0);
lean_inc(v_mantissa_3684_);
v_exponent_3685_ = lean_ctor_get(v_n_3683_, 1);
lean_inc(v_exponent_3685_);
lean_dec_ref(v_n_3683_);
v_isNeg_3686_ = lean_int_dec_lt(v_mantissa_3684_, v_intZero_3649_);
if (v_isNeg_3686_ == 0)
{
uint8_t v___x_3687_; 
v___x_3687_ = lean_nat_dec_eq(v_exponent_3685_, v_natZero_3648_);
lean_dec(v_exponent_3685_);
if (v___x_3687_ == 0)
{
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3632_;
}
else
{
lean_object* v___x_3688_; lean_object* v___x_3689_; 
v___x_3688_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__4));
v___x_3689_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3688_);
if (lean_obj_tag(v___x_3689_) == 1)
{
lean_object* v_val_3690_; 
v_val_3690_ = lean_ctor_get(v___x_3689_, 0);
lean_inc(v_val_3690_);
lean_dec_ref_known(v___x_3689_, 1);
if (lean_obj_tag(v_val_3690_) == 2)
{
lean_object* v_n_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3817_; 
v_n_3691_ = lean_ctor_get(v_val_3690_, 0);
v_isSharedCheck_3817_ = !lean_is_exclusive(v_val_3690_);
if (v_isSharedCheck_3817_ == 0)
{
v___x_3693_ = v_val_3690_;
v_isShared_3694_ = v_isSharedCheck_3817_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_n_3691_);
lean_dec(v_val_3690_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3817_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
lean_object* v_mantissa_3695_; lean_object* v_exponent_3696_; uint8_t v_isNeg_3697_; 
v_mantissa_3695_ = lean_ctor_get(v_n_3691_, 0);
lean_inc(v_mantissa_3695_);
v_exponent_3696_ = lean_ctor_get(v_n_3691_, 1);
lean_inc(v_exponent_3696_);
lean_dec_ref(v_n_3691_);
v_isNeg_3697_ = lean_int_dec_lt(v_mantissa_3695_, v_intZero_3649_);
if (v_isNeg_3697_ == 0)
{
uint8_t v___x_3698_; 
v___x_3698_ = lean_nat_dec_eq(v_exponent_3696_, v_natZero_3648_);
lean_dec(v_exponent_3696_);
if (v___x_3698_ == 0)
{
lean_dec(v_mantissa_3695_);
lean_del_object(v___x_3693_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3635_;
}
else
{
lean_object* v___x_3699_; lean_object* v___x_3700_; 
v___x_3699_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3));
v___x_3700_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3641_, v___x_3699_);
if (lean_obj_tag(v___x_3700_) == 1)
{
lean_object* v_val_3701_; lean_object* v___x_3703_; uint8_t v_isShared_3704_; uint8_t v_isSharedCheck_3816_; 
v_val_3701_ = lean_ctor_get(v___x_3700_, 0);
v_isSharedCheck_3816_ = !lean_is_exclusive(v___x_3700_);
if (v_isSharedCheck_3816_ == 0)
{
v___x_3703_ = v___x_3700_;
v_isShared_3704_ = v_isSharedCheck_3816_;
goto v_resetjp_3702_;
}
else
{
lean_inc(v_val_3701_);
lean_dec(v___x_3700_);
v___x_3703_ = lean_box(0);
v_isShared_3704_ = v_isSharedCheck_3816_;
goto v_resetjp_3702_;
}
v_resetjp_3702_:
{
if (lean_obj_tag(v_val_3701_) == 1)
{
uint8_t v_b_3705_; lean_object* v_nameMap_3706_; lean_object* v_a_3707_; lean_object* v___x_3708_; 
v_b_3705_ = lean_ctor_get_uint8(v_val_3701_, 0);
lean_dec_ref_known(v_val_3701_, 0);
v_nameMap_3706_ = lean_ctor_get(v_a_3615_, 1);
v_a_3707_ = lean_nat_abs(v_mantissa_3646_);
lean_dec(v_mantissa_3646_);
v___x_3708_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_3706_, v_a_3707_);
if (lean_obj_tag(v___x_3708_) == 1)
{
lean_object* v_val_3709_; lean_object* v___x_3711_; uint8_t v_isShared_3712_; uint8_t v_isSharedCheck_3806_; 
lean_dec(v_a_3707_);
lean_del_object(v___x_3703_);
lean_del_object(v___x_3693_);
v_val_3709_ = lean_ctor_get(v___x_3708_, 0);
v_isSharedCheck_3806_ = !lean_is_exclusive(v___x_3708_);
if (v_isSharedCheck_3806_ == 0)
{
v___x_3711_ = v___x_3708_;
v_isShared_3712_ = v_isSharedCheck_3806_;
goto v_resetjp_3710_;
}
else
{
lean_inc(v_val_3709_);
lean_dec(v___x_3708_);
v___x_3711_ = lean_box(0);
v_isShared_3712_ = v_isSharedCheck_3806_;
goto v_resetjp_3710_;
}
v_resetjp_3710_:
{
lean_object* v_a_3713_; lean_object* v_a_3714_; lean_object* v_a_3715_; lean_object* v_a_3716_; lean_object* v_a_3717_; lean_object* v___x_3718_; 
v_a_3713_ = lean_nat_abs(v_mantissa_3660_);
lean_dec(v_mantissa_3660_);
v_a_3714_ = lean_nat_abs(v_mantissa_3668_);
lean_dec(v_mantissa_3668_);
v_a_3715_ = lean_nat_abs(v_mantissa_3676_);
lean_dec(v_mantissa_3676_);
v_a_3716_ = lean_nat_abs(v_mantissa_3684_);
lean_dec(v_mantissa_3684_);
v_a_3717_ = lean_nat_abs(v_mantissa_3695_);
lean_dec(v_mantissa_3695_);
v___x_3718_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3655_, v_a_3615_);
if (lean_obj_tag(v___x_3718_) == 0)
{
lean_object* v_a_3719_; lean_object* v___x_3721_; uint8_t v_isShared_3722_; uint8_t v_isSharedCheck_3797_; 
v_a_3719_ = lean_ctor_get(v___x_3718_, 0);
v_isSharedCheck_3797_ = !lean_is_exclusive(v___x_3718_);
if (v_isSharedCheck_3797_ == 0)
{
v___x_3721_ = v___x_3718_;
v_isShared_3722_ = v_isSharedCheck_3797_;
goto v_resetjp_3720_;
}
else
{
lean_inc(v_a_3719_);
lean_dec(v___x_3718_);
v___x_3721_ = lean_box(0);
v_isShared_3722_ = v_isSharedCheck_3797_;
goto v_resetjp_3720_;
}
v_resetjp_3720_:
{
lean_object* v_snd_3723_; lean_object* v_fst_3724_; lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3796_; 
v_snd_3723_ = lean_ctor_get(v_a_3719_, 1);
v_fst_3724_ = lean_ctor_get(v_a_3719_, 0);
v_isSharedCheck_3796_ = !lean_is_exclusive(v_a_3719_);
if (v_isSharedCheck_3796_ == 0)
{
v___x_3726_ = v_a_3719_;
v_isShared_3727_ = v_isSharedCheck_3796_;
goto v_resetjp_3725_;
}
else
{
lean_inc(v_snd_3723_);
lean_inc(v_fst_3724_);
lean_dec(v_a_3719_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3796_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v_stream_3728_; lean_object* v_nameMap_3729_; lean_object* v_levelMap_3730_; lean_object* v_exprMap_3731_; lean_object* v_recursorRuleMap_3732_; lean_object* v_constMap_3733_; lean_object* v_constOrder_3734_; lean_object* v___x_3736_; uint8_t v_isShared_3737_; uint8_t v_isSharedCheck_3795_; 
v_stream_3728_ = lean_ctor_get(v_snd_3723_, 0);
v_nameMap_3729_ = lean_ctor_get(v_snd_3723_, 1);
v_levelMap_3730_ = lean_ctor_get(v_snd_3723_, 2);
v_exprMap_3731_ = lean_ctor_get(v_snd_3723_, 3);
v_recursorRuleMap_3732_ = lean_ctor_get(v_snd_3723_, 4);
v_constMap_3733_ = lean_ctor_get(v_snd_3723_, 5);
v_constOrder_3734_ = lean_ctor_get(v_snd_3723_, 6);
v_isSharedCheck_3795_ = !lean_is_exclusive(v_snd_3723_);
if (v_isSharedCheck_3795_ == 0)
{
v___x_3736_ = v_snd_3723_;
v_isShared_3737_ = v_isSharedCheck_3795_;
goto v_resetjp_3735_;
}
else
{
lean_inc(v_constOrder_3734_);
lean_inc(v_constMap_3733_);
lean_inc(v_recursorRuleMap_3732_);
lean_inc(v_exprMap_3731_);
lean_inc(v_levelMap_3730_);
lean_inc(v_nameMap_3729_);
lean_inc(v_stream_3728_);
lean_dec(v_snd_3723_);
v___x_3736_ = lean_box(0);
v_isShared_3737_ = v_isSharedCheck_3795_;
goto v_resetjp_3735_;
}
v_resetjp_3735_:
{
lean_object* v___x_3738_; 
v___x_3738_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_3731_, v_a_3713_);
if (lean_obj_tag(v___x_3738_) == 1)
{
lean_object* v_val_3739_; lean_object* v___x_3741_; uint8_t v_isShared_3742_; uint8_t v_isSharedCheck_3785_; 
lean_dec(v_a_3713_);
lean_del_object(v___x_3711_);
v_val_3739_ = lean_ctor_get(v___x_3738_, 0);
v_isSharedCheck_3785_ = !lean_is_exclusive(v___x_3738_);
if (v_isSharedCheck_3785_ == 0)
{
v___x_3741_ = v___x_3738_;
v_isShared_3742_ = v_isSharedCheck_3785_;
goto v_resetjp_3740_;
}
else
{
lean_inc(v_val_3739_);
lean_dec(v___x_3738_);
v___x_3741_ = lean_box(0);
v_isShared_3742_ = v_isSharedCheck_3785_;
goto v_resetjp_3740_;
}
v_resetjp_3740_:
{
lean_object* v___x_3743_; 
v___x_3743_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_3729_, v_a_3714_);
if (lean_obj_tag(v___x_3743_) == 1)
{
lean_object* v_val_3744_; lean_object* v___x_3746_; uint8_t v_isShared_3747_; uint8_t v_isSharedCheck_3775_; 
lean_del_object(v___x_3741_);
lean_dec(v_a_3714_);
v_val_3744_ = lean_ctor_get(v___x_3743_, 0);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___x_3743_);
if (v_isSharedCheck_3775_ == 0)
{
v___x_3746_ = v___x_3743_;
v_isShared_3747_ = v_isSharedCheck_3775_;
goto v_resetjp_3745_;
}
else
{
lean_inc(v_val_3744_);
lean_dec(v___x_3743_);
v___x_3746_ = lean_box(0);
v_isShared_3747_ = v_isSharedCheck_3775_;
goto v_resetjp_3745_;
}
v_resetjp_3745_:
{
uint8_t v___x_3748_; 
v___x_3748_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_3733_, v_val_3709_);
if (v___x_3748_ == 0)
{
lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3752_; 
lean_inc(v_val_3709_);
v___x_3749_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3749_, 0, v_val_3709_);
lean_ctor_set(v___x_3749_, 1, v_fst_3724_);
lean_ctor_set(v___x_3749_, 2, v_val_3739_);
v___x_3750_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_3750_, 0, v___x_3749_);
lean_ctor_set(v___x_3750_, 1, v_val_3744_);
lean_ctor_set(v___x_3750_, 2, v_a_3715_);
lean_ctor_set(v___x_3750_, 3, v_a_3716_);
lean_ctor_set(v___x_3750_, 4, v_a_3717_);
lean_ctor_set_uint8(v___x_3750_, sizeof(void*)*5, v_b_3705_);
if (v_isShared_3747_ == 0)
{
lean_ctor_set_tag(v___x_3746_, 6);
lean_ctor_set(v___x_3746_, 0, v___x_3750_);
v___x_3752_ = v___x_3746_;
goto v_reusejp_3751_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v___x_3750_);
v___x_3752_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3751_;
}
v_reusejp_3751_:
{
lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3757_; 
v___x_3753_ = lean_box(0);
lean_inc(v_val_3709_);
v___x_3754_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_3733_, v_val_3709_, v___x_3752_);
v___x_3755_ = lean_array_push(v_constOrder_3734_, v_val_3709_);
if (v_isShared_3737_ == 0)
{
lean_ctor_set(v___x_3736_, 6, v___x_3755_);
lean_ctor_set(v___x_3736_, 5, v___x_3754_);
v___x_3757_ = v___x_3736_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3764_; 
v_reuseFailAlloc_3764_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3764_, 0, v_stream_3728_);
lean_ctor_set(v_reuseFailAlloc_3764_, 1, v_nameMap_3729_);
lean_ctor_set(v_reuseFailAlloc_3764_, 2, v_levelMap_3730_);
lean_ctor_set(v_reuseFailAlloc_3764_, 3, v_exprMap_3731_);
lean_ctor_set(v_reuseFailAlloc_3764_, 4, v_recursorRuleMap_3732_);
lean_ctor_set(v_reuseFailAlloc_3764_, 5, v___x_3754_);
lean_ctor_set(v_reuseFailAlloc_3764_, 6, v___x_3755_);
v___x_3757_ = v_reuseFailAlloc_3764_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
lean_object* v___x_3759_; 
if (v_isShared_3727_ == 0)
{
lean_ctor_set(v___x_3726_, 1, v___x_3757_);
lean_ctor_set(v___x_3726_, 0, v___x_3753_);
v___x_3759_ = v___x_3726_;
goto v_reusejp_3758_;
}
else
{
lean_object* v_reuseFailAlloc_3763_; 
v_reuseFailAlloc_3763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3763_, 0, v___x_3753_);
lean_ctor_set(v_reuseFailAlloc_3763_, 1, v___x_3757_);
v___x_3759_ = v_reuseFailAlloc_3763_;
goto v_reusejp_3758_;
}
v_reusejp_3758_:
{
lean_object* v___x_3761_; 
if (v_isShared_3722_ == 0)
{
lean_ctor_set(v___x_3721_, 0, v___x_3759_);
v___x_3761_ = v___x_3721_;
goto v_reusejp_3760_;
}
else
{
lean_object* v_reuseFailAlloc_3762_; 
v_reuseFailAlloc_3762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3762_, 0, v___x_3759_);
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
}
else
{
lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3770_; 
lean_dec(v_val_3744_);
lean_dec(v_val_3739_);
lean_del_object(v___x_3736_);
lean_dec_ref(v_constOrder_3734_);
lean_dec_ref(v_constMap_3733_);
lean_dec_ref(v_recursorRuleMap_3732_);
lean_dec_ref(v_exprMap_3731_);
lean_dec_ref(v_levelMap_3730_);
lean_dec_ref(v_nameMap_3729_);
lean_dec_ref(v_stream_3728_);
lean_del_object(v___x_3726_);
lean_dec(v_fst_3724_);
lean_dec(v_a_3717_);
lean_dec(v_a_3716_);
lean_dec(v_a_3715_);
v___x_3766_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_3767_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3709_, v___x_3748_);
v___x_3768_ = lean_string_append(v___x_3766_, v___x_3767_);
lean_dec_ref(v___x_3767_);
if (v_isShared_3747_ == 0)
{
lean_ctor_set_tag(v___x_3746_, 18);
lean_ctor_set(v___x_3746_, 0, v___x_3768_);
v___x_3770_ = v___x_3746_;
goto v_reusejp_3769_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v___x_3768_);
v___x_3770_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3769_;
}
v_reusejp_3769_:
{
lean_object* v___x_3772_; 
if (v_isShared_3722_ == 0)
{
lean_ctor_set_tag(v___x_3721_, 1);
lean_ctor_set(v___x_3721_, 0, v___x_3770_);
v___x_3772_ = v___x_3721_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3773_; 
v_reuseFailAlloc_3773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3773_, 0, v___x_3770_);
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
else
{
lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3780_; 
lean_dec(v___x_3743_);
lean_dec(v_val_3739_);
lean_del_object(v___x_3736_);
lean_dec_ref(v_constOrder_3734_);
lean_dec_ref(v_constMap_3733_);
lean_dec_ref(v_recursorRuleMap_3732_);
lean_dec_ref(v_exprMap_3731_);
lean_dec_ref(v_levelMap_3730_);
lean_dec_ref(v_nameMap_3729_);
lean_dec_ref(v_stream_3728_);
lean_del_object(v___x_3726_);
lean_dec(v_fst_3724_);
lean_dec(v_a_3717_);
lean_dec(v_a_3716_);
lean_dec(v_a_3715_);
lean_dec(v_val_3709_);
v___x_3776_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_3777_ = l_Nat_reprFast(v_a_3714_);
v___x_3778_ = lean_string_append(v___x_3776_, v___x_3777_);
lean_dec_ref(v___x_3777_);
if (v_isShared_3742_ == 0)
{
lean_ctor_set_tag(v___x_3741_, 18);
lean_ctor_set(v___x_3741_, 0, v___x_3778_);
v___x_3780_ = v___x_3741_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v___x_3778_);
v___x_3780_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
lean_object* v___x_3782_; 
if (v_isShared_3722_ == 0)
{
lean_ctor_set_tag(v___x_3721_, 1);
lean_ctor_set(v___x_3721_, 0, v___x_3780_);
v___x_3782_ = v___x_3721_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3783_; 
v_reuseFailAlloc_3783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3783_, 0, v___x_3780_);
v___x_3782_ = v_reuseFailAlloc_3783_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
return v___x_3782_;
}
}
}
}
}
else
{
lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3790_; 
lean_dec(v___x_3738_);
lean_del_object(v___x_3736_);
lean_dec_ref(v_constOrder_3734_);
lean_dec_ref(v_constMap_3733_);
lean_dec_ref(v_recursorRuleMap_3732_);
lean_dec_ref(v_exprMap_3731_);
lean_dec_ref(v_levelMap_3730_);
lean_dec_ref(v_nameMap_3729_);
lean_dec_ref(v_stream_3728_);
lean_del_object(v___x_3726_);
lean_dec(v_fst_3724_);
lean_dec(v_a_3717_);
lean_dec(v_a_3716_);
lean_dec(v_a_3715_);
lean_dec(v_a_3714_);
lean_dec(v_val_3709_);
v___x_3786_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_3787_ = l_Nat_reprFast(v_a_3713_);
v___x_3788_ = lean_string_append(v___x_3786_, v___x_3787_);
lean_dec_ref(v___x_3787_);
if (v_isShared_3712_ == 0)
{
lean_ctor_set_tag(v___x_3711_, 18);
lean_ctor_set(v___x_3711_, 0, v___x_3788_);
v___x_3790_ = v___x_3711_;
goto v_reusejp_3789_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v___x_3788_);
v___x_3790_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3789_;
}
v_reusejp_3789_:
{
lean_object* v___x_3792_; 
if (v_isShared_3722_ == 0)
{
lean_ctor_set_tag(v___x_3721_, 1);
lean_ctor_set(v___x_3721_, 0, v___x_3790_);
v___x_3792_ = v___x_3721_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v___x_3790_);
v___x_3792_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
return v___x_3792_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3798_; lean_object* v___x_3800_; uint8_t v_isShared_3801_; uint8_t v_isSharedCheck_3805_; 
lean_dec(v_a_3717_);
lean_dec(v_a_3716_);
lean_dec(v_a_3715_);
lean_dec(v_a_3714_);
lean_dec(v_a_3713_);
lean_del_object(v___x_3711_);
lean_dec(v_val_3709_);
v_a_3798_ = lean_ctor_get(v___x_3718_, 0);
v_isSharedCheck_3805_ = !lean_is_exclusive(v___x_3718_);
if (v_isSharedCheck_3805_ == 0)
{
v___x_3800_ = v___x_3718_;
v_isShared_3801_ = v_isSharedCheck_3805_;
goto v_resetjp_3799_;
}
else
{
lean_inc(v_a_3798_);
lean_dec(v___x_3718_);
v___x_3800_ = lean_box(0);
v_isShared_3801_ = v_isSharedCheck_3805_;
goto v_resetjp_3799_;
}
v_resetjp_3799_:
{
lean_object* v___x_3803_; 
if (v_isShared_3801_ == 0)
{
v___x_3803_ = v___x_3800_;
goto v_reusejp_3802_;
}
else
{
lean_object* v_reuseFailAlloc_3804_; 
v_reuseFailAlloc_3804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3804_, 0, v_a_3798_);
v___x_3803_ = v_reuseFailAlloc_3804_;
goto v_reusejp_3802_;
}
v_reusejp_3802_:
{
return v___x_3803_;
}
}
}
}
}
else
{
lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3811_; 
lean_dec(v___x_3708_);
lean_dec(v_mantissa_3695_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec_ref(v_a_3615_);
v___x_3807_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_3808_ = l_Nat_reprFast(v_a_3707_);
v___x_3809_ = lean_string_append(v___x_3807_, v___x_3808_);
lean_dec_ref(v___x_3808_);
if (v_isShared_3704_ == 0)
{
lean_ctor_set_tag(v___x_3703_, 18);
lean_ctor_set(v___x_3703_, 0, v___x_3809_);
v___x_3811_ = v___x_3703_;
goto v_reusejp_3810_;
}
else
{
lean_object* v_reuseFailAlloc_3815_; 
v_reuseFailAlloc_3815_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3815_, 0, v___x_3809_);
v___x_3811_ = v_reuseFailAlloc_3815_;
goto v_reusejp_3810_;
}
v_reusejp_3810_:
{
lean_object* v___x_3813_; 
if (v_isShared_3694_ == 0)
{
lean_ctor_set_tag(v___x_3693_, 1);
lean_ctor_set(v___x_3693_, 0, v___x_3811_);
v___x_3813_ = v___x_3693_;
goto v_reusejp_3812_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v___x_3811_);
v___x_3813_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3812_;
}
v_reusejp_3812_:
{
return v___x_3813_;
}
}
}
}
else
{
lean_del_object(v___x_3703_);
lean_dec(v_val_3701_);
lean_dec(v_mantissa_3695_);
lean_del_object(v___x_3693_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3638_;
}
}
}
else
{
lean_dec(v___x_3700_);
lean_dec(v_mantissa_3695_);
lean_del_object(v___x_3693_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3638_;
}
}
}
else
{
lean_dec(v_exponent_3696_);
lean_dec(v_mantissa_3695_);
lean_del_object(v___x_3693_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3635_;
}
}
}
else
{
lean_dec(v_val_3690_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3635_;
}
}
else
{
lean_dec(v___x_3689_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3635_;
}
}
}
else
{
lean_dec(v_exponent_3685_);
lean_dec(v_mantissa_3684_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3632_;
}
}
else
{
lean_dec(v_val_3682_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3632_;
}
}
else
{
lean_dec(v___x_3681_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3632_;
}
}
}
else
{
lean_dec(v_exponent_3677_);
lean_dec(v_mantissa_3676_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3629_;
}
}
else
{
lean_dec(v_val_3674_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3629_;
}
}
else
{
lean_dec(v___x_3673_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3629_;
}
}
}
else
{
lean_dec(v_exponent_3669_);
lean_dec(v_mantissa_3668_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3626_;
}
}
else
{
lean_dec(v_val_3666_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3626_;
}
}
else
{
lean_dec(v___x_3665_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3626_;
}
}
}
else
{
lean_dec(v_exponent_3661_);
lean_dec(v_mantissa_3660_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3623_;
}
}
else
{
lean_dec(v_val_3658_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3623_;
}
}
else
{
lean_dec(v___x_3657_);
lean_dec_ref(v_elems_3655_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3623_;
}
}
else
{
lean_dec(v_val_3654_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3620_;
}
}
else
{
lean_dec(v___x_3653_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3620_;
}
}
}
else
{
lean_dec(v_exponent_3647_);
lean_dec(v_mantissa_3646_);
lean_dec_ref(v_a_3615_);
goto v___jp_3617_;
}
}
else
{
lean_dec(v_val_3644_);
lean_dec_ref(v_a_3615_);
goto v___jp_3617_;
}
}
else
{
lean_dec(v___x_3643_);
lean_dec_ref(v_a_3615_);
goto v___jp_3617_;
}
}
else
{
lean_object* v___x_3818_; lean_object* v___x_3819_; 
lean_dec_ref(v_a_3615_);
v___x_3818_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3819_, 0, v___x_3818_);
return v___x_3819_;
}
v___jp_3617_:
{
lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3618_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3619_, 0, v___x_3618_);
return v___x_3619_;
}
v___jp_3620_:
{
lean_object* v___x_3621_; lean_object* v___x_3622_; 
v___x_3621_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3622_, 0, v___x_3621_);
return v___x_3622_;
}
v___jp_3623_:
{
lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3624_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3625_, 0, v___x_3624_);
return v___x_3625_;
}
v___jp_3626_:
{
lean_object* v___x_3627_; lean_object* v___x_3628_; 
v___x_3627_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3628_, 0, v___x_3627_);
return v___x_3628_;
}
v___jp_3629_:
{
lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___x_3630_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3631_, 0, v___x_3630_);
return v___x_3631_;
}
v___jp_3632_:
{
lean_object* v___x_3633_; lean_object* v___x_3634_; 
v___x_3633_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3634_, 0, v___x_3633_);
return v___x_3634_;
}
v___jp_3635_:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___x_3636_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3637_, 0, v___x_3636_);
return v___x_3637_;
}
v___jp_3638_:
{
lean_object* v___x_3639_; lean_object* v___x_3640_; 
v___x_3639_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___closed__1));
v___x_3640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3640_, 0, v___x_3639_);
return v___x_3640_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo___boxed(lean_object* v_json_3820_, lean_object* v_a_3821_, lean_object* v_a_3822_){
_start:
{
lean_object* v_res_3823_; 
v_res_3823_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo(v_json_3820_, v_a_3821_);
lean_dec(v_json_3820_);
return v_res_3823_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0(lean_object* v_x_3829_, lean_object* v_x_3830_, lean_object* v___y_3831_){
_start:
{
if (lean_obj_tag(v_x_3829_) == 0)
{
lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; 
v___x_3842_ = l_List_reverse___redArg(v_x_3830_);
v___x_3843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3843_, 0, v___x_3842_);
lean_ctor_set(v___x_3843_, 1, v___y_3831_);
v___x_3844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3844_, 0, v___x_3843_);
return v___x_3844_;
}
else
{
lean_object* v_head_3845_; 
v_head_3845_ = lean_ctor_get(v_x_3829_, 0);
lean_inc(v_head_3845_);
if (lean_obj_tag(v_head_3845_) == 5)
{
lean_object* v_tail_3846_; lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3921_; 
v_tail_3846_ = lean_ctor_get(v_x_3829_, 1);
v_isSharedCheck_3921_ = !lean_is_exclusive(v_x_3829_);
if (v_isSharedCheck_3921_ == 0)
{
lean_object* v_unused_3922_; 
v_unused_3922_ = lean_ctor_get(v_x_3829_, 0);
lean_dec(v_unused_3922_);
v___x_3848_ = v_x_3829_;
v_isShared_3849_ = v_isSharedCheck_3921_;
goto v_resetjp_3847_;
}
else
{
lean_inc(v_tail_3846_);
lean_dec(v_x_3829_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3921_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
lean_object* v_kvPairs_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; 
v_kvPairs_3850_ = lean_ctor_get(v_head_3845_, 0);
lean_inc(v_kvPairs_3850_);
lean_dec_ref_known(v_head_3845_, 1);
v___x_3851_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo___closed__3));
v___x_3852_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3850_, v___x_3851_);
if (lean_obj_tag(v___x_3852_) == 1)
{
lean_object* v_val_3853_; 
v_val_3853_ = lean_ctor_get(v___x_3852_, 0);
lean_inc(v_val_3853_);
lean_dec_ref_known(v___x_3852_, 1);
if (lean_obj_tag(v_val_3853_) == 2)
{
lean_object* v_n_3854_; lean_object* v_mantissa_3855_; lean_object* v_exponent_3856_; lean_object* v_natZero_3857_; lean_object* v_intZero_3858_; uint8_t v_isNeg_3859_; 
v_n_3854_ = lean_ctor_get(v_val_3853_, 0);
lean_inc_ref(v_n_3854_);
lean_dec_ref_known(v_val_3853_, 1);
v_mantissa_3855_ = lean_ctor_get(v_n_3854_, 0);
lean_inc(v_mantissa_3855_);
v_exponent_3856_ = lean_ctor_get(v_n_3854_, 1);
lean_inc(v_exponent_3856_);
lean_dec_ref(v_n_3854_);
v_natZero_3857_ = lean_unsigned_to_nat(0u);
v_intZero_3858_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_3859_ = lean_int_dec_lt(v_mantissa_3855_, v_intZero_3858_);
if (v_isNeg_3859_ == 0)
{
uint8_t v___x_3860_; 
v___x_3860_ = lean_nat_dec_eq(v_exponent_3856_, v_natZero_3857_);
lean_dec(v_exponent_3856_);
if (v___x_3860_ == 0)
{
lean_dec(v_mantissa_3855_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3833_;
}
else
{
lean_object* v___x_3861_; lean_object* v___x_3862_; 
v___x_3861_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__2));
v___x_3862_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3850_, v___x_3861_);
if (lean_obj_tag(v___x_3862_) == 1)
{
lean_object* v_val_3863_; 
v_val_3863_ = lean_ctor_get(v___x_3862_, 0);
lean_inc(v_val_3863_);
lean_dec_ref_known(v___x_3862_, 1);
if (lean_obj_tag(v_val_3863_) == 2)
{
lean_object* v_n_3864_; lean_object* v_mantissa_3865_; lean_object* v_exponent_3866_; uint8_t v_isNeg_3867_; 
v_n_3864_ = lean_ctor_get(v_val_3863_, 0);
lean_inc_ref(v_n_3864_);
lean_dec_ref_known(v_val_3863_, 1);
v_mantissa_3865_ = lean_ctor_get(v_n_3864_, 0);
lean_inc(v_mantissa_3865_);
v_exponent_3866_ = lean_ctor_get(v_n_3864_, 1);
lean_inc(v_exponent_3866_);
lean_dec_ref(v_n_3864_);
v_isNeg_3867_ = lean_int_dec_lt(v_mantissa_3865_, v_intZero_3858_);
if (v_isNeg_3867_ == 0)
{
uint8_t v___x_3868_; 
v___x_3868_ = lean_nat_dec_eq(v_exponent_3866_, v_natZero_3857_);
lean_dec(v_exponent_3866_);
if (v___x_3868_ == 0)
{
lean_dec(v_mantissa_3865_);
lean_dec(v_mantissa_3855_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3836_;
}
else
{
lean_object* v___x_3869_; lean_object* v___x_3870_; 
v___x_3869_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__3));
v___x_3870_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3850_, v___x_3869_);
lean_dec(v_kvPairs_3850_);
if (lean_obj_tag(v___x_3870_) == 1)
{
lean_object* v_val_3871_; lean_object* v___x_3873_; uint8_t v_isShared_3874_; uint8_t v_isSharedCheck_3920_; 
v_val_3871_ = lean_ctor_get(v___x_3870_, 0);
v_isSharedCheck_3920_ = !lean_is_exclusive(v___x_3870_);
if (v_isSharedCheck_3920_ == 0)
{
v___x_3873_ = v___x_3870_;
v_isShared_3874_ = v_isSharedCheck_3920_;
goto v_resetjp_3872_;
}
else
{
lean_inc(v_val_3871_);
lean_dec(v___x_3870_);
v___x_3873_ = lean_box(0);
v_isShared_3874_ = v_isSharedCheck_3920_;
goto v_resetjp_3872_;
}
v_resetjp_3872_:
{
if (lean_obj_tag(v_val_3871_) == 2)
{
lean_object* v_n_3875_; lean_object* v___x_3877_; uint8_t v_isShared_3878_; uint8_t v_isSharedCheck_3919_; 
v_n_3875_ = lean_ctor_get(v_val_3871_, 0);
v_isSharedCheck_3919_ = !lean_is_exclusive(v_val_3871_);
if (v_isSharedCheck_3919_ == 0)
{
v___x_3877_ = v_val_3871_;
v_isShared_3878_ = v_isSharedCheck_3919_;
goto v_resetjp_3876_;
}
else
{
lean_inc(v_n_3875_);
lean_dec(v_val_3871_);
v___x_3877_ = lean_box(0);
v_isShared_3878_ = v_isSharedCheck_3919_;
goto v_resetjp_3876_;
}
v_resetjp_3876_:
{
lean_object* v_mantissa_3879_; lean_object* v_exponent_3880_; uint8_t v_isNeg_3881_; 
v_mantissa_3879_ = lean_ctor_get(v_n_3875_, 0);
lean_inc(v_mantissa_3879_);
v_exponent_3880_ = lean_ctor_get(v_n_3875_, 1);
lean_inc(v_exponent_3880_);
lean_dec_ref(v_n_3875_);
v_isNeg_3881_ = lean_int_dec_lt(v_mantissa_3879_, v_intZero_3858_);
if (v_isNeg_3881_ == 0)
{
uint8_t v___x_3882_; 
v___x_3882_ = lean_nat_dec_eq(v_exponent_3880_, v_natZero_3857_);
lean_dec(v_exponent_3880_);
if (v___x_3882_ == 0)
{
lean_dec(v_mantissa_3879_);
lean_del_object(v___x_3877_);
lean_del_object(v___x_3873_);
lean_dec(v_mantissa_3865_);
lean_dec(v_mantissa_3855_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3839_;
}
else
{
lean_object* v_nameMap_3883_; lean_object* v_exprMap_3884_; lean_object* v_a_3885_; lean_object* v___x_3886_; 
v_nameMap_3883_ = lean_ctor_get(v___y_3831_, 1);
v_exprMap_3884_ = lean_ctor_get(v___y_3831_, 3);
v_a_3885_ = lean_nat_abs(v_mantissa_3855_);
lean_dec(v_mantissa_3855_);
v___x_3886_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_3883_, v_a_3885_);
if (lean_obj_tag(v___x_3886_) == 1)
{
lean_object* v_val_3887_; lean_object* v___x_3889_; uint8_t v_isShared_3890_; uint8_t v_isSharedCheck_3909_; 
lean_dec(v_a_3885_);
lean_del_object(v___x_3873_);
v_val_3887_ = lean_ctor_get(v___x_3886_, 0);
v_isSharedCheck_3909_ = !lean_is_exclusive(v___x_3886_);
if (v_isSharedCheck_3909_ == 0)
{
v___x_3889_ = v___x_3886_;
v_isShared_3890_ = v_isSharedCheck_3909_;
goto v_resetjp_3888_;
}
else
{
lean_inc(v_val_3887_);
lean_dec(v___x_3886_);
v___x_3889_ = lean_box(0);
v_isShared_3890_ = v_isSharedCheck_3909_;
goto v_resetjp_3888_;
}
v_resetjp_3888_:
{
lean_object* v_a_3891_; lean_object* v___x_3892_; 
v_a_3891_ = lean_nat_abs(v_mantissa_3879_);
lean_dec(v_mantissa_3879_);
v___x_3892_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_3884_, v_a_3891_);
if (lean_obj_tag(v___x_3892_) == 1)
{
lean_object* v_val_3893_; lean_object* v_a_3894_; lean_object* v___x_3895_; lean_object* v___x_3897_; 
lean_dec(v_a_3891_);
lean_del_object(v___x_3889_);
lean_del_object(v___x_3877_);
v_val_3893_ = lean_ctor_get(v___x_3892_, 0);
lean_inc(v_val_3893_);
lean_dec_ref_known(v___x_3892_, 1);
v_a_3894_ = lean_nat_abs(v_mantissa_3865_);
lean_dec(v_mantissa_3865_);
v___x_3895_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3895_, 0, v_val_3887_);
lean_ctor_set(v___x_3895_, 1, v_a_3894_);
lean_ctor_set(v___x_3895_, 2, v_val_3893_);
if (v_isShared_3849_ == 0)
{
lean_ctor_set(v___x_3848_, 1, v_x_3830_);
lean_ctor_set(v___x_3848_, 0, v___x_3895_);
v___x_3897_ = v___x_3848_;
goto v_reusejp_3896_;
}
else
{
lean_object* v_reuseFailAlloc_3899_; 
v_reuseFailAlloc_3899_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3899_, 0, v___x_3895_);
lean_ctor_set(v_reuseFailAlloc_3899_, 1, v_x_3830_);
v___x_3897_ = v_reuseFailAlloc_3899_;
goto v_reusejp_3896_;
}
v_reusejp_3896_:
{
v_x_3829_ = v_tail_3846_;
v_x_3830_ = v___x_3897_;
goto _start;
}
}
else
{
lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3904_; 
lean_dec(v___x_3892_);
lean_dec(v_val_3887_);
lean_dec(v_mantissa_3865_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
v___x_3900_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_3901_ = l_Nat_reprFast(v_a_3891_);
v___x_3902_ = lean_string_append(v___x_3900_, v___x_3901_);
lean_dec_ref(v___x_3901_);
if (v_isShared_3890_ == 0)
{
lean_ctor_set_tag(v___x_3889_, 18);
lean_ctor_set(v___x_3889_, 0, v___x_3902_);
v___x_3904_ = v___x_3889_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3908_; 
v_reuseFailAlloc_3908_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3908_, 0, v___x_3902_);
v___x_3904_ = v_reuseFailAlloc_3908_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
lean_object* v___x_3906_; 
if (v_isShared_3878_ == 0)
{
lean_ctor_set_tag(v___x_3877_, 1);
lean_ctor_set(v___x_3877_, 0, v___x_3904_);
v___x_3906_ = v___x_3877_;
goto v_reusejp_3905_;
}
else
{
lean_object* v_reuseFailAlloc_3907_; 
v_reuseFailAlloc_3907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3907_, 0, v___x_3904_);
v___x_3906_ = v_reuseFailAlloc_3907_;
goto v_reusejp_3905_;
}
v_reusejp_3905_:
{
return v___x_3906_;
}
}
}
}
}
else
{
lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3914_; 
lean_dec(v___x_3886_);
lean_dec(v_mantissa_3879_);
lean_dec(v_mantissa_3865_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
v___x_3910_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_3911_ = l_Nat_reprFast(v_a_3885_);
v___x_3912_ = lean_string_append(v___x_3910_, v___x_3911_);
lean_dec_ref(v___x_3911_);
if (v_isShared_3878_ == 0)
{
lean_ctor_set_tag(v___x_3877_, 18);
lean_ctor_set(v___x_3877_, 0, v___x_3912_);
v___x_3914_ = v___x_3877_;
goto v_reusejp_3913_;
}
else
{
lean_object* v_reuseFailAlloc_3918_; 
v_reuseFailAlloc_3918_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3918_, 0, v___x_3912_);
v___x_3914_ = v_reuseFailAlloc_3918_;
goto v_reusejp_3913_;
}
v_reusejp_3913_:
{
lean_object* v___x_3916_; 
if (v_isShared_3874_ == 0)
{
lean_ctor_set(v___x_3873_, 0, v___x_3914_);
v___x_3916_ = v___x_3873_;
goto v_reusejp_3915_;
}
else
{
lean_object* v_reuseFailAlloc_3917_; 
v_reuseFailAlloc_3917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3917_, 0, v___x_3914_);
v___x_3916_ = v_reuseFailAlloc_3917_;
goto v_reusejp_3915_;
}
v_reusejp_3915_:
{
return v___x_3916_;
}
}
}
}
}
else
{
lean_dec(v_exponent_3880_);
lean_dec(v_mantissa_3879_);
lean_del_object(v___x_3877_);
lean_del_object(v___x_3873_);
lean_dec(v_mantissa_3865_);
lean_dec(v_mantissa_3855_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3839_;
}
}
}
else
{
lean_del_object(v___x_3873_);
lean_dec(v_val_3871_);
lean_dec(v_mantissa_3865_);
lean_dec(v_mantissa_3855_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3839_;
}
}
}
else
{
lean_dec(v___x_3870_);
lean_dec(v_mantissa_3865_);
lean_dec(v_mantissa_3855_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3839_;
}
}
}
else
{
lean_dec(v_exponent_3866_);
lean_dec(v_mantissa_3865_);
lean_dec(v_mantissa_3855_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3836_;
}
}
else
{
lean_dec(v_val_3863_);
lean_dec(v_mantissa_3855_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3836_;
}
}
else
{
lean_dec(v___x_3862_);
lean_dec(v_mantissa_3855_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3836_;
}
}
}
else
{
lean_dec(v_exponent_3856_);
lean_dec(v_mantissa_3855_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3833_;
}
}
else
{
lean_dec(v_val_3853_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3833_;
}
}
else
{
lean_dec(v___x_3852_);
lean_dec(v_kvPairs_3850_);
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
goto v___jp_3833_;
}
}
}
else
{
lean_object* v___x_3923_; lean_object* v___x_3924_; 
lean_dec_ref_known(v_x_3829_, 2);
lean_dec(v_head_3845_);
lean_dec_ref(v___y_3831_);
lean_dec(v_x_3830_);
v___x_3923_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3924_, 0, v___x_3923_);
return v___x_3924_;
}
}
v___jp_3833_:
{
lean_object* v___x_3834_; lean_object* v___x_3835_; 
v___x_3834_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3834_);
return v___x_3835_;
}
v___jp_3836_:
{
lean_object* v___x_3837_; lean_object* v___x_3838_; 
v___x_3837_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3838_, 0, v___x_3837_);
return v___x_3838_;
}
v___jp_3839_:
{
lean_object* v___x_3840_; lean_object* v___x_3841_; 
v___x_3840_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3841_, 0, v___x_3840_);
return v___x_3841_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___boxed(lean_object* v_x_3925_, lean_object* v_x_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_){
_start:
{
lean_object* v_res_3929_; 
v_res_3929_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0(v_x_3925_, v_x_3926_, v___y_3927_);
return v_res_3929_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo(lean_object* v_json_3934_, lean_object* v_a_3935_){
_start:
{
if (lean_obj_tag(v_json_3934_) == 5)
{
lean_object* v_kvPairs_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; 
v_kvPairs_3970_ = lean_ctor_get(v_json_3934_, 0);
v___x_3971_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst___closed__0));
v___x_3972_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_3971_);
if (lean_obj_tag(v___x_3972_) == 1)
{
lean_object* v_val_3973_; 
v_val_3973_ = lean_ctor_get(v___x_3972_, 0);
lean_inc(v_val_3973_);
lean_dec_ref_known(v___x_3972_, 1);
if (lean_obj_tag(v_val_3973_) == 2)
{
lean_object* v_n_3974_; lean_object* v_mantissa_3975_; lean_object* v_exponent_3976_; lean_object* v_natZero_3977_; lean_object* v_intZero_3978_; uint8_t v_isNeg_3979_; 
v_n_3974_ = lean_ctor_get(v_val_3973_, 0);
lean_inc_ref(v_n_3974_);
lean_dec_ref_known(v_val_3973_, 1);
v_mantissa_3975_ = lean_ctor_get(v_n_3974_, 0);
lean_inc(v_mantissa_3975_);
v_exponent_3976_ = lean_ctor_get(v_n_3974_, 1);
lean_inc(v_exponent_3976_);
lean_dec_ref(v_n_3974_);
v_natZero_3977_ = lean_unsigned_to_nat(0u);
v_intZero_3978_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_3979_ = lean_int_dec_lt(v_mantissa_3975_, v_intZero_3978_);
if (v_isNeg_3979_ == 0)
{
uint8_t v___x_3980_; 
v___x_3980_ = lean_nat_dec_eq(v_exponent_3976_, v_natZero_3977_);
lean_dec(v_exponent_3976_);
if (v___x_3980_ == 0)
{
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3937_;
}
else
{
lean_object* v___x_3981_; lean_object* v___x_3982_; 
v___x_3981_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__2));
v___x_3982_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_3981_);
if (lean_obj_tag(v___x_3982_) == 1)
{
lean_object* v_val_3983_; 
v_val_3983_ = lean_ctor_get(v___x_3982_, 0);
lean_inc(v_val_3983_);
lean_dec_ref_known(v___x_3982_, 1);
if (lean_obj_tag(v_val_3983_) == 4)
{
lean_object* v_elems_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; 
v_elems_3984_ = lean_ctor_get(v_val_3983_, 0);
lean_inc_ref(v_elems_3984_);
lean_dec_ref_known(v_val_3983_, 1);
v___x_3985_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam___closed__2));
v___x_3986_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_3985_);
if (lean_obj_tag(v___x_3986_) == 1)
{
lean_object* v_val_3987_; 
v_val_3987_ = lean_ctor_get(v___x_3986_, 0);
lean_inc(v_val_3987_);
lean_dec_ref_known(v___x_3986_, 1);
if (lean_obj_tag(v_val_3987_) == 2)
{
lean_object* v_n_3988_; lean_object* v_mantissa_3989_; lean_object* v_exponent_3990_; uint8_t v_isNeg_3991_; 
v_n_3988_ = lean_ctor_get(v_val_3987_, 0);
lean_inc_ref(v_n_3988_);
lean_dec_ref_known(v_val_3987_, 1);
v_mantissa_3989_ = lean_ctor_get(v_n_3988_, 0);
lean_inc(v_mantissa_3989_);
v_exponent_3990_ = lean_ctor_get(v_n_3988_, 1);
lean_inc(v_exponent_3990_);
lean_dec_ref(v_n_3988_);
v_isNeg_3991_ = lean_int_dec_lt(v_mantissa_3989_, v_intZero_3978_);
if (v_isNeg_3991_ == 0)
{
uint8_t v___x_3992_; 
v___x_3992_ = lean_nat_dec_eq(v_exponent_3990_, v_natZero_3977_);
lean_dec(v_exponent_3990_);
if (v___x_3992_ == 0)
{
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3943_;
}
else
{
lean_object* v___x_3993_; lean_object* v___x_3994_; 
v___x_3993_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__4));
v___x_3994_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_3993_);
if (lean_obj_tag(v___x_3994_) == 1)
{
lean_object* v_val_3995_; 
v_val_3995_ = lean_ctor_get(v___x_3994_, 0);
lean_inc(v_val_3995_);
lean_dec_ref_known(v___x_3994_, 1);
if (lean_obj_tag(v_val_3995_) == 4)
{
lean_object* v_elems_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; 
v_elems_3996_ = lean_ctor_get(v_val_3995_, 0);
lean_inc_ref(v_elems_3996_);
lean_dec_ref_known(v_val_3995_, 1);
v___x_3997_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__2));
v___x_3998_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_3997_);
if (lean_obj_tag(v___x_3998_) == 1)
{
lean_object* v_val_3999_; 
v_val_3999_ = lean_ctor_get(v___x_3998_, 0);
lean_inc(v_val_3999_);
lean_dec_ref_known(v___x_3998_, 1);
if (lean_obj_tag(v_val_3999_) == 2)
{
lean_object* v_n_4000_; lean_object* v_mantissa_4001_; lean_object* v_exponent_4002_; uint8_t v_isNeg_4003_; 
v_n_4000_ = lean_ctor_get(v_val_3999_, 0);
lean_inc_ref(v_n_4000_);
lean_dec_ref_known(v_val_3999_, 1);
v_mantissa_4001_ = lean_ctor_get(v_n_4000_, 0);
lean_inc(v_mantissa_4001_);
v_exponent_4002_ = lean_ctor_get(v_n_4000_, 1);
lean_inc(v_exponent_4002_);
lean_dec_ref(v_n_4000_);
v_isNeg_4003_ = lean_int_dec_lt(v_mantissa_4001_, v_intZero_3978_);
if (v_isNeg_4003_ == 0)
{
uint8_t v___x_4004_; 
v___x_4004_ = lean_nat_dec_eq(v_exponent_4002_, v_natZero_3977_);
lean_dec(v_exponent_4002_);
if (v___x_4004_ == 0)
{
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3949_;
}
else
{
lean_object* v___x_4005_; lean_object* v___x_4006_; 
v___x_4005_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__3));
v___x_4006_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_4005_);
if (lean_obj_tag(v___x_4006_) == 1)
{
lean_object* v_val_4007_; 
v_val_4007_ = lean_ctor_get(v___x_4006_, 0);
lean_inc(v_val_4007_);
lean_dec_ref_known(v___x_4006_, 1);
if (lean_obj_tag(v_val_4007_) == 2)
{
lean_object* v_n_4008_; lean_object* v_mantissa_4009_; lean_object* v_exponent_4010_; uint8_t v_isNeg_4011_; 
v_n_4008_ = lean_ctor_get(v_val_4007_, 0);
lean_inc_ref(v_n_4008_);
lean_dec_ref_known(v_val_4007_, 1);
v_mantissa_4009_ = lean_ctor_get(v_n_4008_, 0);
lean_inc(v_mantissa_4009_);
v_exponent_4010_ = lean_ctor_get(v_n_4008_, 1);
lean_inc(v_exponent_4010_);
lean_dec_ref(v_n_4008_);
v_isNeg_4011_ = lean_int_dec_lt(v_mantissa_4009_, v_intZero_3978_);
if (v_isNeg_4011_ == 0)
{
uint8_t v___x_4012_; 
v___x_4012_ = lean_nat_dec_eq(v_exponent_4010_, v_natZero_3977_);
lean_dec(v_exponent_4010_);
if (v___x_4012_ == 0)
{
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3952_;
}
else
{
lean_object* v___x_4013_; lean_object* v___x_4014_; 
v___x_4013_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__0));
v___x_4014_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_4013_);
if (lean_obj_tag(v___x_4014_) == 1)
{
lean_object* v_val_4015_; 
v_val_4015_ = lean_ctor_get(v___x_4014_, 0);
lean_inc(v_val_4015_);
lean_dec_ref_known(v___x_4014_, 1);
if (lean_obj_tag(v_val_4015_) == 2)
{
lean_object* v_n_4016_; lean_object* v_mantissa_4017_; lean_object* v_exponent_4018_; uint8_t v_isNeg_4019_; 
v_n_4016_ = lean_ctor_get(v_val_4015_, 0);
lean_inc_ref(v_n_4016_);
lean_dec_ref_known(v_val_4015_, 1);
v_mantissa_4017_ = lean_ctor_get(v_n_4016_, 0);
lean_inc(v_mantissa_4017_);
v_exponent_4018_ = lean_ctor_get(v_n_4016_, 1);
lean_inc(v_exponent_4018_);
lean_dec_ref(v_n_4016_);
v_isNeg_4019_ = lean_int_dec_lt(v_mantissa_4017_, v_intZero_3978_);
if (v_isNeg_4019_ == 0)
{
uint8_t v___x_4020_; 
v___x_4020_ = lean_nat_dec_eq(v_exponent_4018_, v_natZero_3977_);
lean_dec(v_exponent_4018_);
if (v___x_4020_ == 0)
{
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3955_;
}
else
{
lean_object* v___x_4021_; lean_object* v___x_4022_; 
v___x_4021_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__1));
v___x_4022_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_4021_);
if (lean_obj_tag(v___x_4022_) == 1)
{
lean_object* v_val_4023_; 
v_val_4023_ = lean_ctor_get(v___x_4022_, 0);
lean_inc(v_val_4023_);
lean_dec_ref_known(v___x_4022_, 1);
if (lean_obj_tag(v_val_4023_) == 2)
{
lean_object* v_n_4024_; lean_object* v_mantissa_4025_; lean_object* v_exponent_4026_; uint8_t v_isNeg_4027_; 
v_n_4024_ = lean_ctor_get(v_val_4023_, 0);
lean_inc_ref(v_n_4024_);
lean_dec_ref_known(v_val_4023_, 1);
v_mantissa_4025_ = lean_ctor_get(v_n_4024_, 0);
lean_inc(v_mantissa_4025_);
v_exponent_4026_ = lean_ctor_get(v_n_4024_, 1);
lean_inc(v_exponent_4026_);
lean_dec_ref(v_n_4024_);
v_isNeg_4027_ = lean_int_dec_lt(v_mantissa_4025_, v_intZero_3978_);
if (v_isNeg_4027_ == 0)
{
uint8_t v___x_4028_; 
v___x_4028_ = lean_nat_dec_eq(v_exponent_4026_, v_natZero_3977_);
lean_dec(v_exponent_4026_);
if (v___x_4028_ == 0)
{
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3958_;
}
else
{
lean_object* v___x_4029_; lean_object* v___x_4030_; 
v___x_4029_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__2));
v___x_4030_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_4029_);
if (lean_obj_tag(v___x_4030_) == 1)
{
lean_object* v_val_4031_; 
v_val_4031_ = lean_ctor_get(v___x_4030_, 0);
lean_inc(v_val_4031_);
lean_dec_ref_known(v___x_4030_, 1);
if (lean_obj_tag(v_val_4031_) == 1)
{
uint8_t v_b_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; 
v_b_4032_ = lean_ctor_get_uint8(v_val_4031_, 0);
lean_dec_ref_known(v_val_4031_, 0);
v___x_4033_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___closed__3));
v___x_4034_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_4033_);
if (lean_obj_tag(v___x_4034_) == 1)
{
lean_object* v_val_4035_; 
v_val_4035_ = lean_ctor_get(v___x_4034_, 0);
lean_inc(v_val_4035_);
lean_dec_ref_known(v___x_4034_, 1);
if (lean_obj_tag(v_val_4035_) == 4)
{
lean_object* v_elems_4036_; lean_object* v___x_4038_; uint8_t v_isShared_4039_; uint8_t v_isSharedCheck_4174_; 
v_elems_4036_ = lean_ctor_get(v_val_4035_, 0);
v_isSharedCheck_4174_ = !lean_is_exclusive(v_val_4035_);
if (v_isSharedCheck_4174_ == 0)
{
v___x_4038_ = v_val_4035_;
v_isShared_4039_ = v_isSharedCheck_4174_;
goto v_resetjp_4037_;
}
else
{
lean_inc(v_elems_4036_);
lean_dec(v_val_4035_);
v___x_4038_ = lean_box(0);
v_isShared_4039_ = v_isSharedCheck_4174_;
goto v_resetjp_4037_;
}
v_resetjp_4037_:
{
lean_object* v___x_4040_; lean_object* v___x_4041_; 
v___x_4040_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo___closed__3));
v___x_4041_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_kvPairs_3970_, v___x_4040_);
if (lean_obj_tag(v___x_4041_) == 1)
{
lean_object* v_val_4042_; lean_object* v___x_4044_; uint8_t v_isShared_4045_; uint8_t v_isSharedCheck_4173_; 
v_val_4042_ = lean_ctor_get(v___x_4041_, 0);
v_isSharedCheck_4173_ = !lean_is_exclusive(v___x_4041_);
if (v_isSharedCheck_4173_ == 0)
{
v___x_4044_ = v___x_4041_;
v_isShared_4045_ = v_isSharedCheck_4173_;
goto v_resetjp_4043_;
}
else
{
lean_inc(v_val_4042_);
lean_dec(v___x_4041_);
v___x_4044_ = lean_box(0);
v_isShared_4045_ = v_isSharedCheck_4173_;
goto v_resetjp_4043_;
}
v_resetjp_4043_:
{
if (lean_obj_tag(v_val_4042_) == 1)
{
uint8_t v_b_4046_; lean_object* v_nameMap_4047_; lean_object* v_a_4048_; lean_object* v___x_4049_; 
v_b_4046_ = lean_ctor_get_uint8(v_val_4042_, 0);
lean_dec_ref_known(v_val_4042_, 0);
v_nameMap_4047_ = lean_ctor_get(v_a_3935_, 1);
v_a_4048_ = lean_nat_abs(v_mantissa_3975_);
lean_dec(v_mantissa_3975_);
v___x_4049_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_nameMap_4047_, v_a_4048_);
if (lean_obj_tag(v___x_4049_) == 1)
{
lean_object* v_val_4050_; lean_object* v___x_4052_; uint8_t v_isShared_4053_; uint8_t v_isSharedCheck_4163_; 
lean_dec(v_a_4048_);
lean_del_object(v___x_4044_);
lean_del_object(v___x_4038_);
v_val_4050_ = lean_ctor_get(v___x_4049_, 0);
v_isSharedCheck_4163_ = !lean_is_exclusive(v___x_4049_);
if (v_isSharedCheck_4163_ == 0)
{
v___x_4052_ = v___x_4049_;
v_isShared_4053_ = v_isSharedCheck_4163_;
goto v_resetjp_4051_;
}
else
{
lean_inc(v_val_4050_);
lean_dec(v___x_4049_);
v___x_4052_ = lean_box(0);
v_isShared_4053_ = v_isSharedCheck_4163_;
goto v_resetjp_4051_;
}
v_resetjp_4051_:
{
lean_object* v_a_4054_; lean_object* v_a_4055_; lean_object* v_a_4056_; lean_object* v_a_4057_; lean_object* v_a_4058_; lean_object* v___x_4059_; 
v_a_4054_ = lean_nat_abs(v_mantissa_3989_);
lean_dec(v_mantissa_3989_);
v_a_4055_ = lean_nat_abs(v_mantissa_4001_);
lean_dec(v_mantissa_4001_);
v_a_4056_ = lean_nat_abs(v_mantissa_4009_);
lean_dec(v_mantissa_4009_);
v_a_4057_ = lean_nat_abs(v_mantissa_4017_);
lean_dec(v_mantissa_4017_);
v_a_4058_ = lean_nat_abs(v_mantissa_4025_);
lean_dec(v_mantissa_4025_);
v___x_4059_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3984_, v_a_3935_);
if (lean_obj_tag(v___x_4059_) == 0)
{
lean_object* v_a_4060_; lean_object* v___x_4062_; uint8_t v_isShared_4063_; uint8_t v_isSharedCheck_4154_; 
v_a_4060_ = lean_ctor_get(v___x_4059_, 0);
v_isSharedCheck_4154_ = !lean_is_exclusive(v___x_4059_);
if (v_isSharedCheck_4154_ == 0)
{
v___x_4062_ = v___x_4059_;
v_isShared_4063_ = v_isSharedCheck_4154_;
goto v_resetjp_4061_;
}
else
{
lean_inc(v_a_4060_);
lean_dec(v___x_4059_);
v___x_4062_ = lean_box(0);
v_isShared_4063_ = v_isSharedCheck_4154_;
goto v_resetjp_4061_;
}
v_resetjp_4061_:
{
lean_object* v_snd_4064_; lean_object* v_fst_4065_; lean_object* v_exprMap_4066_; lean_object* v___x_4067_; 
v_snd_4064_ = lean_ctor_get(v_a_4060_, 1);
lean_inc(v_snd_4064_);
v_fst_4065_ = lean_ctor_get(v_a_4060_, 0);
lean_inc(v_fst_4065_);
lean_dec(v_a_4060_);
v_exprMap_4066_ = lean_ctor_get(v_snd_4064_, 3);
v___x_4067_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__1___redArg(v_exprMap_4066_, v_a_4054_);
if (lean_obj_tag(v___x_4067_) == 1)
{
lean_object* v_val_4068_; lean_object* v___x_4070_; uint8_t v_isShared_4071_; uint8_t v_isSharedCheck_4144_; 
lean_del_object(v___x_4062_);
lean_dec(v_a_4054_);
lean_del_object(v___x_4052_);
v_val_4068_ = lean_ctor_get(v___x_4067_, 0);
v_isSharedCheck_4144_ = !lean_is_exclusive(v___x_4067_);
if (v_isSharedCheck_4144_ == 0)
{
v___x_4070_ = v___x_4067_;
v_isShared_4071_ = v_isSharedCheck_4144_;
goto v_resetjp_4069_;
}
else
{
lean_inc(v_val_4068_);
lean_dec(v___x_4067_);
v___x_4070_ = lean_box(0);
v_isShared_4071_ = v_isSharedCheck_4144_;
goto v_resetjp_4069_;
}
v_resetjp_4069_:
{
lean_object* v___x_4072_; 
v___x_4072_ = l___private_LeanExport_Parse_0__LeanExport_Parse_getNameList(v_elems_3996_, v_snd_4064_);
if (lean_obj_tag(v___x_4072_) == 0)
{
lean_object* v_a_4073_; lean_object* v_fst_4074_; lean_object* v_snd_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; 
v_a_4073_ = lean_ctor_get(v___x_4072_, 0);
lean_inc(v_a_4073_);
lean_dec_ref_known(v___x_4072_, 1);
v_fst_4074_ = lean_ctor_get(v_a_4073_, 0);
lean_inc(v_fst_4074_);
v_snd_4075_ = lean_ctor_get(v_a_4073_, 1);
lean_inc(v_snd_4075_);
lean_dec(v_a_4073_);
v___x_4076_ = lean_array_to_list(v_elems_4036_);
v___x_4077_ = lean_box(0);
v___x_4078_ = l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0(v___x_4076_, v___x_4077_, v_snd_4075_);
if (lean_obj_tag(v___x_4078_) == 0)
{
lean_object* v_a_4079_; lean_object* v___x_4081_; uint8_t v_isShared_4082_; uint8_t v_isSharedCheck_4127_; 
v_a_4079_ = lean_ctor_get(v___x_4078_, 0);
v_isSharedCheck_4127_ = !lean_is_exclusive(v___x_4078_);
if (v_isSharedCheck_4127_ == 0)
{
v___x_4081_ = v___x_4078_;
v_isShared_4082_ = v_isSharedCheck_4127_;
goto v_resetjp_4080_;
}
else
{
lean_inc(v_a_4079_);
lean_dec(v___x_4078_);
v___x_4081_ = lean_box(0);
v_isShared_4082_ = v_isSharedCheck_4127_;
goto v_resetjp_4080_;
}
v_resetjp_4080_:
{
lean_object* v_snd_4083_; lean_object* v_fst_4084_; lean_object* v___x_4086_; uint8_t v_isShared_4087_; uint8_t v_isSharedCheck_4126_; 
v_snd_4083_ = lean_ctor_get(v_a_4079_, 1);
v_fst_4084_ = lean_ctor_get(v_a_4079_, 0);
v_isSharedCheck_4126_ = !lean_is_exclusive(v_a_4079_);
if (v_isSharedCheck_4126_ == 0)
{
v___x_4086_ = v_a_4079_;
v_isShared_4087_ = v_isSharedCheck_4126_;
goto v_resetjp_4085_;
}
else
{
lean_inc(v_snd_4083_);
lean_inc(v_fst_4084_);
lean_dec(v_a_4079_);
v___x_4086_ = lean_box(0);
v_isShared_4087_ = v_isSharedCheck_4126_;
goto v_resetjp_4085_;
}
v_resetjp_4085_:
{
lean_object* v_stream_4088_; lean_object* v_nameMap_4089_; lean_object* v_levelMap_4090_; lean_object* v_exprMap_4091_; lean_object* v_recursorRuleMap_4092_; lean_object* v_constMap_4093_; lean_object* v_constOrder_4094_; lean_object* v___x_4096_; uint8_t v_isShared_4097_; uint8_t v_isSharedCheck_4125_; 
v_stream_4088_ = lean_ctor_get(v_snd_4083_, 0);
v_nameMap_4089_ = lean_ctor_get(v_snd_4083_, 1);
v_levelMap_4090_ = lean_ctor_get(v_snd_4083_, 2);
v_exprMap_4091_ = lean_ctor_get(v_snd_4083_, 3);
v_recursorRuleMap_4092_ = lean_ctor_get(v_snd_4083_, 4);
v_constMap_4093_ = lean_ctor_get(v_snd_4083_, 5);
v_constOrder_4094_ = lean_ctor_get(v_snd_4083_, 6);
v_isSharedCheck_4125_ = !lean_is_exclusive(v_snd_4083_);
if (v_isSharedCheck_4125_ == 0)
{
v___x_4096_ = v_snd_4083_;
v_isShared_4097_ = v_isSharedCheck_4125_;
goto v_resetjp_4095_;
}
else
{
lean_inc(v_constOrder_4094_);
lean_inc(v_constMap_4093_);
lean_inc(v_recursorRuleMap_4092_);
lean_inc(v_exprMap_4091_);
lean_inc(v_levelMap_4090_);
lean_inc(v_nameMap_4089_);
lean_inc(v_stream_4088_);
lean_dec(v_snd_4083_);
v___x_4096_ = lean_box(0);
v_isShared_4097_ = v_isSharedCheck_4125_;
goto v_resetjp_4095_;
}
v_resetjp_4095_:
{
uint8_t v___x_4098_; 
v___x_4098_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__0___redArg(v_constMap_4093_, v_val_4050_);
if (v___x_4098_ == 0)
{
lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4102_; 
lean_inc(v_val_4050_);
v___x_4099_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4099_, 0, v_val_4050_);
lean_ctor_set(v___x_4099_, 1, v_fst_4065_);
lean_ctor_set(v___x_4099_, 2, v_val_4068_);
v___x_4100_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_4100_, 0, v___x_4099_);
lean_ctor_set(v___x_4100_, 1, v_fst_4074_);
lean_ctor_set(v___x_4100_, 2, v_a_4055_);
lean_ctor_set(v___x_4100_, 3, v_a_4056_);
lean_ctor_set(v___x_4100_, 4, v_a_4057_);
lean_ctor_set(v___x_4100_, 5, v_a_4058_);
lean_ctor_set(v___x_4100_, 6, v_fst_4084_);
lean_ctor_set_uint8(v___x_4100_, sizeof(void*)*7, v_b_4032_);
lean_ctor_set_uint8(v___x_4100_, sizeof(void*)*7 + 1, v_b_4046_);
if (v_isShared_4071_ == 0)
{
lean_ctor_set_tag(v___x_4070_, 7);
lean_ctor_set(v___x_4070_, 0, v___x_4100_);
v___x_4102_ = v___x_4070_;
goto v_reusejp_4101_;
}
else
{
lean_object* v_reuseFailAlloc_4115_; 
v_reuseFailAlloc_4115_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4115_, 0, v___x_4100_);
v___x_4102_ = v_reuseFailAlloc_4115_;
goto v_reusejp_4101_;
}
v_reusejp_4101_:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4107_; 
v___x_4103_ = lean_box(0);
lean_inc(v_val_4050_);
v___x_4104_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo_spec__1___redArg(v_constMap_4093_, v_val_4050_, v___x_4102_);
v___x_4105_ = lean_array_push(v_constOrder_4094_, v_val_4050_);
if (v_isShared_4097_ == 0)
{
lean_ctor_set(v___x_4096_, 6, v___x_4105_);
lean_ctor_set(v___x_4096_, 5, v___x_4104_);
v___x_4107_ = v___x_4096_;
goto v_reusejp_4106_;
}
else
{
lean_object* v_reuseFailAlloc_4114_; 
v_reuseFailAlloc_4114_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4114_, 0, v_stream_4088_);
lean_ctor_set(v_reuseFailAlloc_4114_, 1, v_nameMap_4089_);
lean_ctor_set(v_reuseFailAlloc_4114_, 2, v_levelMap_4090_);
lean_ctor_set(v_reuseFailAlloc_4114_, 3, v_exprMap_4091_);
lean_ctor_set(v_reuseFailAlloc_4114_, 4, v_recursorRuleMap_4092_);
lean_ctor_set(v_reuseFailAlloc_4114_, 5, v___x_4104_);
lean_ctor_set(v_reuseFailAlloc_4114_, 6, v___x_4105_);
v___x_4107_ = v_reuseFailAlloc_4114_;
goto v_reusejp_4106_;
}
v_reusejp_4106_:
{
lean_object* v___x_4109_; 
if (v_isShared_4087_ == 0)
{
lean_ctor_set(v___x_4086_, 1, v___x_4107_);
lean_ctor_set(v___x_4086_, 0, v___x_4103_);
v___x_4109_ = v___x_4086_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4113_; 
v_reuseFailAlloc_4113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4113_, 0, v___x_4103_);
lean_ctor_set(v_reuseFailAlloc_4113_, 1, v___x_4107_);
v___x_4109_ = v_reuseFailAlloc_4113_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
lean_object* v___x_4111_; 
if (v_isShared_4082_ == 0)
{
lean_ctor_set(v___x_4081_, 0, v___x_4109_);
v___x_4111_ = v___x_4081_;
goto v_reusejp_4110_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v___x_4109_);
v___x_4111_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4110_;
}
v_reusejp_4110_:
{
return v___x_4111_;
}
}
}
}
}
else
{
lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4120_; 
lean_del_object(v___x_4096_);
lean_dec_ref(v_constOrder_4094_);
lean_dec_ref(v_constMap_4093_);
lean_dec_ref(v_recursorRuleMap_4092_);
lean_dec_ref(v_exprMap_4091_);
lean_dec_ref(v_levelMap_4090_);
lean_dec_ref(v_nameMap_4089_);
lean_dec_ref(v_stream_4088_);
lean_del_object(v___x_4086_);
lean_dec(v_fst_4084_);
lean_dec(v_fst_4074_);
lean_dec(v_val_4068_);
lean_dec(v_fst_4065_);
lean_dec(v_a_4058_);
lean_dec(v_a_4057_);
lean_dec(v_a_4056_);
lean_dec(v_a_4055_);
v___x_4116_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addConst___closed__2));
v___x_4117_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_4050_, v___x_4098_);
v___x_4118_ = lean_string_append(v___x_4116_, v___x_4117_);
lean_dec_ref(v___x_4117_);
if (v_isShared_4071_ == 0)
{
lean_ctor_set_tag(v___x_4070_, 18);
lean_ctor_set(v___x_4070_, 0, v___x_4118_);
v___x_4120_ = v___x_4070_;
goto v_reusejp_4119_;
}
else
{
lean_object* v_reuseFailAlloc_4124_; 
v_reuseFailAlloc_4124_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4124_, 0, v___x_4118_);
v___x_4120_ = v_reuseFailAlloc_4124_;
goto v_reusejp_4119_;
}
v_reusejp_4119_:
{
lean_object* v___x_4122_; 
if (v_isShared_4082_ == 0)
{
lean_ctor_set_tag(v___x_4081_, 1);
lean_ctor_set(v___x_4081_, 0, v___x_4120_);
v___x_4122_ = v___x_4081_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v___x_4120_);
v___x_4122_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
return v___x_4122_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4128_; lean_object* v___x_4130_; uint8_t v_isShared_4131_; uint8_t v_isSharedCheck_4135_; 
lean_dec(v_fst_4074_);
lean_del_object(v___x_4070_);
lean_dec(v_val_4068_);
lean_dec(v_fst_4065_);
lean_dec(v_a_4058_);
lean_dec(v_a_4057_);
lean_dec(v_a_4056_);
lean_dec(v_a_4055_);
lean_dec(v_val_4050_);
v_a_4128_ = lean_ctor_get(v___x_4078_, 0);
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4078_);
if (v_isSharedCheck_4135_ == 0)
{
v___x_4130_ = v___x_4078_;
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
else
{
lean_inc(v_a_4128_);
lean_dec(v___x_4078_);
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
else
{
lean_object* v_a_4136_; lean_object* v___x_4138_; uint8_t v_isShared_4139_; uint8_t v_isSharedCheck_4143_; 
lean_del_object(v___x_4070_);
lean_dec(v_val_4068_);
lean_dec(v_fst_4065_);
lean_dec(v_a_4058_);
lean_dec(v_a_4057_);
lean_dec(v_a_4056_);
lean_dec(v_a_4055_);
lean_dec(v_val_4050_);
lean_dec_ref(v_elems_4036_);
v_a_4136_ = lean_ctor_get(v___x_4072_, 0);
v_isSharedCheck_4143_ = !lean_is_exclusive(v___x_4072_);
if (v_isSharedCheck_4143_ == 0)
{
v___x_4138_ = v___x_4072_;
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
else
{
lean_inc(v_a_4136_);
lean_dec(v___x_4072_);
v___x_4138_ = lean_box(0);
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
v_resetjp_4137_:
{
lean_object* v___x_4141_; 
if (v_isShared_4139_ == 0)
{
v___x_4141_ = v___x_4138_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v_a_4136_);
v___x_4141_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
return v___x_4141_;
}
}
}
}
}
else
{
lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4149_; 
lean_dec(v___x_4067_);
lean_dec(v_fst_4065_);
lean_dec(v_snd_4064_);
lean_dec(v_a_4058_);
lean_dec(v_a_4057_);
lean_dec(v_a_4056_);
lean_dec(v_a_4055_);
lean_dec(v_val_4050_);
lean_dec_ref(v_elems_4036_);
lean_dec_ref(v_elems_3996_);
v___x_4145_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getExpr___closed__0));
v___x_4146_ = l_Nat_reprFast(v_a_4054_);
v___x_4147_ = lean_string_append(v___x_4145_, v___x_4146_);
lean_dec_ref(v___x_4146_);
if (v_isShared_4053_ == 0)
{
lean_ctor_set_tag(v___x_4052_, 18);
lean_ctor_set(v___x_4052_, 0, v___x_4147_);
v___x_4149_ = v___x_4052_;
goto v_reusejp_4148_;
}
else
{
lean_object* v_reuseFailAlloc_4153_; 
v_reuseFailAlloc_4153_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4153_, 0, v___x_4147_);
v___x_4149_ = v_reuseFailAlloc_4153_;
goto v_reusejp_4148_;
}
v_reusejp_4148_:
{
lean_object* v___x_4151_; 
if (v_isShared_4063_ == 0)
{
lean_ctor_set_tag(v___x_4062_, 1);
lean_ctor_set(v___x_4062_, 0, v___x_4149_);
v___x_4151_ = v___x_4062_;
goto v_reusejp_4150_;
}
else
{
lean_object* v_reuseFailAlloc_4152_; 
v_reuseFailAlloc_4152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4152_, 0, v___x_4149_);
v___x_4151_ = v_reuseFailAlloc_4152_;
goto v_reusejp_4150_;
}
v_reusejp_4150_:
{
return v___x_4151_;
}
}
}
}
}
else
{
lean_object* v_a_4155_; lean_object* v___x_4157_; uint8_t v_isShared_4158_; uint8_t v_isSharedCheck_4162_; 
lean_dec(v_a_4058_);
lean_dec(v_a_4057_);
lean_dec(v_a_4056_);
lean_dec(v_a_4055_);
lean_dec(v_a_4054_);
lean_del_object(v___x_4052_);
lean_dec(v_val_4050_);
lean_dec_ref(v_elems_4036_);
lean_dec_ref(v_elems_3996_);
v_a_4155_ = lean_ctor_get(v___x_4059_, 0);
v_isSharedCheck_4162_ = !lean_is_exclusive(v___x_4059_);
if (v_isSharedCheck_4162_ == 0)
{
v___x_4157_ = v___x_4059_;
v_isShared_4158_ = v_isSharedCheck_4162_;
goto v_resetjp_4156_;
}
else
{
lean_inc(v_a_4155_);
lean_dec(v___x_4059_);
v___x_4157_ = lean_box(0);
v_isShared_4158_ = v_isSharedCheck_4162_;
goto v_resetjp_4156_;
}
v_resetjp_4156_:
{
lean_object* v___x_4160_; 
if (v_isShared_4158_ == 0)
{
v___x_4160_ = v___x_4157_;
goto v_reusejp_4159_;
}
else
{
lean_object* v_reuseFailAlloc_4161_; 
v_reuseFailAlloc_4161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4161_, 0, v_a_4155_);
v___x_4160_ = v_reuseFailAlloc_4161_;
goto v_reusejp_4159_;
}
v_reusejp_4159_:
{
return v___x_4160_;
}
}
}
}
}
else
{
lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4168_; 
lean_dec(v___x_4049_);
lean_dec_ref(v_elems_4036_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec_ref(v_a_3935_);
v___x_4164_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_getName___closed__2));
v___x_4165_ = l_Nat_reprFast(v_a_4048_);
v___x_4166_ = lean_string_append(v___x_4164_, v___x_4165_);
lean_dec_ref(v___x_4165_);
if (v_isShared_4045_ == 0)
{
lean_ctor_set_tag(v___x_4044_, 18);
lean_ctor_set(v___x_4044_, 0, v___x_4166_);
v___x_4168_ = v___x_4044_;
goto v_reusejp_4167_;
}
else
{
lean_object* v_reuseFailAlloc_4172_; 
v_reuseFailAlloc_4172_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4172_, 0, v___x_4166_);
v___x_4168_ = v_reuseFailAlloc_4172_;
goto v_reusejp_4167_;
}
v_reusejp_4167_:
{
lean_object* v___x_4170_; 
if (v_isShared_4039_ == 0)
{
lean_ctor_set_tag(v___x_4038_, 1);
lean_ctor_set(v___x_4038_, 0, v___x_4168_);
v___x_4170_ = v___x_4038_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4171_; 
v_reuseFailAlloc_4171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4171_, 0, v___x_4168_);
v___x_4170_ = v_reuseFailAlloc_4171_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
return v___x_4170_;
}
}
}
}
else
{
lean_del_object(v___x_4044_);
lean_dec(v_val_4042_);
lean_del_object(v___x_4038_);
lean_dec_ref(v_elems_4036_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3967_;
}
}
}
else
{
lean_dec(v___x_4041_);
lean_del_object(v___x_4038_);
lean_dec_ref(v_elems_4036_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3967_;
}
}
}
else
{
lean_dec(v_val_4035_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3964_;
}
}
else
{
lean_dec(v___x_4034_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3964_;
}
}
else
{
lean_dec(v_val_4031_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3961_;
}
}
else
{
lean_dec(v___x_4030_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3961_;
}
}
}
else
{
lean_dec(v_exponent_4026_);
lean_dec(v_mantissa_4025_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3958_;
}
}
else
{
lean_dec(v_val_4023_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3958_;
}
}
else
{
lean_dec(v___x_4022_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3958_;
}
}
}
else
{
lean_dec(v_exponent_4018_);
lean_dec(v_mantissa_4017_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3955_;
}
}
else
{
lean_dec(v_val_4015_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3955_;
}
}
else
{
lean_dec(v___x_4014_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3955_;
}
}
}
else
{
lean_dec(v_exponent_4010_);
lean_dec(v_mantissa_4009_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3952_;
}
}
else
{
lean_dec(v_val_4007_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3952_;
}
}
else
{
lean_dec(v___x_4006_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3952_;
}
}
}
else
{
lean_dec(v_exponent_4002_);
lean_dec(v_mantissa_4001_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3949_;
}
}
else
{
lean_dec(v_val_3999_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3949_;
}
}
else
{
lean_dec(v___x_3998_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3949_;
}
}
else
{
lean_dec(v_val_3995_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3946_;
}
}
else
{
lean_dec(v___x_3994_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3946_;
}
}
}
else
{
lean_dec(v_exponent_3990_);
lean_dec(v_mantissa_3989_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3943_;
}
}
else
{
lean_dec(v_val_3987_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3943_;
}
}
else
{
lean_dec(v___x_3986_);
lean_dec_ref(v_elems_3984_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3943_;
}
}
else
{
lean_dec(v_val_3983_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3940_;
}
}
else
{
lean_dec(v___x_3982_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3940_;
}
}
}
else
{
lean_dec(v_exponent_3976_);
lean_dec(v_mantissa_3975_);
lean_dec_ref(v_a_3935_);
goto v___jp_3937_;
}
}
else
{
lean_dec(v_val_3973_);
lean_dec_ref(v_a_3935_);
goto v___jp_3937_;
}
}
else
{
lean_dec(v___x_3972_);
lean_dec_ref(v_a_3935_);
goto v___jp_3937_;
}
}
else
{
lean_object* v___x_4175_; lean_object* v___x_4176_; 
lean_dec_ref(v_a_3935_);
v___x_4175_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_4176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4176_, 0, v___x_4175_);
return v___x_4176_;
}
v___jp_3937_:
{
lean_object* v___x_3938_; lean_object* v___x_3939_; 
v___x_3938_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3939_, 0, v___x_3938_);
return v___x_3939_;
}
v___jp_3940_:
{
lean_object* v___x_3941_; lean_object* v___x_3942_; 
v___x_3941_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3942_, 0, v___x_3941_);
return v___x_3942_;
}
v___jp_3943_:
{
lean_object* v___x_3944_; lean_object* v___x_3945_; 
v___x_3944_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3945_, 0, v___x_3944_);
return v___x_3945_;
}
v___jp_3946_:
{
lean_object* v___x_3947_; lean_object* v___x_3948_; 
v___x_3947_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3948_, 0, v___x_3947_);
return v___x_3948_;
}
v___jp_3949_:
{
lean_object* v___x_3950_; lean_object* v___x_3951_; 
v___x_3950_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3950_);
return v___x_3951_;
}
v___jp_3952_:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; 
v___x_3953_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3954_, 0, v___x_3953_);
return v___x_3954_;
}
v___jp_3955_:
{
lean_object* v___x_3956_; lean_object* v___x_3957_; 
v___x_3956_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3957_, 0, v___x_3956_);
return v___x_3957_;
}
v___jp_3958_:
{
lean_object* v___x_3959_; lean_object* v___x_3960_; 
v___x_3959_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3960_, 0, v___x_3959_);
return v___x_3960_;
}
v___jp_3961_:
{
lean_object* v___x_3962_; lean_object* v___x_3963_; 
v___x_3962_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3963_, 0, v___x_3962_);
return v___x_3963_;
}
v___jp_3964_:
{
lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3965_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
return v___x_3966_;
}
v___jp_3967_:
{
lean_object* v___x_3968_; lean_object* v___x_3969_; 
v___x_3968_ = ((lean_object*)(l_List_mapM_loop___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo_spec__0___closed__1));
v___x_3969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3969_, 0, v___x_3968_);
return v___x_3969_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo___boxed(lean_object* v_json_4177_, lean_object* v_a_4178_, lean_object* v_a_4179_){
_start:
{
lean_object* v_res_4180_; 
v_res_4180_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo(v_json_4177_, v_a_4178_);
lean_dec(v_json_4177_);
return v_res_4180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__0(lean_object* v_as_4181_, size_t v_i_4182_, size_t v_stop_4183_, lean_object* v_b_4184_, lean_object* v___y_4185_){
_start:
{
uint8_t v___x_4187_; 
v___x_4187_ = lean_usize_dec_eq(v_i_4182_, v_stop_4183_);
if (v___x_4187_ == 0)
{
lean_object* v___x_4188_; lean_object* v___x_4189_; 
v___x_4188_ = lean_array_uget_borrowed(v_as_4181_, v_i_4182_);
v___x_4189_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseRecInfo(v___x_4188_, v___y_4185_);
if (lean_obj_tag(v___x_4189_) == 0)
{
lean_object* v_a_4190_; lean_object* v_fst_4191_; lean_object* v_snd_4192_; size_t v___x_4193_; size_t v___x_4194_; 
v_a_4190_ = lean_ctor_get(v___x_4189_, 0);
lean_inc(v_a_4190_);
lean_dec_ref_known(v___x_4189_, 1);
v_fst_4191_ = lean_ctor_get(v_a_4190_, 0);
lean_inc(v_fst_4191_);
v_snd_4192_ = lean_ctor_get(v_a_4190_, 1);
lean_inc(v_snd_4192_);
lean_dec(v_a_4190_);
v___x_4193_ = ((size_t)1ULL);
v___x_4194_ = lean_usize_add(v_i_4182_, v___x_4193_);
v_i_4182_ = v___x_4194_;
v_b_4184_ = v_fst_4191_;
v___y_4185_ = v_snd_4192_;
goto _start;
}
else
{
return v___x_4189_;
}
}
else
{
lean_object* v___x_4196_; lean_object* v___x_4197_; 
v___x_4196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4196_, 0, v_b_4184_);
lean_ctor_set(v___x_4196_, 1, v___y_4185_);
v___x_4197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4197_, 0, v___x_4196_);
return v___x_4197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__0___boxed(lean_object* v_as_4198_, lean_object* v_i_4199_, lean_object* v_stop_4200_, lean_object* v_b_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_){
_start:
{
size_t v_i_boxed_4204_; size_t v_stop_boxed_4205_; lean_object* v_res_4206_; 
v_i_boxed_4204_ = lean_unbox_usize(v_i_4199_);
lean_dec(v_i_4199_);
v_stop_boxed_4205_ = lean_unbox_usize(v_stop_4200_);
lean_dec(v_stop_4200_);
v_res_4206_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__0(v_as_4198_, v_i_boxed_4204_, v_stop_boxed_4205_, v_b_4201_, v___y_4202_);
lean_dec_ref(v_as_4198_);
return v_res_4206_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__1(lean_object* v_as_4207_, size_t v_i_4208_, size_t v_stop_4209_, lean_object* v_b_4210_, lean_object* v___y_4211_){
_start:
{
uint8_t v___x_4213_; 
v___x_4213_ = lean_usize_dec_eq(v_i_4208_, v_stop_4209_);
if (v___x_4213_ == 0)
{
lean_object* v___x_4214_; lean_object* v___x_4215_; 
v___x_4214_ = lean_array_uget_borrowed(v_as_4207_, v_i_4208_);
v___x_4215_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseCtorInfo(v___x_4214_, v___y_4211_);
if (lean_obj_tag(v___x_4215_) == 0)
{
lean_object* v_a_4216_; lean_object* v_fst_4217_; lean_object* v_snd_4218_; size_t v___x_4219_; size_t v___x_4220_; 
v_a_4216_ = lean_ctor_get(v___x_4215_, 0);
lean_inc(v_a_4216_);
lean_dec_ref_known(v___x_4215_, 1);
v_fst_4217_ = lean_ctor_get(v_a_4216_, 0);
lean_inc(v_fst_4217_);
v_snd_4218_ = lean_ctor_get(v_a_4216_, 1);
lean_inc(v_snd_4218_);
lean_dec(v_a_4216_);
v___x_4219_ = ((size_t)1ULL);
v___x_4220_ = lean_usize_add(v_i_4208_, v___x_4219_);
v_i_4208_ = v___x_4220_;
v_b_4210_ = v_fst_4217_;
v___y_4211_ = v_snd_4218_;
goto _start;
}
else
{
return v___x_4215_;
}
}
else
{
lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4222_, 0, v_b_4210_);
lean_ctor_set(v___x_4222_, 1, v___y_4211_);
v___x_4223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4223_, 0, v___x_4222_);
return v___x_4223_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__1___boxed(lean_object* v_as_4224_, lean_object* v_i_4225_, lean_object* v_stop_4226_, lean_object* v_b_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_){
_start:
{
size_t v_i_boxed_4230_; size_t v_stop_boxed_4231_; lean_object* v_res_4232_; 
v_i_boxed_4230_ = lean_unbox_usize(v_i_4225_);
lean_dec(v_i_4225_);
v_stop_boxed_4231_ = lean_unbox_usize(v_stop_4226_);
lean_dec(v_stop_4226_);
v_res_4232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__1(v_as_4224_, v_i_boxed_4230_, v_stop_boxed_4231_, v_b_4227_, v___y_4228_);
lean_dec_ref(v_as_4224_);
return v_res_4232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__2(lean_object* v_as_4233_, size_t v_i_4234_, size_t v_stop_4235_, lean_object* v_b_4236_, lean_object* v___y_4237_){
_start:
{
uint8_t v___x_4239_; 
v___x_4239_ = lean_usize_dec_eq(v_i_4234_, v_stop_4235_);
if (v___x_4239_ == 0)
{
lean_object* v___x_4240_; lean_object* v___x_4241_; 
v___x_4240_ = lean_array_uget_borrowed(v_as_4233_, v_i_4234_);
v___x_4241_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo(v___x_4240_, v___y_4237_);
if (lean_obj_tag(v___x_4241_) == 0)
{
lean_object* v_a_4242_; lean_object* v_fst_4243_; lean_object* v_snd_4244_; size_t v___x_4245_; size_t v___x_4246_; 
v_a_4242_ = lean_ctor_get(v___x_4241_, 0);
lean_inc(v_a_4242_);
lean_dec_ref_known(v___x_4241_, 1);
v_fst_4243_ = lean_ctor_get(v_a_4242_, 0);
lean_inc(v_fst_4243_);
v_snd_4244_ = lean_ctor_get(v_a_4242_, 1);
lean_inc(v_snd_4244_);
lean_dec(v_a_4242_);
v___x_4245_ = ((size_t)1ULL);
v___x_4246_ = lean_usize_add(v_i_4234_, v___x_4245_);
v_i_4234_ = v___x_4246_;
v_b_4236_ = v_fst_4243_;
v___y_4237_ = v_snd_4244_;
goto _start;
}
else
{
return v___x_4241_;
}
}
else
{
lean_object* v___x_4248_; lean_object* v___x_4249_; 
v___x_4248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4248_, 0, v_b_4236_);
lean_ctor_set(v___x_4248_, 1, v___y_4237_);
v___x_4249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4249_, 0, v___x_4248_);
return v___x_4249_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__2___boxed(lean_object* v_as_4250_, lean_object* v_i_4251_, lean_object* v_stop_4252_, lean_object* v_b_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_){
_start:
{
size_t v_i_boxed_4256_; size_t v_stop_boxed_4257_; lean_object* v_res_4258_; 
v_i_boxed_4256_ = lean_unbox_usize(v_i_4251_);
lean_dec(v_i_4251_);
v_stop_boxed_4257_ = lean_unbox_usize(v_stop_4252_);
lean_dec(v_stop_4252_);
v_res_4258_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__2(v_as_4250_, v_i_boxed_4256_, v_stop_boxed_4257_, v_b_4253_, v___y_4254_);
lean_dec_ref(v_as_4250_);
return v_res_4258_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive(lean_object* v_data_4270_, lean_object* v_a_4271_){
_start:
{
lean_object* v___x_4282_; lean_object* v___x_4283_; 
v___x_4282_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__6));
v___x_4283_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_4270_, v___x_4282_);
if (lean_obj_tag(v___x_4283_) == 1)
{
lean_object* v_val_4284_; 
v_val_4284_ = lean_ctor_get(v___x_4283_, 0);
lean_inc(v_val_4284_);
lean_dec_ref_known(v___x_4283_, 1);
if (lean_obj_tag(v_val_4284_) == 4)
{
lean_object* v_elems_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; 
v_elems_4285_ = lean_ctor_get(v_val_4284_, 0);
lean_inc_ref(v_elems_4285_);
lean_dec_ref_known(v_val_4284_, 1);
v___x_4286_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductInfo___closed__4));
v___x_4287_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_4270_, v___x_4286_);
if (lean_obj_tag(v___x_4287_) == 1)
{
lean_object* v_val_4288_; 
v_val_4288_ = lean_ctor_get(v___x_4287_, 0);
lean_inc(v_val_4288_);
lean_dec_ref_known(v___x_4287_, 1);
if (lean_obj_tag(v_val_4288_) == 4)
{
lean_object* v_elems_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; 
v_elems_4289_ = lean_ctor_get(v_val_4288_, 0);
lean_inc_ref(v_elems_4289_);
lean_dec_ref_known(v_val_4288_, 1);
v___x_4290_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__7));
v___x_4291_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr_spec__0___redArg(v_data_4270_, v___x_4290_);
if (lean_obj_tag(v___x_4291_) == 1)
{
lean_object* v_val_4292_; 
v_val_4292_ = lean_ctor_get(v___x_4291_, 0);
lean_inc(v_val_4292_);
lean_dec_ref_known(v___x_4291_, 1);
if (lean_obj_tag(v_val_4292_) == 4)
{
lean_object* v_elems_4293_; lean_object* v___x_4295_; uint8_t v_isShared_4296_; uint8_t v_isSharedCheck_4328_; 
v_elems_4293_ = lean_ctor_get(v_val_4292_, 0);
v_isSharedCheck_4328_ = !lean_is_exclusive(v_val_4292_);
if (v_isSharedCheck_4328_ == 0)
{
v___x_4295_ = v_val_4292_;
v_isShared_4296_ = v_isSharedCheck_4328_;
goto v_resetjp_4294_;
}
else
{
lean_inc(v_elems_4293_);
lean_dec(v_val_4292_);
v___x_4295_ = lean_box(0);
v_isShared_4296_ = v_isSharedCheck_4328_;
goto v_resetjp_4294_;
}
v_resetjp_4294_:
{
lean_object* v___x_4297_; lean_object* v_snd_4299_; lean_object* v_snd_4311_; lean_object* v___x_4320_; uint8_t v___x_4321_; 
v___x_4297_ = lean_unsigned_to_nat(0u);
v___x_4320_ = lean_array_get_size(v_elems_4285_);
v___x_4321_ = lean_nat_dec_lt(v___x_4297_, v___x_4320_);
if (v___x_4321_ == 0)
{
lean_dec_ref(v_elems_4285_);
v_snd_4311_ = v_a_4271_;
goto v___jp_4310_;
}
else
{
lean_object* v___x_4322_; size_t v___x_4323_; size_t v___x_4324_; lean_object* v___x_4325_; 
v___x_4322_ = lean_box(0);
v___x_4323_ = ((size_t)0ULL);
v___x_4324_ = lean_usize_of_nat(v___x_4320_);
v___x_4325_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__2(v_elems_4285_, v___x_4323_, v___x_4324_, v___x_4322_, v_a_4271_);
lean_dec_ref(v_elems_4285_);
if (lean_obj_tag(v___x_4325_) == 0)
{
lean_object* v_a_4326_; lean_object* v_snd_4327_; 
v_a_4326_ = lean_ctor_get(v___x_4325_, 0);
lean_inc(v_a_4326_);
lean_dec_ref_known(v___x_4325_, 1);
v_snd_4327_ = lean_ctor_get(v_a_4326_, 1);
lean_inc(v_snd_4327_);
lean_dec(v_a_4326_);
v_snd_4311_ = v_snd_4327_;
goto v___jp_4310_;
}
else
{
lean_del_object(v___x_4295_);
lean_dec_ref(v_elems_4293_);
lean_dec_ref(v_elems_4289_);
return v___x_4325_;
}
}
v___jp_4298_:
{
lean_object* v___x_4300_; lean_object* v___x_4301_; uint8_t v___x_4302_; 
v___x_4300_ = lean_array_get_size(v_elems_4293_);
v___x_4301_ = lean_box(0);
v___x_4302_ = lean_nat_dec_lt(v___x_4297_, v___x_4300_);
if (v___x_4302_ == 0)
{
lean_object* v___x_4303_; lean_object* v___x_4305_; 
lean_dec_ref(v_elems_4293_);
v___x_4303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4303_, 0, v___x_4301_);
lean_ctor_set(v___x_4303_, 1, v_snd_4299_);
if (v_isShared_4296_ == 0)
{
lean_ctor_set_tag(v___x_4295_, 0);
lean_ctor_set(v___x_4295_, 0, v___x_4303_);
v___x_4305_ = v___x_4295_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4306_; 
v_reuseFailAlloc_4306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4306_, 0, v___x_4303_);
v___x_4305_ = v_reuseFailAlloc_4306_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
return v___x_4305_;
}
}
else
{
size_t v___x_4307_; size_t v___x_4308_; lean_object* v___x_4309_; 
lean_del_object(v___x_4295_);
v___x_4307_ = ((size_t)0ULL);
v___x_4308_ = lean_usize_of_nat(v___x_4300_);
v___x_4309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__0(v_elems_4293_, v___x_4307_, v___x_4308_, v___x_4301_, v_snd_4299_);
lean_dec_ref(v_elems_4293_);
return v___x_4309_;
}
}
v___jp_4310_:
{
lean_object* v___x_4312_; uint8_t v___x_4313_; 
v___x_4312_ = lean_array_get_size(v_elems_4289_);
v___x_4313_ = lean_nat_dec_lt(v___x_4297_, v___x_4312_);
if (v___x_4313_ == 0)
{
lean_dec_ref(v_elems_4289_);
v_snd_4299_ = v_snd_4311_;
goto v___jp_4298_;
}
else
{
lean_object* v___x_4314_; size_t v___x_4315_; size_t v___x_4316_; lean_object* v___x_4317_; 
v___x_4314_ = lean_box(0);
v___x_4315_ = ((size_t)0ULL);
v___x_4316_ = lean_usize_of_nat(v___x_4312_);
v___x_4317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseInductive_spec__1(v_elems_4289_, v___x_4315_, v___x_4316_, v___x_4314_, v_snd_4311_);
lean_dec_ref(v_elems_4289_);
if (lean_obj_tag(v___x_4317_) == 0)
{
lean_object* v_a_4318_; lean_object* v_snd_4319_; 
v_a_4318_ = lean_ctor_get(v___x_4317_, 0);
lean_inc(v_a_4318_);
lean_dec_ref_known(v___x_4317_, 1);
v_snd_4319_ = lean_ctor_get(v_a_4318_, 1);
lean_inc(v_snd_4319_);
lean_dec(v_a_4318_);
v_snd_4299_ = v_snd_4319_;
goto v___jp_4298_;
}
else
{
lean_del_object(v___x_4295_);
lean_dec_ref(v_elems_4293_);
return v___x_4317_;
}
}
}
}
}
else
{
lean_dec(v_val_4292_);
lean_dec_ref(v_elems_4289_);
lean_dec_ref(v_elems_4285_);
lean_dec_ref(v_a_4271_);
goto v___jp_4273_;
}
}
else
{
lean_dec(v___x_4291_);
lean_dec_ref(v_elems_4289_);
lean_dec_ref(v_elems_4285_);
lean_dec_ref(v_a_4271_);
goto v___jp_4273_;
}
}
else
{
lean_dec(v_val_4288_);
lean_dec_ref(v_elems_4285_);
lean_dec_ref(v_a_4271_);
goto v___jp_4276_;
}
}
else
{
lean_dec(v___x_4287_);
lean_dec_ref(v_elems_4285_);
lean_dec_ref(v_a_4271_);
goto v___jp_4276_;
}
}
else
{
lean_dec(v_val_4284_);
lean_dec_ref(v_a_4271_);
goto v___jp_4279_;
}
}
else
{
lean_dec(v___x_4283_);
lean_dec_ref(v_a_4271_);
goto v___jp_4279_;
}
v___jp_4273_:
{
lean_object* v___x_4274_; lean_object* v___x_4275_; 
v___x_4274_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__1));
v___x_4275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4275_, 0, v___x_4274_);
return v___x_4275_;
}
v___jp_4276_:
{
lean_object* v___x_4277_; lean_object* v___x_4278_; 
v___x_4277_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__3));
v___x_4278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4278_, 0, v___x_4277_);
return v___x_4278_;
}
v___jp_4279_:
{
lean_object* v___x_4280_; lean_object* v___x_4281_; 
v___x_4280_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___closed__5));
v___x_4281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4281_, 0, v___x_4280_);
return v___x_4281_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive___boxed(lean_object* v_data_4329_, lean_object* v_a_4330_, lean_object* v_a_4331_){
_start:
{
lean_object* v_res_4332_; 
v_res_4332_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive(v_data_4329_, v_a_4330_);
lean_dec(v_data_4329_);
return v_res_4332_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__3(lean_object* v_init_4333_, lean_object* v_x_4334_){
_start:
{
if (lean_obj_tag(v_x_4334_) == 0)
{
lean_object* v_k_4335_; lean_object* v_v_4336_; lean_object* v_l_4337_; lean_object* v_r_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; 
v_k_4335_ = lean_ctor_get(v_x_4334_, 1);
v_v_4336_ = lean_ctor_get(v_x_4334_, 2);
v_l_4337_ = lean_ctor_get(v_x_4334_, 3);
v_r_4338_ = lean_ctor_get(v_x_4334_, 4);
v___x_4339_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__3(v_init_4333_, v_r_4338_);
lean_inc(v_v_4336_);
lean_inc(v_k_4335_);
v___x_4340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4340_, 0, v_k_4335_);
lean_ctor_set(v___x_4340_, 1, v_v_4336_);
v___x_4341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4341_, 0, v___x_4340_);
lean_ctor_set(v___x_4341_, 1, v___x_4339_);
v_init_4333_ = v___x_4341_;
v_x_4334_ = v_l_4337_;
goto _start;
}
else
{
return v_init_4333_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__3___boxed(lean_object* v_init_4343_, lean_object* v_x_4344_){
_start:
{
lean_object* v_res_4345_; 
v_res_4345_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__3(v_init_4343_, v_x_4344_);
lean_dec(v_x_4344_);
return v_res_4345_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(lean_object* v_m_4346_, lean_object* v_a_4347_){
_start:
{
lean_object* v_buckets_4348_; lean_object* v___x_4349_; uint64_t v___x_4350_; uint64_t v___x_4351_; uint64_t v___x_4352_; uint64_t v_fold_4353_; uint64_t v___x_4354_; uint64_t v___x_4355_; uint64_t v___x_4356_; size_t v___x_4357_; size_t v___x_4358_; size_t v___x_4359_; size_t v___x_4360_; size_t v___x_4361_; lean_object* v___x_4362_; uint8_t v___x_4363_; 
v_buckets_4348_ = lean_ctor_get(v_m_4346_, 1);
v___x_4349_ = lean_array_get_size(v_buckets_4348_);
v___x_4350_ = lean_uint64_of_nat(v_a_4347_);
v___x_4351_ = 32ULL;
v___x_4352_ = lean_uint64_shift_right(v___x_4350_, v___x_4351_);
v_fold_4353_ = lean_uint64_xor(v___x_4350_, v___x_4352_);
v___x_4354_ = 16ULL;
v___x_4355_ = lean_uint64_shift_right(v_fold_4353_, v___x_4354_);
v___x_4356_ = lean_uint64_xor(v_fold_4353_, v___x_4355_);
v___x_4357_ = lean_uint64_to_usize(v___x_4356_);
v___x_4358_ = lean_usize_of_nat(v___x_4349_);
v___x_4359_ = ((size_t)1ULL);
v___x_4360_ = lean_usize_sub(v___x_4358_, v___x_4359_);
v___x_4361_ = lean_usize_land(v___x_4357_, v___x_4360_);
v___x_4362_ = lean_array_uget_borrowed(v_buckets_4348_, v___x_4361_);
v___x_4363_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0_spec__0___redArg(v_a_4347_, v___x_4362_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg___boxed(lean_object* v_m_4364_, lean_object* v_a_4365_){
_start:
{
uint8_t v_res_4366_; lean_object* v_r_4367_; 
v_res_4366_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_m_4364_, v_a_4365_);
lean_dec(v_a_4365_);
lean_dec_ref(v_m_4364_);
v_r_4367_ = lean_box(v_res_4366_);
return v_r_4367_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1(lean_object* v_x_4369_, lean_object* v_x_4370_){
_start:
{
if (lean_obj_tag(v_x_4370_) == 0)
{
return v_x_4369_;
}
else
{
lean_object* v_head_4371_; lean_object* v_tail_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; 
v_head_4371_ = lean_ctor_get(v_x_4370_, 0);
v_tail_4372_ = lean_ctor_get(v_x_4370_, 1);
v___x_4373_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1___closed__0));
v___x_4374_ = lean_string_append(v_x_4369_, v___x_4373_);
v___x_4375_ = lean_string_append(v___x_4374_, v_head_4371_);
v_x_4369_ = v___x_4375_;
v_x_4370_ = v_tail_4372_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1___boxed(lean_object* v_x_4377_, lean_object* v_x_4378_){
_start:
{
lean_object* v_res_4379_; 
v_res_4379_ = l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1(v_x_4377_, v_x_4378_);
lean_dec(v_x_4378_);
return v_res_4379_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1(lean_object* v_x_4383_){
_start:
{
if (lean_obj_tag(v_x_4383_) == 0)
{
lean_object* v___x_4384_; 
v___x_4384_ = ((lean_object*)(l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__0));
return v___x_4384_;
}
else
{
lean_object* v_tail_4385_; 
v_tail_4385_ = lean_ctor_get(v_x_4383_, 1);
if (lean_obj_tag(v_tail_4385_) == 0)
{
lean_object* v_head_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; 
v_head_4386_ = lean_ctor_get(v_x_4383_, 0);
v___x_4387_ = ((lean_object*)(l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__1));
v___x_4388_ = lean_string_append(v___x_4387_, v_head_4386_);
v___x_4389_ = ((lean_object*)(l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__2));
v___x_4390_ = lean_string_append(v___x_4388_, v___x_4389_);
return v___x_4390_;
}
else
{
lean_object* v_head_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; uint32_t v___x_4395_; lean_object* v___x_4396_; 
v_head_4391_ = lean_ctor_get(v_x_4383_, 0);
v___x_4392_ = ((lean_object*)(l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___closed__1));
v___x_4393_ = lean_string_append(v___x_4392_, v_head_4391_);
v___x_4394_ = l_List_foldl___at___00List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1_spec__1(v___x_4393_, v_tail_4385_);
v___x_4395_ = 93;
v___x_4396_ = lean_string_push(v___x_4394_, v___x_4395_);
return v___x_4396_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1___boxed(lean_object* v_x_4397_){
_start:
{
lean_object* v_res_4398_; 
v_res_4398_ = l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1(v_x_4397_);
lean_dec(v_x_4397_);
return v_res_4398_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__0(lean_object* v_init_4399_, lean_object* v_x_4400_){
_start:
{
if (lean_obj_tag(v_x_4400_) == 0)
{
lean_object* v_k_4401_; lean_object* v_l_4402_; lean_object* v_r_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; 
v_k_4401_ = lean_ctor_get(v_x_4400_, 1);
v_l_4402_ = lean_ctor_get(v_x_4400_, 3);
v_r_4403_ = lean_ctor_get(v_x_4400_, 4);
v___x_4404_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__0(v_init_4399_, v_r_4403_);
lean_inc(v_k_4401_);
v___x_4405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4405_, 0, v_k_4401_);
lean_ctor_set(v___x_4405_, 1, v___x_4404_);
v_init_4399_ = v___x_4405_;
v_x_4400_ = v_l_4402_;
goto _start;
}
else
{
return v_init_4399_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__0___boxed(lean_object* v_init_4407_, lean_object* v_x_4408_){
_start:
{
lean_object* v_res_4409_; 
v_res_4409_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__0(v_init_4407_, v_x_4408_);
lean_dec(v_x_4408_);
return v_res_4409_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem(lean_object* v_line_4435_, lean_object* v_a_4436_){
_start:
{
lean_object* v___x_4438_; 
v___x_4438_ = l_Lean_Json_parse(v_line_4435_);
if (lean_obj_tag(v___x_4438_) == 0)
{
lean_object* v_a_4439_; lean_object* v___x_4441_; uint8_t v_isShared_4442_; uint8_t v_isSharedCheck_4449_; 
lean_dec_ref(v_a_4436_);
v_a_4439_ = lean_ctor_get(v___x_4438_, 0);
v_isSharedCheck_4449_ = !lean_is_exclusive(v___x_4438_);
if (v_isSharedCheck_4449_ == 0)
{
v___x_4441_ = v___x_4438_;
v_isShared_4442_ = v_isSharedCheck_4449_;
goto v_resetjp_4440_;
}
else
{
lean_inc(v_a_4439_);
lean_dec(v___x_4438_);
v___x_4441_ = lean_box(0);
v_isShared_4442_ = v_isSharedCheck_4449_;
goto v_resetjp_4440_;
}
v_resetjp_4440_:
{
lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4446_; 
v___x_4443_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__0));
v___x_4444_ = lean_string_append(v___x_4443_, v_a_4439_);
lean_dec(v_a_4439_);
if (v_isShared_4442_ == 0)
{
lean_ctor_set_tag(v___x_4441_, 18);
lean_ctor_set(v___x_4441_, 0, v___x_4444_);
v___x_4446_ = v___x_4441_;
goto v_reusejp_4445_;
}
else
{
lean_object* v_reuseFailAlloc_4448_; 
v_reuseFailAlloc_4448_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4448_, 0, v___x_4444_);
v___x_4446_ = v_reuseFailAlloc_4448_;
goto v_reusejp_4445_;
}
v_reusejp_4445_:
{
lean_object* v___x_4447_; 
v___x_4447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4447_, 0, v___x_4446_);
return v___x_4447_;
}
}
}
else
{
lean_object* v_a_4450_; lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_5558_; 
v_a_4450_ = lean_ctor_get(v___x_4438_, 0);
v_isSharedCheck_5558_ = !lean_is_exclusive(v___x_4438_);
if (v_isSharedCheck_5558_ == 0)
{
v___x_4452_ = v___x_4438_;
v_isShared_4453_ = v_isSharedCheck_5558_;
goto v_resetjp_4451_;
}
else
{
lean_inc(v_a_4450_);
lean_dec(v___x_4438_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_5558_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
if (lean_obj_tag(v_a_4450_) == 5)
{
lean_object* v_kvPairs_4454_; lean_object* v___x_4456_; uint8_t v_isShared_4457_; uint8_t v_isSharedCheck_5553_; 
v_kvPairs_4454_ = lean_ctor_get(v_a_4450_, 0);
v_isSharedCheck_5553_ = !lean_is_exclusive(v_a_4450_);
if (v_isSharedCheck_5553_ == 0)
{
v___x_4456_ = v_a_4450_;
v_isShared_4457_ = v_isSharedCheck_5553_;
goto v_resetjp_4455_;
}
else
{
lean_inc(v_kvPairs_4454_);
lean_dec(v_a_4450_);
v___x_4456_ = lean_box(0);
v_isShared_4457_ = v_isSharedCheck_5553_;
goto v_resetjp_4455_;
}
v_resetjp_4455_:
{
lean_object* v_fst_4471_; lean_object* v_snd_4472_; lean_object* v_tail_4473_; lean_object* v_head_5505_; lean_object* v_tail_5506_; lean_object* v___x_5509_; lean_object* v___x_5510_; 
v___x_5509_ = lean_box(0);
v___x_5510_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__3(v___x_5509_, v_kvPairs_4454_);
if (lean_obj_tag(v___x_5510_) == 1)
{
lean_object* v_tail_5511_; 
v_tail_5511_ = lean_ctor_get(v___x_5510_, 1);
lean_inc(v_tail_5511_);
if (lean_obj_tag(v_tail_5511_) == 1)
{
lean_object* v_head_5512_; lean_object* v_head_5513_; lean_object* v_tail_5514_; lean_object* v_fst_5515_; lean_object* v_snd_5516_; lean_object* v___x_5517_; uint8_t v___x_5518_; 
v_head_5512_ = lean_ctor_get(v_tail_5511_, 0);
v_head_5513_ = lean_ctor_get(v___x_5510_, 0);
lean_inc(v_head_5513_);
lean_dec_ref_known(v___x_5510_, 2);
v_tail_5514_ = lean_ctor_get(v_tail_5511_, 1);
v_fst_5515_ = lean_ctor_get(v_head_5512_, 0);
v_snd_5516_ = lean_ctor_get(v_head_5512_, 1);
v___x_5517_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__1));
v___x_5518_ = lean_string_dec_eq(v_fst_5515_, v___x_5517_);
if (v___x_5518_ == 0)
{
lean_object* v___x_5519_; uint8_t v___x_5520_; 
v___x_5519_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__3));
v___x_5520_ = lean_string_dec_eq(v_fst_5515_, v___x_5519_);
if (v___x_5520_ == 0)
{
lean_object* v___x_5521_; uint8_t v___x_5522_; 
v___x_5521_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__2));
v___x_5522_ = lean_string_dec_eq(v_fst_5515_, v___x_5521_);
if (v___x_5522_ == 0)
{
v_head_5505_ = v_head_5513_;
v_tail_5506_ = v_tail_5511_;
goto v___jp_5504_;
}
else
{
if (lean_obj_tag(v_tail_5514_) == 0)
{
lean_object* v___x_5524_; uint8_t v_isShared_5525_; uint8_t v_isSharedCheck_5529_; 
lean_inc(v_tail_5514_);
lean_inc(v_snd_5516_);
v_isSharedCheck_5529_ = !lean_is_exclusive(v_tail_5511_);
if (v_isSharedCheck_5529_ == 0)
{
lean_object* v_unused_5530_; lean_object* v_unused_5531_; 
v_unused_5530_ = lean_ctor_get(v_tail_5511_, 1);
lean_dec(v_unused_5530_);
v_unused_5531_ = lean_ctor_get(v_tail_5511_, 0);
lean_dec(v_unused_5531_);
v___x_5524_ = v_tail_5511_;
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
else
{
lean_dec(v_tail_5511_);
v___x_5524_ = lean_box(0);
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
v_resetjp_5523_:
{
lean_object* v___x_5527_; 
if (v_isShared_5525_ == 0)
{
lean_ctor_set(v___x_5524_, 0, v_head_5513_);
v___x_5527_ = v___x_5524_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5528_; 
v_reuseFailAlloc_5528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5528_, 0, v_head_5513_);
lean_ctor_set(v_reuseFailAlloc_5528_, 1, v_tail_5514_);
v___x_5527_ = v_reuseFailAlloc_5528_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
v_fst_4471_ = v___x_5521_;
v_snd_4472_ = v_snd_5516_;
v_tail_4473_ = v___x_5527_;
goto v___jp_4470_;
}
}
}
else
{
v_head_5505_ = v_head_5513_;
v_tail_5506_ = v_tail_5511_;
goto v___jp_5504_;
}
}
}
else
{
if (lean_obj_tag(v_tail_5514_) == 0)
{
lean_object* v___x_5533_; uint8_t v_isShared_5534_; uint8_t v_isSharedCheck_5538_; 
lean_inc(v_tail_5514_);
lean_inc(v_snd_5516_);
v_isSharedCheck_5538_ = !lean_is_exclusive(v_tail_5511_);
if (v_isSharedCheck_5538_ == 0)
{
lean_object* v_unused_5539_; lean_object* v_unused_5540_; 
v_unused_5539_ = lean_ctor_get(v_tail_5511_, 1);
lean_dec(v_unused_5539_);
v_unused_5540_ = lean_ctor_get(v_tail_5511_, 0);
lean_dec(v_unused_5540_);
v___x_5533_ = v_tail_5511_;
v_isShared_5534_ = v_isSharedCheck_5538_;
goto v_resetjp_5532_;
}
else
{
lean_dec(v_tail_5511_);
v___x_5533_ = lean_box(0);
v_isShared_5534_ = v_isSharedCheck_5538_;
goto v_resetjp_5532_;
}
v_resetjp_5532_:
{
lean_object* v___x_5536_; 
if (v_isShared_5534_ == 0)
{
lean_ctor_set(v___x_5533_, 0, v_head_5513_);
v___x_5536_ = v___x_5533_;
goto v_reusejp_5535_;
}
else
{
lean_object* v_reuseFailAlloc_5537_; 
v_reuseFailAlloc_5537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5537_, 0, v_head_5513_);
lean_ctor_set(v_reuseFailAlloc_5537_, 1, v_tail_5514_);
v___x_5536_ = v_reuseFailAlloc_5537_;
goto v_reusejp_5535_;
}
v_reusejp_5535_:
{
v_fst_4471_ = v___x_5519_;
v_snd_4472_ = v_snd_5516_;
v_tail_4473_ = v___x_5536_;
goto v___jp_4470_;
}
}
}
else
{
v_head_5505_ = v_head_5513_;
v_tail_5506_ = v_tail_5511_;
goto v___jp_5504_;
}
}
}
else
{
if (lean_obj_tag(v_tail_5514_) == 0)
{
lean_object* v___x_5542_; uint8_t v_isShared_5543_; uint8_t v_isSharedCheck_5547_; 
lean_inc(v_tail_5514_);
lean_inc(v_snd_5516_);
v_isSharedCheck_5547_ = !lean_is_exclusive(v_tail_5511_);
if (v_isSharedCheck_5547_ == 0)
{
lean_object* v_unused_5548_; lean_object* v_unused_5549_; 
v_unused_5548_ = lean_ctor_get(v_tail_5511_, 1);
lean_dec(v_unused_5548_);
v_unused_5549_ = lean_ctor_get(v_tail_5511_, 0);
lean_dec(v_unused_5549_);
v___x_5542_ = v_tail_5511_;
v_isShared_5543_ = v_isSharedCheck_5547_;
goto v_resetjp_5541_;
}
else
{
lean_dec(v_tail_5511_);
v___x_5542_ = lean_box(0);
v_isShared_5543_ = v_isSharedCheck_5547_;
goto v_resetjp_5541_;
}
v_resetjp_5541_:
{
lean_object* v___x_5545_; 
if (v_isShared_5543_ == 0)
{
lean_ctor_set(v___x_5542_, 0, v_head_5513_);
v___x_5545_ = v___x_5542_;
goto v_reusejp_5544_;
}
else
{
lean_object* v_reuseFailAlloc_5546_; 
v_reuseFailAlloc_5546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5546_, 0, v_head_5513_);
lean_ctor_set(v_reuseFailAlloc_5546_, 1, v_tail_5514_);
v___x_5545_ = v_reuseFailAlloc_5546_;
goto v_reusejp_5544_;
}
v_reusejp_5544_:
{
v_fst_4471_ = v___x_5517_;
v_snd_4472_ = v_snd_5516_;
v_tail_4473_ = v___x_5545_;
goto v___jp_4470_;
}
}
}
else
{
v_head_5505_ = v_head_5513_;
v_tail_5506_ = v_tail_5511_;
goto v___jp_5504_;
}
}
}
else
{
lean_object* v_head_5550_; 
v_head_5550_ = lean_ctor_get(v___x_5510_, 0);
lean_inc(v_head_5550_);
lean_dec_ref_known(v___x_5510_, 2);
v_head_5505_ = v_head_5550_;
v_tail_5506_ = v_tail_5511_;
goto v___jp_5504_;
}
}
else
{
if (lean_obj_tag(v___x_5510_) == 1)
{
lean_object* v_head_5551_; lean_object* v_tail_5552_; 
v_head_5551_ = lean_ctor_get(v___x_5510_, 0);
lean_inc(v_head_5551_);
v_tail_5552_ = lean_ctor_get(v___x_5510_, 1);
lean_inc(v_tail_5552_);
lean_dec_ref_known(v___x_5510_, 2);
v_head_5505_ = v_head_5551_;
v_tail_5506_ = v_tail_5552_;
goto v___jp_5504_;
}
else
{
lean_dec(v___x_5510_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
v___jp_4458_:
{
lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4465_; 
v___x_4459_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__0));
v___x_4460_ = lean_box(0);
v___x_4461_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__0(v___x_4460_, v_kvPairs_4454_);
lean_dec(v_kvPairs_4454_);
v___x_4462_ = l_List_toString___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__1(v___x_4461_);
lean_dec(v___x_4461_);
v___x_4463_ = lean_string_append(v___x_4459_, v___x_4462_);
lean_dec_ref(v___x_4462_);
if (v_isShared_4457_ == 0)
{
lean_ctor_set_tag(v___x_4456_, 18);
lean_ctor_set(v___x_4456_, 0, v___x_4463_);
v___x_4465_ = v___x_4456_;
goto v_reusejp_4464_;
}
else
{
lean_object* v_reuseFailAlloc_4469_; 
v_reuseFailAlloc_4469_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4469_, 0, v___x_4463_);
v___x_4465_ = v_reuseFailAlloc_4469_;
goto v_reusejp_4464_;
}
v_reusejp_4464_:
{
lean_object* v___x_4467_; 
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 0, v___x_4465_);
v___x_4467_ = v___x_4452_;
goto v_reusejp_4466_;
}
else
{
lean_object* v_reuseFailAlloc_4468_; 
v_reuseFailAlloc_4468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4468_, 0, v___x_4465_);
v___x_4467_ = v_reuseFailAlloc_4468_;
goto v_reusejp_4466_;
}
v_reusejp_4466_:
{
return v___x_4467_;
}
}
}
v___jp_4470_:
{
lean_object* v___x_4474_; uint8_t v___x_4475_; 
v___x_4474_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__1));
v___x_4475_ = lean_string_dec_eq(v_fst_4471_, v___x_4474_);
if (v___x_4475_ == 0)
{
lean_object* v___x_4476_; uint8_t v___x_4477_; 
v___x_4476_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__2));
v___x_4477_ = lean_string_dec_eq(v_fst_4471_, v___x_4476_);
if (v___x_4477_ == 0)
{
lean_object* v___x_4478_; uint8_t v___x_4479_; 
v___x_4478_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__3));
v___x_4479_ = lean_string_dec_eq(v_fst_4471_, v___x_4478_);
if (v___x_4479_ == 0)
{
lean_object* v___x_4480_; uint8_t v___x_4481_; 
v___x_4480_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__4));
v___x_4481_ = lean_string_dec_eq(v_fst_4471_, v___x_4480_);
if (v___x_4481_ == 0)
{
lean_object* v___x_4482_; uint8_t v___x_4483_; 
v___x_4482_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__5));
v___x_4483_ = lean_string_dec_eq(v_fst_4471_, v___x_4482_);
if (v___x_4483_ == 0)
{
lean_object* v___x_4484_; uint8_t v___x_4485_; 
v___x_4484_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__6));
v___x_4485_ = lean_string_dec_eq(v_fst_4471_, v___x_4484_);
if (v___x_4485_ == 0)
{
lean_object* v___x_4486_; uint8_t v___x_4487_; 
v___x_4486_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo___closed__9));
v___x_4487_ = lean_string_dec_eq(v_fst_4471_, v___x_4486_);
if (v___x_4487_ == 0)
{
lean_object* v___x_4488_; uint8_t v___x_4489_; 
v___x_4488_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__7));
v___x_4489_ = lean_string_dec_eq(v_fst_4471_, v___x_4488_);
if (v___x_4489_ == 0)
{
lean_object* v___x_4490_; uint8_t v___x_4491_; 
v___x_4490_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__8));
v___x_4491_ = lean_string_dec_eq(v_fst_4471_, v___x_4490_);
lean_dec_ref(v_fst_4471_);
if (v___x_4491_ == 0)
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
else
{
if (lean_obj_tag(v_snd_4472_) == 5)
{
if (lean_obj_tag(v_tail_4473_) == 0)
{
lean_object* v_kvPairs_4492_; lean_object* v___x_4493_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v_kvPairs_4492_ = lean_ctor_get(v_snd_4472_, 0);
lean_inc(v_kvPairs_4492_);
lean_dec_ref_known(v_snd_4472_, 1);
v___x_4493_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseInductive(v_kvPairs_4492_, v_a_4436_);
lean_dec(v_kvPairs_4492_);
return v___x_4493_;
}
else
{
lean_dec_ref_known(v_snd_4472_, 1);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 5)
{
if (lean_obj_tag(v_tail_4473_) == 0)
{
lean_object* v_kvPairs_4494_; lean_object* v___x_4495_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v_kvPairs_4494_ = lean_ctor_get(v_snd_4472_, 0);
lean_inc(v_kvPairs_4494_);
lean_dec_ref_known(v_snd_4472_, 1);
v___x_4495_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseQuotInfo(v_kvPairs_4494_, v_a_4436_);
lean_dec(v_kvPairs_4494_);
return v___x_4495_;
}
else
{
lean_dec_ref_known(v_snd_4472_, 1);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 5)
{
if (lean_obj_tag(v_tail_4473_) == 0)
{
lean_object* v_kvPairs_4496_; lean_object* v___x_4497_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v_kvPairs_4496_ = lean_ctor_get(v_snd_4472_, 0);
lean_inc(v_kvPairs_4496_);
lean_dec_ref_known(v_snd_4472_, 1);
v___x_4497_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseOpaqueInfo(v_kvPairs_4496_, v_a_4436_);
lean_dec(v_kvPairs_4496_);
return v___x_4497_;
}
else
{
lean_dec_ref_known(v_snd_4472_, 1);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 5)
{
if (lean_obj_tag(v_tail_4473_) == 0)
{
lean_object* v_kvPairs_4498_; lean_object* v___x_4499_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v_kvPairs_4498_ = lean_ctor_get(v_snd_4472_, 0);
lean_inc(v_kvPairs_4498_);
lean_dec_ref_known(v_snd_4472_, 1);
v___x_4499_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseThmInfo(v_kvPairs_4498_, v_a_4436_);
lean_dec(v_kvPairs_4498_);
return v___x_4499_;
}
else
{
lean_dec_ref_known(v_snd_4472_, 1);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 5)
{
if (lean_obj_tag(v_tail_4473_) == 0)
{
lean_object* v_kvPairs_4500_; lean_object* v___x_4501_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v_kvPairs_4500_ = lean_ctor_get(v_snd_4472_, 0);
lean_inc(v_kvPairs_4500_);
lean_dec_ref_known(v_snd_4472_, 1);
v___x_4501_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseDefnInfo(v_kvPairs_4500_, v_a_4436_);
lean_dec(v_kvPairs_4500_);
return v___x_4501_;
}
else
{
lean_dec_ref_known(v_snd_4472_, 1);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 5)
{
if (lean_obj_tag(v_tail_4473_) == 0)
{
lean_object* v_kvPairs_4502_; lean_object* v___x_4503_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v_kvPairs_4502_ = lean_ctor_get(v_snd_4472_, 0);
lean_inc(v_kvPairs_4502_);
lean_dec_ref_known(v_snd_4472_, 1);
v___x_4503_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseAxiomInfo(v_kvPairs_4502_, v_a_4436_);
lean_dec(v_kvPairs_4502_);
return v___x_4503_;
}
else
{
lean_dec_ref_known(v_snd_4472_, 1);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 2)
{
lean_object* v_n_4504_; lean_object* v___x_4506_; uint8_t v_isShared_4507_; uint8_t v_isSharedCheck_5135_; 
v_n_4504_ = lean_ctor_get(v_snd_4472_, 0);
v_isSharedCheck_5135_ = !lean_is_exclusive(v_snd_4472_);
if (v_isSharedCheck_5135_ == 0)
{
v___x_4506_ = v_snd_4472_;
v_isShared_4507_ = v_isSharedCheck_5135_;
goto v_resetjp_4505_;
}
else
{
lean_inc(v_n_4504_);
lean_dec(v_snd_4472_);
v___x_4506_ = lean_box(0);
v_isShared_4507_ = v_isSharedCheck_5135_;
goto v_resetjp_4505_;
}
v_resetjp_4505_:
{
lean_object* v_mantissa_4508_; lean_object* v_exponent_4509_; lean_object* v_natZero_4510_; lean_object* v_intZero_4511_; uint8_t v_isNeg_4512_; 
v_mantissa_4508_ = lean_ctor_get(v_n_4504_, 0);
lean_inc(v_mantissa_4508_);
v_exponent_4509_ = lean_ctor_get(v_n_4504_, 1);
lean_inc(v_exponent_4509_);
lean_dec_ref(v_n_4504_);
v_natZero_4510_ = lean_unsigned_to_nat(0u);
v_intZero_4511_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_4512_ = lean_int_dec_lt(v_mantissa_4508_, v_intZero_4511_);
if (v_isNeg_4512_ == 0)
{
uint8_t v___x_4513_; 
v___x_4513_ = lean_nat_dec_eq(v_exponent_4509_, v_natZero_4510_);
lean_dec(v_exponent_4509_);
if (v___x_4513_ == 0)
{
lean_dec(v_mantissa_4508_);
lean_del_object(v___x_4506_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
else
{
if (lean_obj_tag(v_tail_4473_) == 1)
{
lean_object* v_head_4514_; lean_object* v_tail_4515_; lean_object* v_fst_4516_; lean_object* v_snd_4517_; lean_object* v_a_4518_; lean_object* v___x_4519_; uint8_t v___x_4520_; 
v_head_4514_ = lean_ctor_get(v_tail_4473_, 0);
lean_inc(v_head_4514_);
v_tail_4515_ = lean_ctor_get(v_tail_4473_, 1);
lean_inc(v_tail_4515_);
lean_dec_ref_known(v_tail_4473_, 2);
v_fst_4516_ = lean_ctor_get(v_head_4514_, 0);
lean_inc(v_fst_4516_);
v_snd_4517_ = lean_ctor_get(v_head_4514_, 1);
lean_inc(v_snd_4517_);
lean_dec(v_head_4514_);
v_a_4518_ = lean_nat_abs(v_mantissa_4508_);
lean_dec(v_mantissa_4508_);
v___x_4519_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__9));
v___x_4520_ = lean_string_dec_eq(v_fst_4516_, v___x_4519_);
if (v___x_4520_ == 0)
{
lean_object* v___x_4521_; uint8_t v___x_4522_; 
v___x_4521_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__10));
v___x_4522_ = lean_string_dec_eq(v_fst_4516_, v___x_4521_);
if (v___x_4522_ == 0)
{
lean_object* v___x_4523_; uint8_t v___x_4524_; 
v___x_4523_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__11));
v___x_4524_ = lean_string_dec_eq(v_fst_4516_, v___x_4523_);
if (v___x_4524_ == 0)
{
lean_object* v___x_4525_; uint8_t v___x_4526_; 
v___x_4525_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__12));
v___x_4526_ = lean_string_dec_eq(v_fst_4516_, v___x_4525_);
if (v___x_4526_ == 0)
{
lean_object* v___x_4527_; uint8_t v___x_4528_; 
v___x_4527_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__13));
v___x_4528_ = lean_string_dec_eq(v_fst_4516_, v___x_4527_);
if (v___x_4528_ == 0)
{
lean_object* v___x_4529_; uint8_t v___x_4530_; 
v___x_4529_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__14));
v___x_4530_ = lean_string_dec_eq(v_fst_4516_, v___x_4529_);
if (v___x_4530_ == 0)
{
lean_object* v___x_4531_; uint8_t v___x_4532_; 
v___x_4531_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__15));
v___x_4532_ = lean_string_dec_eq(v_fst_4516_, v___x_4531_);
if (v___x_4532_ == 0)
{
lean_object* v___x_4533_; uint8_t v___x_4534_; 
v___x_4533_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__16));
v___x_4534_ = lean_string_dec_eq(v_fst_4516_, v___x_4533_);
if (v___x_4534_ == 0)
{
lean_object* v___x_4535_; uint8_t v___x_4536_; 
v___x_4535_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__17));
v___x_4536_ = lean_string_dec_eq(v_fst_4516_, v___x_4535_);
if (v___x_4536_ == 0)
{
lean_object* v___x_4537_; uint8_t v___x_4538_; 
v___x_4537_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__18));
v___x_4538_ = lean_string_dec_eq(v_fst_4516_, v___x_4537_);
if (v___x_4538_ == 0)
{
lean_object* v___x_4539_; uint8_t v___x_4540_; 
v___x_4539_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__19));
v___x_4540_ = lean_string_dec_eq(v_fst_4516_, v___x_4539_);
lean_dec(v_fst_4516_);
if (v___x_4540_ == 0)
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
else
{
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4541_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4541_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprMdata(v_snd_4517_, v_a_4436_);
lean_dec(v_snd_4517_);
if (lean_obj_tag(v___x_4541_) == 0)
{
lean_object* v_a_4542_; lean_object* v___x_4544_; uint8_t v_isShared_4545_; uint8_t v_isSharedCheck_4586_; 
v_a_4542_ = lean_ctor_get(v___x_4541_, 0);
v_isSharedCheck_4586_ = !lean_is_exclusive(v___x_4541_);
if (v_isSharedCheck_4586_ == 0)
{
v___x_4544_ = v___x_4541_;
v_isShared_4545_ = v_isSharedCheck_4586_;
goto v_resetjp_4543_;
}
else
{
lean_inc(v_a_4542_);
lean_dec(v___x_4541_);
v___x_4544_ = lean_box(0);
v_isShared_4545_ = v_isSharedCheck_4586_;
goto v_resetjp_4543_;
}
v_resetjp_4543_:
{
lean_object* v_snd_4546_; lean_object* v_fst_4547_; lean_object* v___x_4549_; uint8_t v_isShared_4550_; uint8_t v_isSharedCheck_4585_; 
v_snd_4546_ = lean_ctor_get(v_a_4542_, 1);
v_fst_4547_ = lean_ctor_get(v_a_4542_, 0);
v_isSharedCheck_4585_ = !lean_is_exclusive(v_a_4542_);
if (v_isSharedCheck_4585_ == 0)
{
v___x_4549_ = v_a_4542_;
v_isShared_4550_ = v_isSharedCheck_4585_;
goto v_resetjp_4548_;
}
else
{
lean_inc(v_snd_4546_);
lean_inc(v_fst_4547_);
lean_dec(v_a_4542_);
v___x_4549_ = lean_box(0);
v_isShared_4550_ = v_isSharedCheck_4585_;
goto v_resetjp_4548_;
}
v_resetjp_4548_:
{
lean_object* v_stream_4551_; lean_object* v_nameMap_4552_; lean_object* v_levelMap_4553_; lean_object* v_exprMap_4554_; lean_object* v_recursorRuleMap_4555_; lean_object* v_constMap_4556_; lean_object* v_constOrder_4557_; lean_object* v___x_4559_; uint8_t v_isShared_4560_; uint8_t v_isSharedCheck_4584_; 
v_stream_4551_ = lean_ctor_get(v_snd_4546_, 0);
v_nameMap_4552_ = lean_ctor_get(v_snd_4546_, 1);
v_levelMap_4553_ = lean_ctor_get(v_snd_4546_, 2);
v_exprMap_4554_ = lean_ctor_get(v_snd_4546_, 3);
v_recursorRuleMap_4555_ = lean_ctor_get(v_snd_4546_, 4);
v_constMap_4556_ = lean_ctor_get(v_snd_4546_, 5);
v_constOrder_4557_ = lean_ctor_get(v_snd_4546_, 6);
v_isSharedCheck_4584_ = !lean_is_exclusive(v_snd_4546_);
if (v_isSharedCheck_4584_ == 0)
{
v___x_4559_ = v_snd_4546_;
v_isShared_4560_ = v_isSharedCheck_4584_;
goto v_resetjp_4558_;
}
else
{
lean_inc(v_constOrder_4557_);
lean_inc(v_constMap_4556_);
lean_inc(v_recursorRuleMap_4555_);
lean_inc(v_exprMap_4554_);
lean_inc(v_levelMap_4553_);
lean_inc(v_nameMap_4552_);
lean_inc(v_stream_4551_);
lean_dec(v_snd_4546_);
v___x_4559_ = lean_box(0);
v_isShared_4560_ = v_isSharedCheck_4584_;
goto v_resetjp_4558_;
}
v_resetjp_4558_:
{
uint8_t v___x_4561_; 
v___x_4561_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4554_, v_a_4518_);
if (v___x_4561_ == 0)
{
lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___x_4565_; 
lean_del_object(v___x_4506_);
v___x_4562_ = lean_box(0);
v___x_4563_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4554_, v_a_4518_, v_fst_4547_);
if (v_isShared_4560_ == 0)
{
lean_ctor_set(v___x_4559_, 3, v___x_4563_);
v___x_4565_ = v___x_4559_;
goto v_reusejp_4564_;
}
else
{
lean_object* v_reuseFailAlloc_4572_; 
v_reuseFailAlloc_4572_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4572_, 0, v_stream_4551_);
lean_ctor_set(v_reuseFailAlloc_4572_, 1, v_nameMap_4552_);
lean_ctor_set(v_reuseFailAlloc_4572_, 2, v_levelMap_4553_);
lean_ctor_set(v_reuseFailAlloc_4572_, 3, v___x_4563_);
lean_ctor_set(v_reuseFailAlloc_4572_, 4, v_recursorRuleMap_4555_);
lean_ctor_set(v_reuseFailAlloc_4572_, 5, v_constMap_4556_);
lean_ctor_set(v_reuseFailAlloc_4572_, 6, v_constOrder_4557_);
v___x_4565_ = v_reuseFailAlloc_4572_;
goto v_reusejp_4564_;
}
v_reusejp_4564_:
{
lean_object* v___x_4567_; 
if (v_isShared_4550_ == 0)
{
lean_ctor_set(v___x_4549_, 1, v___x_4565_);
lean_ctor_set(v___x_4549_, 0, v___x_4562_);
v___x_4567_ = v___x_4549_;
goto v_reusejp_4566_;
}
else
{
lean_object* v_reuseFailAlloc_4571_; 
v_reuseFailAlloc_4571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4571_, 0, v___x_4562_);
lean_ctor_set(v_reuseFailAlloc_4571_, 1, v___x_4565_);
v___x_4567_ = v_reuseFailAlloc_4571_;
goto v_reusejp_4566_;
}
v_reusejp_4566_:
{
lean_object* v___x_4569_; 
if (v_isShared_4545_ == 0)
{
lean_ctor_set(v___x_4544_, 0, v___x_4567_);
v___x_4569_ = v___x_4544_;
goto v_reusejp_4568_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v___x_4567_);
v___x_4569_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4568_;
}
v_reusejp_4568_:
{
return v___x_4569_;
}
}
}
}
else
{
lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4579_; 
lean_del_object(v___x_4559_);
lean_dec_ref(v_constOrder_4557_);
lean_dec_ref(v_constMap_4556_);
lean_dec_ref(v_recursorRuleMap_4555_);
lean_dec_ref(v_exprMap_4554_);
lean_dec_ref(v_levelMap_4553_);
lean_dec_ref(v_nameMap_4552_);
lean_dec_ref(v_stream_4551_);
lean_del_object(v___x_4549_);
lean_dec(v_fst_4547_);
v___x_4573_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4574_ = l_Nat_reprFast(v_a_4518_);
v___x_4575_ = lean_string_append(v___x_4573_, v___x_4574_);
lean_dec_ref(v___x_4574_);
v___x_4576_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4577_ = lean_string_append(v___x_4575_, v___x_4576_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4577_);
v___x_4579_ = v___x_4506_;
goto v_reusejp_4578_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v___x_4577_);
v___x_4579_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4578_;
}
v_reusejp_4578_:
{
lean_object* v___x_4581_; 
if (v_isShared_4545_ == 0)
{
lean_ctor_set_tag(v___x_4544_, 1);
lean_ctor_set(v___x_4544_, 0, v___x_4579_);
v___x_4581_ = v___x_4544_;
goto v_reusejp_4580_;
}
else
{
lean_object* v_reuseFailAlloc_4582_; 
v_reuseFailAlloc_4582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4582_, 0, v___x_4579_);
v___x_4581_ = v_reuseFailAlloc_4582_;
goto v_reusejp_4580_;
}
v_reusejp_4580_:
{
return v___x_4581_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4587_; lean_object* v___x_4589_; uint8_t v_isShared_4590_; uint8_t v_isSharedCheck_4594_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4587_ = lean_ctor_get(v___x_4541_, 0);
v_isSharedCheck_4594_ = !lean_is_exclusive(v___x_4541_);
if (v_isSharedCheck_4594_ == 0)
{
v___x_4589_ = v___x_4541_;
v_isShared_4590_ = v_isSharedCheck_4594_;
goto v_resetjp_4588_;
}
else
{
lean_inc(v_a_4587_);
lean_dec(v___x_4541_);
v___x_4589_ = lean_box(0);
v_isShared_4590_ = v_isSharedCheck_4594_;
goto v_resetjp_4588_;
}
v_resetjp_4588_:
{
lean_object* v___x_4592_; 
if (v_isShared_4590_ == 0)
{
v___x_4592_ = v___x_4589_;
goto v_reusejp_4591_;
}
else
{
lean_object* v_reuseFailAlloc_4593_; 
v_reuseFailAlloc_4593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4593_, 0, v_a_4587_);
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
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4595_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4595_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprStrLit(v_snd_4517_, v_a_4436_);
if (lean_obj_tag(v___x_4595_) == 0)
{
lean_object* v_a_4596_; lean_object* v___x_4598_; uint8_t v_isShared_4599_; uint8_t v_isSharedCheck_4640_; 
v_a_4596_ = lean_ctor_get(v___x_4595_, 0);
v_isSharedCheck_4640_ = !lean_is_exclusive(v___x_4595_);
if (v_isSharedCheck_4640_ == 0)
{
v___x_4598_ = v___x_4595_;
v_isShared_4599_ = v_isSharedCheck_4640_;
goto v_resetjp_4597_;
}
else
{
lean_inc(v_a_4596_);
lean_dec(v___x_4595_);
v___x_4598_ = lean_box(0);
v_isShared_4599_ = v_isSharedCheck_4640_;
goto v_resetjp_4597_;
}
v_resetjp_4597_:
{
lean_object* v_snd_4600_; lean_object* v_fst_4601_; lean_object* v___x_4603_; uint8_t v_isShared_4604_; uint8_t v_isSharedCheck_4639_; 
v_snd_4600_ = lean_ctor_get(v_a_4596_, 1);
v_fst_4601_ = lean_ctor_get(v_a_4596_, 0);
v_isSharedCheck_4639_ = !lean_is_exclusive(v_a_4596_);
if (v_isSharedCheck_4639_ == 0)
{
v___x_4603_ = v_a_4596_;
v_isShared_4604_ = v_isSharedCheck_4639_;
goto v_resetjp_4602_;
}
else
{
lean_inc(v_snd_4600_);
lean_inc(v_fst_4601_);
lean_dec(v_a_4596_);
v___x_4603_ = lean_box(0);
v_isShared_4604_ = v_isSharedCheck_4639_;
goto v_resetjp_4602_;
}
v_resetjp_4602_:
{
lean_object* v_stream_4605_; lean_object* v_nameMap_4606_; lean_object* v_levelMap_4607_; lean_object* v_exprMap_4608_; lean_object* v_recursorRuleMap_4609_; lean_object* v_constMap_4610_; lean_object* v_constOrder_4611_; lean_object* v___x_4613_; uint8_t v_isShared_4614_; uint8_t v_isSharedCheck_4638_; 
v_stream_4605_ = lean_ctor_get(v_snd_4600_, 0);
v_nameMap_4606_ = lean_ctor_get(v_snd_4600_, 1);
v_levelMap_4607_ = lean_ctor_get(v_snd_4600_, 2);
v_exprMap_4608_ = lean_ctor_get(v_snd_4600_, 3);
v_recursorRuleMap_4609_ = lean_ctor_get(v_snd_4600_, 4);
v_constMap_4610_ = lean_ctor_get(v_snd_4600_, 5);
v_constOrder_4611_ = lean_ctor_get(v_snd_4600_, 6);
v_isSharedCheck_4638_ = !lean_is_exclusive(v_snd_4600_);
if (v_isSharedCheck_4638_ == 0)
{
v___x_4613_ = v_snd_4600_;
v_isShared_4614_ = v_isSharedCheck_4638_;
goto v_resetjp_4612_;
}
else
{
lean_inc(v_constOrder_4611_);
lean_inc(v_constMap_4610_);
lean_inc(v_recursorRuleMap_4609_);
lean_inc(v_exprMap_4608_);
lean_inc(v_levelMap_4607_);
lean_inc(v_nameMap_4606_);
lean_inc(v_stream_4605_);
lean_dec(v_snd_4600_);
v___x_4613_ = lean_box(0);
v_isShared_4614_ = v_isSharedCheck_4638_;
goto v_resetjp_4612_;
}
v_resetjp_4612_:
{
uint8_t v___x_4615_; 
v___x_4615_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4608_, v_a_4518_);
if (v___x_4615_ == 0)
{
lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v___x_4619_; 
lean_del_object(v___x_4506_);
v___x_4616_ = lean_box(0);
v___x_4617_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4608_, v_a_4518_, v_fst_4601_);
if (v_isShared_4614_ == 0)
{
lean_ctor_set(v___x_4613_, 3, v___x_4617_);
v___x_4619_ = v___x_4613_;
goto v_reusejp_4618_;
}
else
{
lean_object* v_reuseFailAlloc_4626_; 
v_reuseFailAlloc_4626_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4626_, 0, v_stream_4605_);
lean_ctor_set(v_reuseFailAlloc_4626_, 1, v_nameMap_4606_);
lean_ctor_set(v_reuseFailAlloc_4626_, 2, v_levelMap_4607_);
lean_ctor_set(v_reuseFailAlloc_4626_, 3, v___x_4617_);
lean_ctor_set(v_reuseFailAlloc_4626_, 4, v_recursorRuleMap_4609_);
lean_ctor_set(v_reuseFailAlloc_4626_, 5, v_constMap_4610_);
lean_ctor_set(v_reuseFailAlloc_4626_, 6, v_constOrder_4611_);
v___x_4619_ = v_reuseFailAlloc_4626_;
goto v_reusejp_4618_;
}
v_reusejp_4618_:
{
lean_object* v___x_4621_; 
if (v_isShared_4604_ == 0)
{
lean_ctor_set(v___x_4603_, 1, v___x_4619_);
lean_ctor_set(v___x_4603_, 0, v___x_4616_);
v___x_4621_ = v___x_4603_;
goto v_reusejp_4620_;
}
else
{
lean_object* v_reuseFailAlloc_4625_; 
v_reuseFailAlloc_4625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4625_, 0, v___x_4616_);
lean_ctor_set(v_reuseFailAlloc_4625_, 1, v___x_4619_);
v___x_4621_ = v_reuseFailAlloc_4625_;
goto v_reusejp_4620_;
}
v_reusejp_4620_:
{
lean_object* v___x_4623_; 
if (v_isShared_4599_ == 0)
{
lean_ctor_set(v___x_4598_, 0, v___x_4621_);
v___x_4623_ = v___x_4598_;
goto v_reusejp_4622_;
}
else
{
lean_object* v_reuseFailAlloc_4624_; 
v_reuseFailAlloc_4624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4624_, 0, v___x_4621_);
v___x_4623_ = v_reuseFailAlloc_4624_;
goto v_reusejp_4622_;
}
v_reusejp_4622_:
{
return v___x_4623_;
}
}
}
}
else
{
lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4633_; 
lean_del_object(v___x_4613_);
lean_dec_ref(v_constOrder_4611_);
lean_dec_ref(v_constMap_4610_);
lean_dec_ref(v_recursorRuleMap_4609_);
lean_dec_ref(v_exprMap_4608_);
lean_dec_ref(v_levelMap_4607_);
lean_dec_ref(v_nameMap_4606_);
lean_dec_ref(v_stream_4605_);
lean_del_object(v___x_4603_);
lean_dec(v_fst_4601_);
v___x_4627_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4628_ = l_Nat_reprFast(v_a_4518_);
v___x_4629_ = lean_string_append(v___x_4627_, v___x_4628_);
lean_dec_ref(v___x_4628_);
v___x_4630_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4631_ = lean_string_append(v___x_4629_, v___x_4630_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4631_);
v___x_4633_ = v___x_4506_;
goto v_reusejp_4632_;
}
else
{
lean_object* v_reuseFailAlloc_4637_; 
v_reuseFailAlloc_4637_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4637_, 0, v___x_4631_);
v___x_4633_ = v_reuseFailAlloc_4637_;
goto v_reusejp_4632_;
}
v_reusejp_4632_:
{
lean_object* v___x_4635_; 
if (v_isShared_4599_ == 0)
{
lean_ctor_set_tag(v___x_4598_, 1);
lean_ctor_set(v___x_4598_, 0, v___x_4633_);
v___x_4635_ = v___x_4598_;
goto v_reusejp_4634_;
}
else
{
lean_object* v_reuseFailAlloc_4636_; 
v_reuseFailAlloc_4636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4636_, 0, v___x_4633_);
v___x_4635_ = v_reuseFailAlloc_4636_;
goto v_reusejp_4634_;
}
v_reusejp_4634_:
{
return v___x_4635_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4641_; lean_object* v___x_4643_; uint8_t v_isShared_4644_; uint8_t v_isSharedCheck_4648_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4641_ = lean_ctor_get(v___x_4595_, 0);
v_isSharedCheck_4648_ = !lean_is_exclusive(v___x_4595_);
if (v_isSharedCheck_4648_ == 0)
{
v___x_4643_ = v___x_4595_;
v_isShared_4644_ = v_isSharedCheck_4648_;
goto v_resetjp_4642_;
}
else
{
lean_inc(v_a_4641_);
lean_dec(v___x_4595_);
v___x_4643_ = lean_box(0);
v_isShared_4644_ = v_isSharedCheck_4648_;
goto v_resetjp_4642_;
}
v_resetjp_4642_:
{
lean_object* v___x_4646_; 
if (v_isShared_4644_ == 0)
{
v___x_4646_ = v___x_4643_;
goto v_reusejp_4645_;
}
else
{
lean_object* v_reuseFailAlloc_4647_; 
v_reuseFailAlloc_4647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4647_, 0, v_a_4641_);
v___x_4646_ = v_reuseFailAlloc_4647_;
goto v_reusejp_4645_;
}
v_reusejp_4645_:
{
return v___x_4646_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4649_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4649_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprNatLit(v_snd_4517_, v_a_4436_);
if (lean_obj_tag(v___x_4649_) == 0)
{
lean_object* v_a_4650_; lean_object* v___x_4652_; uint8_t v_isShared_4653_; uint8_t v_isSharedCheck_4694_; 
v_a_4650_ = lean_ctor_get(v___x_4649_, 0);
v_isSharedCheck_4694_ = !lean_is_exclusive(v___x_4649_);
if (v_isSharedCheck_4694_ == 0)
{
v___x_4652_ = v___x_4649_;
v_isShared_4653_ = v_isSharedCheck_4694_;
goto v_resetjp_4651_;
}
else
{
lean_inc(v_a_4650_);
lean_dec(v___x_4649_);
v___x_4652_ = lean_box(0);
v_isShared_4653_ = v_isSharedCheck_4694_;
goto v_resetjp_4651_;
}
v_resetjp_4651_:
{
lean_object* v_snd_4654_; lean_object* v_fst_4655_; lean_object* v___x_4657_; uint8_t v_isShared_4658_; uint8_t v_isSharedCheck_4693_; 
v_snd_4654_ = lean_ctor_get(v_a_4650_, 1);
v_fst_4655_ = lean_ctor_get(v_a_4650_, 0);
v_isSharedCheck_4693_ = !lean_is_exclusive(v_a_4650_);
if (v_isSharedCheck_4693_ == 0)
{
v___x_4657_ = v_a_4650_;
v_isShared_4658_ = v_isSharedCheck_4693_;
goto v_resetjp_4656_;
}
else
{
lean_inc(v_snd_4654_);
lean_inc(v_fst_4655_);
lean_dec(v_a_4650_);
v___x_4657_ = lean_box(0);
v_isShared_4658_ = v_isSharedCheck_4693_;
goto v_resetjp_4656_;
}
v_resetjp_4656_:
{
lean_object* v_stream_4659_; lean_object* v_nameMap_4660_; lean_object* v_levelMap_4661_; lean_object* v_exprMap_4662_; lean_object* v_recursorRuleMap_4663_; lean_object* v_constMap_4664_; lean_object* v_constOrder_4665_; lean_object* v___x_4667_; uint8_t v_isShared_4668_; uint8_t v_isSharedCheck_4692_; 
v_stream_4659_ = lean_ctor_get(v_snd_4654_, 0);
v_nameMap_4660_ = lean_ctor_get(v_snd_4654_, 1);
v_levelMap_4661_ = lean_ctor_get(v_snd_4654_, 2);
v_exprMap_4662_ = lean_ctor_get(v_snd_4654_, 3);
v_recursorRuleMap_4663_ = lean_ctor_get(v_snd_4654_, 4);
v_constMap_4664_ = lean_ctor_get(v_snd_4654_, 5);
v_constOrder_4665_ = lean_ctor_get(v_snd_4654_, 6);
v_isSharedCheck_4692_ = !lean_is_exclusive(v_snd_4654_);
if (v_isSharedCheck_4692_ == 0)
{
v___x_4667_ = v_snd_4654_;
v_isShared_4668_ = v_isSharedCheck_4692_;
goto v_resetjp_4666_;
}
else
{
lean_inc(v_constOrder_4665_);
lean_inc(v_constMap_4664_);
lean_inc(v_recursorRuleMap_4663_);
lean_inc(v_exprMap_4662_);
lean_inc(v_levelMap_4661_);
lean_inc(v_nameMap_4660_);
lean_inc(v_stream_4659_);
lean_dec(v_snd_4654_);
v___x_4667_ = lean_box(0);
v_isShared_4668_ = v_isSharedCheck_4692_;
goto v_resetjp_4666_;
}
v_resetjp_4666_:
{
uint8_t v___x_4669_; 
v___x_4669_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4662_, v_a_4518_);
if (v___x_4669_ == 0)
{
lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4673_; 
lean_del_object(v___x_4506_);
v___x_4670_ = lean_box(0);
v___x_4671_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4662_, v_a_4518_, v_fst_4655_);
if (v_isShared_4668_ == 0)
{
lean_ctor_set(v___x_4667_, 3, v___x_4671_);
v___x_4673_ = v___x_4667_;
goto v_reusejp_4672_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v_stream_4659_);
lean_ctor_set(v_reuseFailAlloc_4680_, 1, v_nameMap_4660_);
lean_ctor_set(v_reuseFailAlloc_4680_, 2, v_levelMap_4661_);
lean_ctor_set(v_reuseFailAlloc_4680_, 3, v___x_4671_);
lean_ctor_set(v_reuseFailAlloc_4680_, 4, v_recursorRuleMap_4663_);
lean_ctor_set(v_reuseFailAlloc_4680_, 5, v_constMap_4664_);
lean_ctor_set(v_reuseFailAlloc_4680_, 6, v_constOrder_4665_);
v___x_4673_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4672_;
}
v_reusejp_4672_:
{
lean_object* v___x_4675_; 
if (v_isShared_4658_ == 0)
{
lean_ctor_set(v___x_4657_, 1, v___x_4673_);
lean_ctor_set(v___x_4657_, 0, v___x_4670_);
v___x_4675_ = v___x_4657_;
goto v_reusejp_4674_;
}
else
{
lean_object* v_reuseFailAlloc_4679_; 
v_reuseFailAlloc_4679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4679_, 0, v___x_4670_);
lean_ctor_set(v_reuseFailAlloc_4679_, 1, v___x_4673_);
v___x_4675_ = v_reuseFailAlloc_4679_;
goto v_reusejp_4674_;
}
v_reusejp_4674_:
{
lean_object* v___x_4677_; 
if (v_isShared_4653_ == 0)
{
lean_ctor_set(v___x_4652_, 0, v___x_4675_);
v___x_4677_ = v___x_4652_;
goto v_reusejp_4676_;
}
else
{
lean_object* v_reuseFailAlloc_4678_; 
v_reuseFailAlloc_4678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4678_, 0, v___x_4675_);
v___x_4677_ = v_reuseFailAlloc_4678_;
goto v_reusejp_4676_;
}
v_reusejp_4676_:
{
return v___x_4677_;
}
}
}
}
else
{
lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4687_; 
lean_del_object(v___x_4667_);
lean_dec_ref(v_constOrder_4665_);
lean_dec_ref(v_constMap_4664_);
lean_dec_ref(v_recursorRuleMap_4663_);
lean_dec_ref(v_exprMap_4662_);
lean_dec_ref(v_levelMap_4661_);
lean_dec_ref(v_nameMap_4660_);
lean_dec_ref(v_stream_4659_);
lean_del_object(v___x_4657_);
lean_dec(v_fst_4655_);
v___x_4681_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4682_ = l_Nat_reprFast(v_a_4518_);
v___x_4683_ = lean_string_append(v___x_4681_, v___x_4682_);
lean_dec_ref(v___x_4682_);
v___x_4684_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4685_ = lean_string_append(v___x_4683_, v___x_4684_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4685_);
v___x_4687_ = v___x_4506_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4691_; 
v_reuseFailAlloc_4691_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4691_, 0, v___x_4685_);
v___x_4687_ = v_reuseFailAlloc_4691_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
lean_object* v___x_4689_; 
if (v_isShared_4653_ == 0)
{
lean_ctor_set_tag(v___x_4652_, 1);
lean_ctor_set(v___x_4652_, 0, v___x_4687_);
v___x_4689_ = v___x_4652_;
goto v_reusejp_4688_;
}
else
{
lean_object* v_reuseFailAlloc_4690_; 
v_reuseFailAlloc_4690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4690_, 0, v___x_4687_);
v___x_4689_ = v_reuseFailAlloc_4690_;
goto v_reusejp_4688_;
}
v_reusejp_4688_:
{
return v___x_4689_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4695_; lean_object* v___x_4697_; uint8_t v_isShared_4698_; uint8_t v_isSharedCheck_4702_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4695_ = lean_ctor_get(v___x_4649_, 0);
v_isSharedCheck_4702_ = !lean_is_exclusive(v___x_4649_);
if (v_isSharedCheck_4702_ == 0)
{
v___x_4697_ = v___x_4649_;
v_isShared_4698_ = v_isSharedCheck_4702_;
goto v_resetjp_4696_;
}
else
{
lean_inc(v_a_4695_);
lean_dec(v___x_4649_);
v___x_4697_ = lean_box(0);
v_isShared_4698_ = v_isSharedCheck_4702_;
goto v_resetjp_4696_;
}
v_resetjp_4696_:
{
lean_object* v___x_4700_; 
if (v_isShared_4698_ == 0)
{
v___x_4700_ = v___x_4697_;
goto v_reusejp_4699_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v_a_4695_);
v___x_4700_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4699_;
}
v_reusejp_4699_:
{
return v___x_4700_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4703_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4703_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprProj(v_snd_4517_, v_a_4436_);
lean_dec(v_snd_4517_);
if (lean_obj_tag(v___x_4703_) == 0)
{
lean_object* v_a_4704_; lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4748_; 
v_a_4704_ = lean_ctor_get(v___x_4703_, 0);
v_isSharedCheck_4748_ = !lean_is_exclusive(v___x_4703_);
if (v_isSharedCheck_4748_ == 0)
{
v___x_4706_ = v___x_4703_;
v_isShared_4707_ = v_isSharedCheck_4748_;
goto v_resetjp_4705_;
}
else
{
lean_inc(v_a_4704_);
lean_dec(v___x_4703_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4748_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v_snd_4708_; lean_object* v_fst_4709_; lean_object* v___x_4711_; uint8_t v_isShared_4712_; uint8_t v_isSharedCheck_4747_; 
v_snd_4708_ = lean_ctor_get(v_a_4704_, 1);
v_fst_4709_ = lean_ctor_get(v_a_4704_, 0);
v_isSharedCheck_4747_ = !lean_is_exclusive(v_a_4704_);
if (v_isSharedCheck_4747_ == 0)
{
v___x_4711_ = v_a_4704_;
v_isShared_4712_ = v_isSharedCheck_4747_;
goto v_resetjp_4710_;
}
else
{
lean_inc(v_snd_4708_);
lean_inc(v_fst_4709_);
lean_dec(v_a_4704_);
v___x_4711_ = lean_box(0);
v_isShared_4712_ = v_isSharedCheck_4747_;
goto v_resetjp_4710_;
}
v_resetjp_4710_:
{
lean_object* v_stream_4713_; lean_object* v_nameMap_4714_; lean_object* v_levelMap_4715_; lean_object* v_exprMap_4716_; lean_object* v_recursorRuleMap_4717_; lean_object* v_constMap_4718_; lean_object* v_constOrder_4719_; lean_object* v___x_4721_; uint8_t v_isShared_4722_; uint8_t v_isSharedCheck_4746_; 
v_stream_4713_ = lean_ctor_get(v_snd_4708_, 0);
v_nameMap_4714_ = lean_ctor_get(v_snd_4708_, 1);
v_levelMap_4715_ = lean_ctor_get(v_snd_4708_, 2);
v_exprMap_4716_ = lean_ctor_get(v_snd_4708_, 3);
v_recursorRuleMap_4717_ = lean_ctor_get(v_snd_4708_, 4);
v_constMap_4718_ = lean_ctor_get(v_snd_4708_, 5);
v_constOrder_4719_ = lean_ctor_get(v_snd_4708_, 6);
v_isSharedCheck_4746_ = !lean_is_exclusive(v_snd_4708_);
if (v_isSharedCheck_4746_ == 0)
{
v___x_4721_ = v_snd_4708_;
v_isShared_4722_ = v_isSharedCheck_4746_;
goto v_resetjp_4720_;
}
else
{
lean_inc(v_constOrder_4719_);
lean_inc(v_constMap_4718_);
lean_inc(v_recursorRuleMap_4717_);
lean_inc(v_exprMap_4716_);
lean_inc(v_levelMap_4715_);
lean_inc(v_nameMap_4714_);
lean_inc(v_stream_4713_);
lean_dec(v_snd_4708_);
v___x_4721_ = lean_box(0);
v_isShared_4722_ = v_isSharedCheck_4746_;
goto v_resetjp_4720_;
}
v_resetjp_4720_:
{
uint8_t v___x_4723_; 
v___x_4723_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4716_, v_a_4518_);
if (v___x_4723_ == 0)
{
lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4727_; 
lean_del_object(v___x_4506_);
v___x_4724_ = lean_box(0);
v___x_4725_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4716_, v_a_4518_, v_fst_4709_);
if (v_isShared_4722_ == 0)
{
lean_ctor_set(v___x_4721_, 3, v___x_4725_);
v___x_4727_ = v___x_4721_;
goto v_reusejp_4726_;
}
else
{
lean_object* v_reuseFailAlloc_4734_; 
v_reuseFailAlloc_4734_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4734_, 0, v_stream_4713_);
lean_ctor_set(v_reuseFailAlloc_4734_, 1, v_nameMap_4714_);
lean_ctor_set(v_reuseFailAlloc_4734_, 2, v_levelMap_4715_);
lean_ctor_set(v_reuseFailAlloc_4734_, 3, v___x_4725_);
lean_ctor_set(v_reuseFailAlloc_4734_, 4, v_recursorRuleMap_4717_);
lean_ctor_set(v_reuseFailAlloc_4734_, 5, v_constMap_4718_);
lean_ctor_set(v_reuseFailAlloc_4734_, 6, v_constOrder_4719_);
v___x_4727_ = v_reuseFailAlloc_4734_;
goto v_reusejp_4726_;
}
v_reusejp_4726_:
{
lean_object* v___x_4729_; 
if (v_isShared_4712_ == 0)
{
lean_ctor_set(v___x_4711_, 1, v___x_4727_);
lean_ctor_set(v___x_4711_, 0, v___x_4724_);
v___x_4729_ = v___x_4711_;
goto v_reusejp_4728_;
}
else
{
lean_object* v_reuseFailAlloc_4733_; 
v_reuseFailAlloc_4733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4733_, 0, v___x_4724_);
lean_ctor_set(v_reuseFailAlloc_4733_, 1, v___x_4727_);
v___x_4729_ = v_reuseFailAlloc_4733_;
goto v_reusejp_4728_;
}
v_reusejp_4728_:
{
lean_object* v___x_4731_; 
if (v_isShared_4707_ == 0)
{
lean_ctor_set(v___x_4706_, 0, v___x_4729_);
v___x_4731_ = v___x_4706_;
goto v_reusejp_4730_;
}
else
{
lean_object* v_reuseFailAlloc_4732_; 
v_reuseFailAlloc_4732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4732_, 0, v___x_4729_);
v___x_4731_ = v_reuseFailAlloc_4732_;
goto v_reusejp_4730_;
}
v_reusejp_4730_:
{
return v___x_4731_;
}
}
}
}
else
{
lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v___x_4737_; lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4741_; 
lean_del_object(v___x_4721_);
lean_dec_ref(v_constOrder_4719_);
lean_dec_ref(v_constMap_4718_);
lean_dec_ref(v_recursorRuleMap_4717_);
lean_dec_ref(v_exprMap_4716_);
lean_dec_ref(v_levelMap_4715_);
lean_dec_ref(v_nameMap_4714_);
lean_dec_ref(v_stream_4713_);
lean_del_object(v___x_4711_);
lean_dec(v_fst_4709_);
v___x_4735_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4736_ = l_Nat_reprFast(v_a_4518_);
v___x_4737_ = lean_string_append(v___x_4735_, v___x_4736_);
lean_dec_ref(v___x_4736_);
v___x_4738_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4739_ = lean_string_append(v___x_4737_, v___x_4738_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4739_);
v___x_4741_ = v___x_4506_;
goto v_reusejp_4740_;
}
else
{
lean_object* v_reuseFailAlloc_4745_; 
v_reuseFailAlloc_4745_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4745_, 0, v___x_4739_);
v___x_4741_ = v_reuseFailAlloc_4745_;
goto v_reusejp_4740_;
}
v_reusejp_4740_:
{
lean_object* v___x_4743_; 
if (v_isShared_4707_ == 0)
{
lean_ctor_set_tag(v___x_4706_, 1);
lean_ctor_set(v___x_4706_, 0, v___x_4741_);
v___x_4743_ = v___x_4706_;
goto v_reusejp_4742_;
}
else
{
lean_object* v_reuseFailAlloc_4744_; 
v_reuseFailAlloc_4744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4744_, 0, v___x_4741_);
v___x_4743_ = v_reuseFailAlloc_4744_;
goto v_reusejp_4742_;
}
v_reusejp_4742_:
{
return v___x_4743_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4749_; lean_object* v___x_4751_; uint8_t v_isShared_4752_; uint8_t v_isSharedCheck_4756_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4749_ = lean_ctor_get(v___x_4703_, 0);
v_isSharedCheck_4756_ = !lean_is_exclusive(v___x_4703_);
if (v_isSharedCheck_4756_ == 0)
{
v___x_4751_ = v___x_4703_;
v_isShared_4752_ = v_isSharedCheck_4756_;
goto v_resetjp_4750_;
}
else
{
lean_inc(v_a_4749_);
lean_dec(v___x_4703_);
v___x_4751_ = lean_box(0);
v_isShared_4752_ = v_isSharedCheck_4756_;
goto v_resetjp_4750_;
}
v_resetjp_4750_:
{
lean_object* v___x_4754_; 
if (v_isShared_4752_ == 0)
{
v___x_4754_ = v___x_4751_;
goto v_reusejp_4753_;
}
else
{
lean_object* v_reuseFailAlloc_4755_; 
v_reuseFailAlloc_4755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4755_, 0, v_a_4749_);
v___x_4754_ = v_reuseFailAlloc_4755_;
goto v_reusejp_4753_;
}
v_reusejp_4753_:
{
return v___x_4754_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4757_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4757_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLetE(v_snd_4517_, v_a_4436_);
lean_dec(v_snd_4517_);
if (lean_obj_tag(v___x_4757_) == 0)
{
lean_object* v_a_4758_; lean_object* v___x_4760_; uint8_t v_isShared_4761_; uint8_t v_isSharedCheck_4802_; 
v_a_4758_ = lean_ctor_get(v___x_4757_, 0);
v_isSharedCheck_4802_ = !lean_is_exclusive(v___x_4757_);
if (v_isSharedCheck_4802_ == 0)
{
v___x_4760_ = v___x_4757_;
v_isShared_4761_ = v_isSharedCheck_4802_;
goto v_resetjp_4759_;
}
else
{
lean_inc(v_a_4758_);
lean_dec(v___x_4757_);
v___x_4760_ = lean_box(0);
v_isShared_4761_ = v_isSharedCheck_4802_;
goto v_resetjp_4759_;
}
v_resetjp_4759_:
{
lean_object* v_snd_4762_; lean_object* v_fst_4763_; lean_object* v___x_4765_; uint8_t v_isShared_4766_; uint8_t v_isSharedCheck_4801_; 
v_snd_4762_ = lean_ctor_get(v_a_4758_, 1);
v_fst_4763_ = lean_ctor_get(v_a_4758_, 0);
v_isSharedCheck_4801_ = !lean_is_exclusive(v_a_4758_);
if (v_isSharedCheck_4801_ == 0)
{
v___x_4765_ = v_a_4758_;
v_isShared_4766_ = v_isSharedCheck_4801_;
goto v_resetjp_4764_;
}
else
{
lean_inc(v_snd_4762_);
lean_inc(v_fst_4763_);
lean_dec(v_a_4758_);
v___x_4765_ = lean_box(0);
v_isShared_4766_ = v_isSharedCheck_4801_;
goto v_resetjp_4764_;
}
v_resetjp_4764_:
{
lean_object* v_stream_4767_; lean_object* v_nameMap_4768_; lean_object* v_levelMap_4769_; lean_object* v_exprMap_4770_; lean_object* v_recursorRuleMap_4771_; lean_object* v_constMap_4772_; lean_object* v_constOrder_4773_; lean_object* v___x_4775_; uint8_t v_isShared_4776_; uint8_t v_isSharedCheck_4800_; 
v_stream_4767_ = lean_ctor_get(v_snd_4762_, 0);
v_nameMap_4768_ = lean_ctor_get(v_snd_4762_, 1);
v_levelMap_4769_ = lean_ctor_get(v_snd_4762_, 2);
v_exprMap_4770_ = lean_ctor_get(v_snd_4762_, 3);
v_recursorRuleMap_4771_ = lean_ctor_get(v_snd_4762_, 4);
v_constMap_4772_ = lean_ctor_get(v_snd_4762_, 5);
v_constOrder_4773_ = lean_ctor_get(v_snd_4762_, 6);
v_isSharedCheck_4800_ = !lean_is_exclusive(v_snd_4762_);
if (v_isSharedCheck_4800_ == 0)
{
v___x_4775_ = v_snd_4762_;
v_isShared_4776_ = v_isSharedCheck_4800_;
goto v_resetjp_4774_;
}
else
{
lean_inc(v_constOrder_4773_);
lean_inc(v_constMap_4772_);
lean_inc(v_recursorRuleMap_4771_);
lean_inc(v_exprMap_4770_);
lean_inc(v_levelMap_4769_);
lean_inc(v_nameMap_4768_);
lean_inc(v_stream_4767_);
lean_dec(v_snd_4762_);
v___x_4775_ = lean_box(0);
v_isShared_4776_ = v_isSharedCheck_4800_;
goto v_resetjp_4774_;
}
v_resetjp_4774_:
{
uint8_t v___x_4777_; 
v___x_4777_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4770_, v_a_4518_);
if (v___x_4777_ == 0)
{
lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4781_; 
lean_del_object(v___x_4506_);
v___x_4778_ = lean_box(0);
v___x_4779_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4770_, v_a_4518_, v_fst_4763_);
if (v_isShared_4776_ == 0)
{
lean_ctor_set(v___x_4775_, 3, v___x_4779_);
v___x_4781_ = v___x_4775_;
goto v_reusejp_4780_;
}
else
{
lean_object* v_reuseFailAlloc_4788_; 
v_reuseFailAlloc_4788_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4788_, 0, v_stream_4767_);
lean_ctor_set(v_reuseFailAlloc_4788_, 1, v_nameMap_4768_);
lean_ctor_set(v_reuseFailAlloc_4788_, 2, v_levelMap_4769_);
lean_ctor_set(v_reuseFailAlloc_4788_, 3, v___x_4779_);
lean_ctor_set(v_reuseFailAlloc_4788_, 4, v_recursorRuleMap_4771_);
lean_ctor_set(v_reuseFailAlloc_4788_, 5, v_constMap_4772_);
lean_ctor_set(v_reuseFailAlloc_4788_, 6, v_constOrder_4773_);
v___x_4781_ = v_reuseFailAlloc_4788_;
goto v_reusejp_4780_;
}
v_reusejp_4780_:
{
lean_object* v___x_4783_; 
if (v_isShared_4766_ == 0)
{
lean_ctor_set(v___x_4765_, 1, v___x_4781_);
lean_ctor_set(v___x_4765_, 0, v___x_4778_);
v___x_4783_ = v___x_4765_;
goto v_reusejp_4782_;
}
else
{
lean_object* v_reuseFailAlloc_4787_; 
v_reuseFailAlloc_4787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4787_, 0, v___x_4778_);
lean_ctor_set(v_reuseFailAlloc_4787_, 1, v___x_4781_);
v___x_4783_ = v_reuseFailAlloc_4787_;
goto v_reusejp_4782_;
}
v_reusejp_4782_:
{
lean_object* v___x_4785_; 
if (v_isShared_4761_ == 0)
{
lean_ctor_set(v___x_4760_, 0, v___x_4783_);
v___x_4785_ = v___x_4760_;
goto v_reusejp_4784_;
}
else
{
lean_object* v_reuseFailAlloc_4786_; 
v_reuseFailAlloc_4786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4786_, 0, v___x_4783_);
v___x_4785_ = v_reuseFailAlloc_4786_;
goto v_reusejp_4784_;
}
v_reusejp_4784_:
{
return v___x_4785_;
}
}
}
}
else
{
lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4795_; 
lean_del_object(v___x_4775_);
lean_dec_ref(v_constOrder_4773_);
lean_dec_ref(v_constMap_4772_);
lean_dec_ref(v_recursorRuleMap_4771_);
lean_dec_ref(v_exprMap_4770_);
lean_dec_ref(v_levelMap_4769_);
lean_dec_ref(v_nameMap_4768_);
lean_dec_ref(v_stream_4767_);
lean_del_object(v___x_4765_);
lean_dec(v_fst_4763_);
v___x_4789_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4790_ = l_Nat_reprFast(v_a_4518_);
v___x_4791_ = lean_string_append(v___x_4789_, v___x_4790_);
lean_dec_ref(v___x_4790_);
v___x_4792_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4793_ = lean_string_append(v___x_4791_, v___x_4792_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4793_);
v___x_4795_ = v___x_4506_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4799_; 
v_reuseFailAlloc_4799_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4799_, 0, v___x_4793_);
v___x_4795_ = v_reuseFailAlloc_4799_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
lean_object* v___x_4797_; 
if (v_isShared_4761_ == 0)
{
lean_ctor_set_tag(v___x_4760_, 1);
lean_ctor_set(v___x_4760_, 0, v___x_4795_);
v___x_4797_ = v___x_4760_;
goto v_reusejp_4796_;
}
else
{
lean_object* v_reuseFailAlloc_4798_; 
v_reuseFailAlloc_4798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4798_, 0, v___x_4795_);
v___x_4797_ = v_reuseFailAlloc_4798_;
goto v_reusejp_4796_;
}
v_reusejp_4796_:
{
return v___x_4797_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4803_; lean_object* v___x_4805_; uint8_t v_isShared_4806_; uint8_t v_isSharedCheck_4810_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4803_ = lean_ctor_get(v___x_4757_, 0);
v_isSharedCheck_4810_ = !lean_is_exclusive(v___x_4757_);
if (v_isSharedCheck_4810_ == 0)
{
v___x_4805_ = v___x_4757_;
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
else
{
lean_inc(v_a_4803_);
lean_dec(v___x_4757_);
v___x_4805_ = lean_box(0);
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
v_resetjp_4804_:
{
lean_object* v___x_4808_; 
if (v_isShared_4806_ == 0)
{
v___x_4808_ = v___x_4805_;
goto v_reusejp_4807_;
}
else
{
lean_object* v_reuseFailAlloc_4809_; 
v_reuseFailAlloc_4809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4809_, 0, v_a_4803_);
v___x_4808_ = v_reuseFailAlloc_4809_;
goto v_reusejp_4807_;
}
v_reusejp_4807_:
{
return v___x_4808_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4811_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4811_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprForallE(v_snd_4517_, v_a_4436_);
lean_dec(v_snd_4517_);
if (lean_obj_tag(v___x_4811_) == 0)
{
lean_object* v_a_4812_; lean_object* v___x_4814_; uint8_t v_isShared_4815_; uint8_t v_isSharedCheck_4856_; 
v_a_4812_ = lean_ctor_get(v___x_4811_, 0);
v_isSharedCheck_4856_ = !lean_is_exclusive(v___x_4811_);
if (v_isSharedCheck_4856_ == 0)
{
v___x_4814_ = v___x_4811_;
v_isShared_4815_ = v_isSharedCheck_4856_;
goto v_resetjp_4813_;
}
else
{
lean_inc(v_a_4812_);
lean_dec(v___x_4811_);
v___x_4814_ = lean_box(0);
v_isShared_4815_ = v_isSharedCheck_4856_;
goto v_resetjp_4813_;
}
v_resetjp_4813_:
{
lean_object* v_snd_4816_; lean_object* v_fst_4817_; lean_object* v___x_4819_; uint8_t v_isShared_4820_; uint8_t v_isSharedCheck_4855_; 
v_snd_4816_ = lean_ctor_get(v_a_4812_, 1);
v_fst_4817_ = lean_ctor_get(v_a_4812_, 0);
v_isSharedCheck_4855_ = !lean_is_exclusive(v_a_4812_);
if (v_isSharedCheck_4855_ == 0)
{
v___x_4819_ = v_a_4812_;
v_isShared_4820_ = v_isSharedCheck_4855_;
goto v_resetjp_4818_;
}
else
{
lean_inc(v_snd_4816_);
lean_inc(v_fst_4817_);
lean_dec(v_a_4812_);
v___x_4819_ = lean_box(0);
v_isShared_4820_ = v_isSharedCheck_4855_;
goto v_resetjp_4818_;
}
v_resetjp_4818_:
{
lean_object* v_stream_4821_; lean_object* v_nameMap_4822_; lean_object* v_levelMap_4823_; lean_object* v_exprMap_4824_; lean_object* v_recursorRuleMap_4825_; lean_object* v_constMap_4826_; lean_object* v_constOrder_4827_; lean_object* v___x_4829_; uint8_t v_isShared_4830_; uint8_t v_isSharedCheck_4854_; 
v_stream_4821_ = lean_ctor_get(v_snd_4816_, 0);
v_nameMap_4822_ = lean_ctor_get(v_snd_4816_, 1);
v_levelMap_4823_ = lean_ctor_get(v_snd_4816_, 2);
v_exprMap_4824_ = lean_ctor_get(v_snd_4816_, 3);
v_recursorRuleMap_4825_ = lean_ctor_get(v_snd_4816_, 4);
v_constMap_4826_ = lean_ctor_get(v_snd_4816_, 5);
v_constOrder_4827_ = lean_ctor_get(v_snd_4816_, 6);
v_isSharedCheck_4854_ = !lean_is_exclusive(v_snd_4816_);
if (v_isSharedCheck_4854_ == 0)
{
v___x_4829_ = v_snd_4816_;
v_isShared_4830_ = v_isSharedCheck_4854_;
goto v_resetjp_4828_;
}
else
{
lean_inc(v_constOrder_4827_);
lean_inc(v_constMap_4826_);
lean_inc(v_recursorRuleMap_4825_);
lean_inc(v_exprMap_4824_);
lean_inc(v_levelMap_4823_);
lean_inc(v_nameMap_4822_);
lean_inc(v_stream_4821_);
lean_dec(v_snd_4816_);
v___x_4829_ = lean_box(0);
v_isShared_4830_ = v_isSharedCheck_4854_;
goto v_resetjp_4828_;
}
v_resetjp_4828_:
{
uint8_t v___x_4831_; 
v___x_4831_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4824_, v_a_4518_);
if (v___x_4831_ == 0)
{
lean_object* v___x_4832_; lean_object* v___x_4833_; lean_object* v___x_4835_; 
lean_del_object(v___x_4506_);
v___x_4832_ = lean_box(0);
v___x_4833_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4824_, v_a_4518_, v_fst_4817_);
if (v_isShared_4830_ == 0)
{
lean_ctor_set(v___x_4829_, 3, v___x_4833_);
v___x_4835_ = v___x_4829_;
goto v_reusejp_4834_;
}
else
{
lean_object* v_reuseFailAlloc_4842_; 
v_reuseFailAlloc_4842_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4842_, 0, v_stream_4821_);
lean_ctor_set(v_reuseFailAlloc_4842_, 1, v_nameMap_4822_);
lean_ctor_set(v_reuseFailAlloc_4842_, 2, v_levelMap_4823_);
lean_ctor_set(v_reuseFailAlloc_4842_, 3, v___x_4833_);
lean_ctor_set(v_reuseFailAlloc_4842_, 4, v_recursorRuleMap_4825_);
lean_ctor_set(v_reuseFailAlloc_4842_, 5, v_constMap_4826_);
lean_ctor_set(v_reuseFailAlloc_4842_, 6, v_constOrder_4827_);
v___x_4835_ = v_reuseFailAlloc_4842_;
goto v_reusejp_4834_;
}
v_reusejp_4834_:
{
lean_object* v___x_4837_; 
if (v_isShared_4820_ == 0)
{
lean_ctor_set(v___x_4819_, 1, v___x_4835_);
lean_ctor_set(v___x_4819_, 0, v___x_4832_);
v___x_4837_ = v___x_4819_;
goto v_reusejp_4836_;
}
else
{
lean_object* v_reuseFailAlloc_4841_; 
v_reuseFailAlloc_4841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4841_, 0, v___x_4832_);
lean_ctor_set(v_reuseFailAlloc_4841_, 1, v___x_4835_);
v___x_4837_ = v_reuseFailAlloc_4841_;
goto v_reusejp_4836_;
}
v_reusejp_4836_:
{
lean_object* v___x_4839_; 
if (v_isShared_4815_ == 0)
{
lean_ctor_set(v___x_4814_, 0, v___x_4837_);
v___x_4839_ = v___x_4814_;
goto v_reusejp_4838_;
}
else
{
lean_object* v_reuseFailAlloc_4840_; 
v_reuseFailAlloc_4840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4840_, 0, v___x_4837_);
v___x_4839_ = v_reuseFailAlloc_4840_;
goto v_reusejp_4838_;
}
v_reusejp_4838_:
{
return v___x_4839_;
}
}
}
}
else
{
lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4849_; 
lean_del_object(v___x_4829_);
lean_dec_ref(v_constOrder_4827_);
lean_dec_ref(v_constMap_4826_);
lean_dec_ref(v_recursorRuleMap_4825_);
lean_dec_ref(v_exprMap_4824_);
lean_dec_ref(v_levelMap_4823_);
lean_dec_ref(v_nameMap_4822_);
lean_dec_ref(v_stream_4821_);
lean_del_object(v___x_4819_);
lean_dec(v_fst_4817_);
v___x_4843_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4844_ = l_Nat_reprFast(v_a_4518_);
v___x_4845_ = lean_string_append(v___x_4843_, v___x_4844_);
lean_dec_ref(v___x_4844_);
v___x_4846_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4847_ = lean_string_append(v___x_4845_, v___x_4846_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4847_);
v___x_4849_ = v___x_4506_;
goto v_reusejp_4848_;
}
else
{
lean_object* v_reuseFailAlloc_4853_; 
v_reuseFailAlloc_4853_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4853_, 0, v___x_4847_);
v___x_4849_ = v_reuseFailAlloc_4853_;
goto v_reusejp_4848_;
}
v_reusejp_4848_:
{
lean_object* v___x_4851_; 
if (v_isShared_4815_ == 0)
{
lean_ctor_set_tag(v___x_4814_, 1);
lean_ctor_set(v___x_4814_, 0, v___x_4849_);
v___x_4851_ = v___x_4814_;
goto v_reusejp_4850_;
}
else
{
lean_object* v_reuseFailAlloc_4852_; 
v_reuseFailAlloc_4852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4852_, 0, v___x_4849_);
v___x_4851_ = v_reuseFailAlloc_4852_;
goto v_reusejp_4850_;
}
v_reusejp_4850_:
{
return v___x_4851_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4857_; lean_object* v___x_4859_; uint8_t v_isShared_4860_; uint8_t v_isSharedCheck_4864_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4857_ = lean_ctor_get(v___x_4811_, 0);
v_isSharedCheck_4864_ = !lean_is_exclusive(v___x_4811_);
if (v_isSharedCheck_4864_ == 0)
{
v___x_4859_ = v___x_4811_;
v_isShared_4860_ = v_isSharedCheck_4864_;
goto v_resetjp_4858_;
}
else
{
lean_inc(v_a_4857_);
lean_dec(v___x_4811_);
v___x_4859_ = lean_box(0);
v_isShared_4860_ = v_isSharedCheck_4864_;
goto v_resetjp_4858_;
}
v_resetjp_4858_:
{
lean_object* v___x_4862_; 
if (v_isShared_4860_ == 0)
{
v___x_4862_ = v___x_4859_;
goto v_reusejp_4861_;
}
else
{
lean_object* v_reuseFailAlloc_4863_; 
v_reuseFailAlloc_4863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4863_, 0, v_a_4857_);
v___x_4862_ = v_reuseFailAlloc_4863_;
goto v_reusejp_4861_;
}
v_reusejp_4861_:
{
return v___x_4862_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4865_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4865_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprLam(v_snd_4517_, v_a_4436_);
lean_dec(v_snd_4517_);
if (lean_obj_tag(v___x_4865_) == 0)
{
lean_object* v_a_4866_; lean_object* v___x_4868_; uint8_t v_isShared_4869_; uint8_t v_isSharedCheck_4910_; 
v_a_4866_ = lean_ctor_get(v___x_4865_, 0);
v_isSharedCheck_4910_ = !lean_is_exclusive(v___x_4865_);
if (v_isSharedCheck_4910_ == 0)
{
v___x_4868_ = v___x_4865_;
v_isShared_4869_ = v_isSharedCheck_4910_;
goto v_resetjp_4867_;
}
else
{
lean_inc(v_a_4866_);
lean_dec(v___x_4865_);
v___x_4868_ = lean_box(0);
v_isShared_4869_ = v_isSharedCheck_4910_;
goto v_resetjp_4867_;
}
v_resetjp_4867_:
{
lean_object* v_snd_4870_; lean_object* v_fst_4871_; lean_object* v___x_4873_; uint8_t v_isShared_4874_; uint8_t v_isSharedCheck_4909_; 
v_snd_4870_ = lean_ctor_get(v_a_4866_, 1);
v_fst_4871_ = lean_ctor_get(v_a_4866_, 0);
v_isSharedCheck_4909_ = !lean_is_exclusive(v_a_4866_);
if (v_isSharedCheck_4909_ == 0)
{
v___x_4873_ = v_a_4866_;
v_isShared_4874_ = v_isSharedCheck_4909_;
goto v_resetjp_4872_;
}
else
{
lean_inc(v_snd_4870_);
lean_inc(v_fst_4871_);
lean_dec(v_a_4866_);
v___x_4873_ = lean_box(0);
v_isShared_4874_ = v_isSharedCheck_4909_;
goto v_resetjp_4872_;
}
v_resetjp_4872_:
{
lean_object* v_stream_4875_; lean_object* v_nameMap_4876_; lean_object* v_levelMap_4877_; lean_object* v_exprMap_4878_; lean_object* v_recursorRuleMap_4879_; lean_object* v_constMap_4880_; lean_object* v_constOrder_4881_; lean_object* v___x_4883_; uint8_t v_isShared_4884_; uint8_t v_isSharedCheck_4908_; 
v_stream_4875_ = lean_ctor_get(v_snd_4870_, 0);
v_nameMap_4876_ = lean_ctor_get(v_snd_4870_, 1);
v_levelMap_4877_ = lean_ctor_get(v_snd_4870_, 2);
v_exprMap_4878_ = lean_ctor_get(v_snd_4870_, 3);
v_recursorRuleMap_4879_ = lean_ctor_get(v_snd_4870_, 4);
v_constMap_4880_ = lean_ctor_get(v_snd_4870_, 5);
v_constOrder_4881_ = lean_ctor_get(v_snd_4870_, 6);
v_isSharedCheck_4908_ = !lean_is_exclusive(v_snd_4870_);
if (v_isSharedCheck_4908_ == 0)
{
v___x_4883_ = v_snd_4870_;
v_isShared_4884_ = v_isSharedCheck_4908_;
goto v_resetjp_4882_;
}
else
{
lean_inc(v_constOrder_4881_);
lean_inc(v_constMap_4880_);
lean_inc(v_recursorRuleMap_4879_);
lean_inc(v_exprMap_4878_);
lean_inc(v_levelMap_4877_);
lean_inc(v_nameMap_4876_);
lean_inc(v_stream_4875_);
lean_dec(v_snd_4870_);
v___x_4883_ = lean_box(0);
v_isShared_4884_ = v_isSharedCheck_4908_;
goto v_resetjp_4882_;
}
v_resetjp_4882_:
{
uint8_t v___x_4885_; 
v___x_4885_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4878_, v_a_4518_);
if (v___x_4885_ == 0)
{
lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4889_; 
lean_del_object(v___x_4506_);
v___x_4886_ = lean_box(0);
v___x_4887_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4878_, v_a_4518_, v_fst_4871_);
if (v_isShared_4884_ == 0)
{
lean_ctor_set(v___x_4883_, 3, v___x_4887_);
v___x_4889_ = v___x_4883_;
goto v_reusejp_4888_;
}
else
{
lean_object* v_reuseFailAlloc_4896_; 
v_reuseFailAlloc_4896_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4896_, 0, v_stream_4875_);
lean_ctor_set(v_reuseFailAlloc_4896_, 1, v_nameMap_4876_);
lean_ctor_set(v_reuseFailAlloc_4896_, 2, v_levelMap_4877_);
lean_ctor_set(v_reuseFailAlloc_4896_, 3, v___x_4887_);
lean_ctor_set(v_reuseFailAlloc_4896_, 4, v_recursorRuleMap_4879_);
lean_ctor_set(v_reuseFailAlloc_4896_, 5, v_constMap_4880_);
lean_ctor_set(v_reuseFailAlloc_4896_, 6, v_constOrder_4881_);
v___x_4889_ = v_reuseFailAlloc_4896_;
goto v_reusejp_4888_;
}
v_reusejp_4888_:
{
lean_object* v___x_4891_; 
if (v_isShared_4874_ == 0)
{
lean_ctor_set(v___x_4873_, 1, v___x_4889_);
lean_ctor_set(v___x_4873_, 0, v___x_4886_);
v___x_4891_ = v___x_4873_;
goto v_reusejp_4890_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v___x_4886_);
lean_ctor_set(v_reuseFailAlloc_4895_, 1, v___x_4889_);
v___x_4891_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4890_;
}
v_reusejp_4890_:
{
lean_object* v___x_4893_; 
if (v_isShared_4869_ == 0)
{
lean_ctor_set(v___x_4868_, 0, v___x_4891_);
v___x_4893_ = v___x_4868_;
goto v_reusejp_4892_;
}
else
{
lean_object* v_reuseFailAlloc_4894_; 
v_reuseFailAlloc_4894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4894_, 0, v___x_4891_);
v___x_4893_ = v_reuseFailAlloc_4894_;
goto v_reusejp_4892_;
}
v_reusejp_4892_:
{
return v___x_4893_;
}
}
}
}
else
{
lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; lean_object* v___x_4901_; lean_object* v___x_4903_; 
lean_del_object(v___x_4883_);
lean_dec_ref(v_constOrder_4881_);
lean_dec_ref(v_constMap_4880_);
lean_dec_ref(v_recursorRuleMap_4879_);
lean_dec_ref(v_exprMap_4878_);
lean_dec_ref(v_levelMap_4877_);
lean_dec_ref(v_nameMap_4876_);
lean_dec_ref(v_stream_4875_);
lean_del_object(v___x_4873_);
lean_dec(v_fst_4871_);
v___x_4897_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4898_ = l_Nat_reprFast(v_a_4518_);
v___x_4899_ = lean_string_append(v___x_4897_, v___x_4898_);
lean_dec_ref(v___x_4898_);
v___x_4900_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4901_ = lean_string_append(v___x_4899_, v___x_4900_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4901_);
v___x_4903_ = v___x_4506_;
goto v_reusejp_4902_;
}
else
{
lean_object* v_reuseFailAlloc_4907_; 
v_reuseFailAlloc_4907_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4907_, 0, v___x_4901_);
v___x_4903_ = v_reuseFailAlloc_4907_;
goto v_reusejp_4902_;
}
v_reusejp_4902_:
{
lean_object* v___x_4905_; 
if (v_isShared_4869_ == 0)
{
lean_ctor_set_tag(v___x_4868_, 1);
lean_ctor_set(v___x_4868_, 0, v___x_4903_);
v___x_4905_ = v___x_4868_;
goto v_reusejp_4904_;
}
else
{
lean_object* v_reuseFailAlloc_4906_; 
v_reuseFailAlloc_4906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4906_, 0, v___x_4903_);
v___x_4905_ = v_reuseFailAlloc_4906_;
goto v_reusejp_4904_;
}
v_reusejp_4904_:
{
return v___x_4905_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4918_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4911_ = lean_ctor_get(v___x_4865_, 0);
v_isSharedCheck_4918_ = !lean_is_exclusive(v___x_4865_);
if (v_isSharedCheck_4918_ == 0)
{
v___x_4913_ = v___x_4865_;
v_isShared_4914_ = v_isSharedCheck_4918_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_a_4911_);
lean_dec(v___x_4865_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4918_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4916_; 
if (v_isShared_4914_ == 0)
{
v___x_4916_ = v___x_4913_;
goto v_reusejp_4915_;
}
else
{
lean_object* v_reuseFailAlloc_4917_; 
v_reuseFailAlloc_4917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4917_, 0, v_a_4911_);
v___x_4916_ = v_reuseFailAlloc_4917_;
goto v_reusejp_4915_;
}
v_reusejp_4915_:
{
return v___x_4916_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4919_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4919_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprApp(v_snd_4517_, v_a_4436_);
lean_dec(v_snd_4517_);
if (lean_obj_tag(v___x_4919_) == 0)
{
lean_object* v_a_4920_; lean_object* v___x_4922_; uint8_t v_isShared_4923_; uint8_t v_isSharedCheck_4964_; 
v_a_4920_ = lean_ctor_get(v___x_4919_, 0);
v_isSharedCheck_4964_ = !lean_is_exclusive(v___x_4919_);
if (v_isSharedCheck_4964_ == 0)
{
v___x_4922_ = v___x_4919_;
v_isShared_4923_ = v_isSharedCheck_4964_;
goto v_resetjp_4921_;
}
else
{
lean_inc(v_a_4920_);
lean_dec(v___x_4919_);
v___x_4922_ = lean_box(0);
v_isShared_4923_ = v_isSharedCheck_4964_;
goto v_resetjp_4921_;
}
v_resetjp_4921_:
{
lean_object* v_snd_4924_; lean_object* v_fst_4925_; lean_object* v___x_4927_; uint8_t v_isShared_4928_; uint8_t v_isSharedCheck_4963_; 
v_snd_4924_ = lean_ctor_get(v_a_4920_, 1);
v_fst_4925_ = lean_ctor_get(v_a_4920_, 0);
v_isSharedCheck_4963_ = !lean_is_exclusive(v_a_4920_);
if (v_isSharedCheck_4963_ == 0)
{
v___x_4927_ = v_a_4920_;
v_isShared_4928_ = v_isSharedCheck_4963_;
goto v_resetjp_4926_;
}
else
{
lean_inc(v_snd_4924_);
lean_inc(v_fst_4925_);
lean_dec(v_a_4920_);
v___x_4927_ = lean_box(0);
v_isShared_4928_ = v_isSharedCheck_4963_;
goto v_resetjp_4926_;
}
v_resetjp_4926_:
{
lean_object* v_stream_4929_; lean_object* v_nameMap_4930_; lean_object* v_levelMap_4931_; lean_object* v_exprMap_4932_; lean_object* v_recursorRuleMap_4933_; lean_object* v_constMap_4934_; lean_object* v_constOrder_4935_; lean_object* v___x_4937_; uint8_t v_isShared_4938_; uint8_t v_isSharedCheck_4962_; 
v_stream_4929_ = lean_ctor_get(v_snd_4924_, 0);
v_nameMap_4930_ = lean_ctor_get(v_snd_4924_, 1);
v_levelMap_4931_ = lean_ctor_get(v_snd_4924_, 2);
v_exprMap_4932_ = lean_ctor_get(v_snd_4924_, 3);
v_recursorRuleMap_4933_ = lean_ctor_get(v_snd_4924_, 4);
v_constMap_4934_ = lean_ctor_get(v_snd_4924_, 5);
v_constOrder_4935_ = lean_ctor_get(v_snd_4924_, 6);
v_isSharedCheck_4962_ = !lean_is_exclusive(v_snd_4924_);
if (v_isSharedCheck_4962_ == 0)
{
v___x_4937_ = v_snd_4924_;
v_isShared_4938_ = v_isSharedCheck_4962_;
goto v_resetjp_4936_;
}
else
{
lean_inc(v_constOrder_4935_);
lean_inc(v_constMap_4934_);
lean_inc(v_recursorRuleMap_4933_);
lean_inc(v_exprMap_4932_);
lean_inc(v_levelMap_4931_);
lean_inc(v_nameMap_4930_);
lean_inc(v_stream_4929_);
lean_dec(v_snd_4924_);
v___x_4937_ = lean_box(0);
v_isShared_4938_ = v_isSharedCheck_4962_;
goto v_resetjp_4936_;
}
v_resetjp_4936_:
{
uint8_t v___x_4939_; 
v___x_4939_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4932_, v_a_4518_);
if (v___x_4939_ == 0)
{
lean_object* v___x_4940_; lean_object* v___x_4941_; lean_object* v___x_4943_; 
lean_del_object(v___x_4506_);
v___x_4940_ = lean_box(0);
v___x_4941_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4932_, v_a_4518_, v_fst_4925_);
if (v_isShared_4938_ == 0)
{
lean_ctor_set(v___x_4937_, 3, v___x_4941_);
v___x_4943_ = v___x_4937_;
goto v_reusejp_4942_;
}
else
{
lean_object* v_reuseFailAlloc_4950_; 
v_reuseFailAlloc_4950_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4950_, 0, v_stream_4929_);
lean_ctor_set(v_reuseFailAlloc_4950_, 1, v_nameMap_4930_);
lean_ctor_set(v_reuseFailAlloc_4950_, 2, v_levelMap_4931_);
lean_ctor_set(v_reuseFailAlloc_4950_, 3, v___x_4941_);
lean_ctor_set(v_reuseFailAlloc_4950_, 4, v_recursorRuleMap_4933_);
lean_ctor_set(v_reuseFailAlloc_4950_, 5, v_constMap_4934_);
lean_ctor_set(v_reuseFailAlloc_4950_, 6, v_constOrder_4935_);
v___x_4943_ = v_reuseFailAlloc_4950_;
goto v_reusejp_4942_;
}
v_reusejp_4942_:
{
lean_object* v___x_4945_; 
if (v_isShared_4928_ == 0)
{
lean_ctor_set(v___x_4927_, 1, v___x_4943_);
lean_ctor_set(v___x_4927_, 0, v___x_4940_);
v___x_4945_ = v___x_4927_;
goto v_reusejp_4944_;
}
else
{
lean_object* v_reuseFailAlloc_4949_; 
v_reuseFailAlloc_4949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4949_, 0, v___x_4940_);
lean_ctor_set(v_reuseFailAlloc_4949_, 1, v___x_4943_);
v___x_4945_ = v_reuseFailAlloc_4949_;
goto v_reusejp_4944_;
}
v_reusejp_4944_:
{
lean_object* v___x_4947_; 
if (v_isShared_4923_ == 0)
{
lean_ctor_set(v___x_4922_, 0, v___x_4945_);
v___x_4947_ = v___x_4922_;
goto v_reusejp_4946_;
}
else
{
lean_object* v_reuseFailAlloc_4948_; 
v_reuseFailAlloc_4948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4948_, 0, v___x_4945_);
v___x_4947_ = v_reuseFailAlloc_4948_;
goto v_reusejp_4946_;
}
v_reusejp_4946_:
{
return v___x_4947_;
}
}
}
}
else
{
lean_object* v___x_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4957_; 
lean_del_object(v___x_4937_);
lean_dec_ref(v_constOrder_4935_);
lean_dec_ref(v_constMap_4934_);
lean_dec_ref(v_recursorRuleMap_4933_);
lean_dec_ref(v_exprMap_4932_);
lean_dec_ref(v_levelMap_4931_);
lean_dec_ref(v_nameMap_4930_);
lean_dec_ref(v_stream_4929_);
lean_del_object(v___x_4927_);
lean_dec(v_fst_4925_);
v___x_4951_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_4952_ = l_Nat_reprFast(v_a_4518_);
v___x_4953_ = lean_string_append(v___x_4951_, v___x_4952_);
lean_dec_ref(v___x_4952_);
v___x_4954_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_4955_ = lean_string_append(v___x_4953_, v___x_4954_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_4955_);
v___x_4957_ = v___x_4506_;
goto v_reusejp_4956_;
}
else
{
lean_object* v_reuseFailAlloc_4961_; 
v_reuseFailAlloc_4961_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4961_, 0, v___x_4955_);
v___x_4957_ = v_reuseFailAlloc_4961_;
goto v_reusejp_4956_;
}
v_reusejp_4956_:
{
lean_object* v___x_4959_; 
if (v_isShared_4923_ == 0)
{
lean_ctor_set_tag(v___x_4922_, 1);
lean_ctor_set(v___x_4922_, 0, v___x_4957_);
v___x_4959_ = v___x_4922_;
goto v_reusejp_4958_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v___x_4957_);
v___x_4959_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4958_;
}
v_reusejp_4958_:
{
return v___x_4959_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4965_; lean_object* v___x_4967_; uint8_t v_isShared_4968_; uint8_t v_isSharedCheck_4972_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_4965_ = lean_ctor_get(v___x_4919_, 0);
v_isSharedCheck_4972_ = !lean_is_exclusive(v___x_4919_);
if (v_isSharedCheck_4972_ == 0)
{
v___x_4967_ = v___x_4919_;
v_isShared_4968_ = v_isSharedCheck_4972_;
goto v_resetjp_4966_;
}
else
{
lean_inc(v_a_4965_);
lean_dec(v___x_4919_);
v___x_4967_ = lean_box(0);
v_isShared_4968_ = v_isSharedCheck_4972_;
goto v_resetjp_4966_;
}
v_resetjp_4966_:
{
lean_object* v___x_4970_; 
if (v_isShared_4968_ == 0)
{
v___x_4970_ = v___x_4967_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_4971_; 
v_reuseFailAlloc_4971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4971_, 0, v_a_4965_);
v___x_4970_ = v_reuseFailAlloc_4971_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
return v___x_4970_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_4973_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_4973_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprConst(v_snd_4517_, v_a_4436_);
lean_dec(v_snd_4517_);
if (lean_obj_tag(v___x_4973_) == 0)
{
lean_object* v_a_4974_; lean_object* v___x_4976_; uint8_t v_isShared_4977_; uint8_t v_isSharedCheck_5018_; 
v_a_4974_ = lean_ctor_get(v___x_4973_, 0);
v_isSharedCheck_5018_ = !lean_is_exclusive(v___x_4973_);
if (v_isSharedCheck_5018_ == 0)
{
v___x_4976_ = v___x_4973_;
v_isShared_4977_ = v_isSharedCheck_5018_;
goto v_resetjp_4975_;
}
else
{
lean_inc(v_a_4974_);
lean_dec(v___x_4973_);
v___x_4976_ = lean_box(0);
v_isShared_4977_ = v_isSharedCheck_5018_;
goto v_resetjp_4975_;
}
v_resetjp_4975_:
{
lean_object* v_snd_4978_; lean_object* v_fst_4979_; lean_object* v___x_4981_; uint8_t v_isShared_4982_; uint8_t v_isSharedCheck_5017_; 
v_snd_4978_ = lean_ctor_get(v_a_4974_, 1);
v_fst_4979_ = lean_ctor_get(v_a_4974_, 0);
v_isSharedCheck_5017_ = !lean_is_exclusive(v_a_4974_);
if (v_isSharedCheck_5017_ == 0)
{
v___x_4981_ = v_a_4974_;
v_isShared_4982_ = v_isSharedCheck_5017_;
goto v_resetjp_4980_;
}
else
{
lean_inc(v_snd_4978_);
lean_inc(v_fst_4979_);
lean_dec(v_a_4974_);
v___x_4981_ = lean_box(0);
v_isShared_4982_ = v_isSharedCheck_5017_;
goto v_resetjp_4980_;
}
v_resetjp_4980_:
{
lean_object* v_stream_4983_; lean_object* v_nameMap_4984_; lean_object* v_levelMap_4985_; lean_object* v_exprMap_4986_; lean_object* v_recursorRuleMap_4987_; lean_object* v_constMap_4988_; lean_object* v_constOrder_4989_; lean_object* v___x_4991_; uint8_t v_isShared_4992_; uint8_t v_isSharedCheck_5016_; 
v_stream_4983_ = lean_ctor_get(v_snd_4978_, 0);
v_nameMap_4984_ = lean_ctor_get(v_snd_4978_, 1);
v_levelMap_4985_ = lean_ctor_get(v_snd_4978_, 2);
v_exprMap_4986_ = lean_ctor_get(v_snd_4978_, 3);
v_recursorRuleMap_4987_ = lean_ctor_get(v_snd_4978_, 4);
v_constMap_4988_ = lean_ctor_get(v_snd_4978_, 5);
v_constOrder_4989_ = lean_ctor_get(v_snd_4978_, 6);
v_isSharedCheck_5016_ = !lean_is_exclusive(v_snd_4978_);
if (v_isSharedCheck_5016_ == 0)
{
v___x_4991_ = v_snd_4978_;
v_isShared_4992_ = v_isSharedCheck_5016_;
goto v_resetjp_4990_;
}
else
{
lean_inc(v_constOrder_4989_);
lean_inc(v_constMap_4988_);
lean_inc(v_recursorRuleMap_4987_);
lean_inc(v_exprMap_4986_);
lean_inc(v_levelMap_4985_);
lean_inc(v_nameMap_4984_);
lean_inc(v_stream_4983_);
lean_dec(v_snd_4978_);
v___x_4991_ = lean_box(0);
v_isShared_4992_ = v_isSharedCheck_5016_;
goto v_resetjp_4990_;
}
v_resetjp_4990_:
{
uint8_t v___x_4993_; 
v___x_4993_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_4986_, v_a_4518_);
if (v___x_4993_ == 0)
{
lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4997_; 
lean_del_object(v___x_4506_);
v___x_4994_ = lean_box(0);
v___x_4995_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_4986_, v_a_4518_, v_fst_4979_);
if (v_isShared_4992_ == 0)
{
lean_ctor_set(v___x_4991_, 3, v___x_4995_);
v___x_4997_ = v___x_4991_;
goto v_reusejp_4996_;
}
else
{
lean_object* v_reuseFailAlloc_5004_; 
v_reuseFailAlloc_5004_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5004_, 0, v_stream_4983_);
lean_ctor_set(v_reuseFailAlloc_5004_, 1, v_nameMap_4984_);
lean_ctor_set(v_reuseFailAlloc_5004_, 2, v_levelMap_4985_);
lean_ctor_set(v_reuseFailAlloc_5004_, 3, v___x_4995_);
lean_ctor_set(v_reuseFailAlloc_5004_, 4, v_recursorRuleMap_4987_);
lean_ctor_set(v_reuseFailAlloc_5004_, 5, v_constMap_4988_);
lean_ctor_set(v_reuseFailAlloc_5004_, 6, v_constOrder_4989_);
v___x_4997_ = v_reuseFailAlloc_5004_;
goto v_reusejp_4996_;
}
v_reusejp_4996_:
{
lean_object* v___x_4999_; 
if (v_isShared_4982_ == 0)
{
lean_ctor_set(v___x_4981_, 1, v___x_4997_);
lean_ctor_set(v___x_4981_, 0, v___x_4994_);
v___x_4999_ = v___x_4981_;
goto v_reusejp_4998_;
}
else
{
lean_object* v_reuseFailAlloc_5003_; 
v_reuseFailAlloc_5003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5003_, 0, v___x_4994_);
lean_ctor_set(v_reuseFailAlloc_5003_, 1, v___x_4997_);
v___x_4999_ = v_reuseFailAlloc_5003_;
goto v_reusejp_4998_;
}
v_reusejp_4998_:
{
lean_object* v___x_5001_; 
if (v_isShared_4977_ == 0)
{
lean_ctor_set(v___x_4976_, 0, v___x_4999_);
v___x_5001_ = v___x_4976_;
goto v_reusejp_5000_;
}
else
{
lean_object* v_reuseFailAlloc_5002_; 
v_reuseFailAlloc_5002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5002_, 0, v___x_4999_);
v___x_5001_ = v_reuseFailAlloc_5002_;
goto v_reusejp_5000_;
}
v_reusejp_5000_:
{
return v___x_5001_;
}
}
}
}
else
{
lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5011_; 
lean_del_object(v___x_4991_);
lean_dec_ref(v_constOrder_4989_);
lean_dec_ref(v_constMap_4988_);
lean_dec_ref(v_recursorRuleMap_4987_);
lean_dec_ref(v_exprMap_4986_);
lean_dec_ref(v_levelMap_4985_);
lean_dec_ref(v_nameMap_4984_);
lean_dec_ref(v_stream_4983_);
lean_del_object(v___x_4981_);
lean_dec(v_fst_4979_);
v___x_5005_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_5006_ = l_Nat_reprFast(v_a_4518_);
v___x_5007_ = lean_string_append(v___x_5005_, v___x_5006_);
lean_dec_ref(v___x_5006_);
v___x_5008_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5009_ = lean_string_append(v___x_5007_, v___x_5008_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_5009_);
v___x_5011_ = v___x_4506_;
goto v_reusejp_5010_;
}
else
{
lean_object* v_reuseFailAlloc_5015_; 
v_reuseFailAlloc_5015_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5015_, 0, v___x_5009_);
v___x_5011_ = v_reuseFailAlloc_5015_;
goto v_reusejp_5010_;
}
v_reusejp_5010_:
{
lean_object* v___x_5013_; 
if (v_isShared_4977_ == 0)
{
lean_ctor_set_tag(v___x_4976_, 1);
lean_ctor_set(v___x_4976_, 0, v___x_5011_);
v___x_5013_ = v___x_4976_;
goto v_reusejp_5012_;
}
else
{
lean_object* v_reuseFailAlloc_5014_; 
v_reuseFailAlloc_5014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5014_, 0, v___x_5011_);
v___x_5013_ = v_reuseFailAlloc_5014_;
goto v_reusejp_5012_;
}
v_reusejp_5012_:
{
return v___x_5013_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5019_; lean_object* v___x_5021_; uint8_t v_isShared_5022_; uint8_t v_isSharedCheck_5026_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_5019_ = lean_ctor_get(v___x_4973_, 0);
v_isSharedCheck_5026_ = !lean_is_exclusive(v___x_4973_);
if (v_isSharedCheck_5026_ == 0)
{
v___x_5021_ = v___x_4973_;
v_isShared_5022_ = v_isSharedCheck_5026_;
goto v_resetjp_5020_;
}
else
{
lean_inc(v_a_5019_);
lean_dec(v___x_4973_);
v___x_5021_ = lean_box(0);
v_isShared_5022_ = v_isSharedCheck_5026_;
goto v_resetjp_5020_;
}
v_resetjp_5020_:
{
lean_object* v___x_5024_; 
if (v_isShared_5022_ == 0)
{
v___x_5024_ = v___x_5021_;
goto v_reusejp_5023_;
}
else
{
lean_object* v_reuseFailAlloc_5025_; 
v_reuseFailAlloc_5025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5025_, 0, v_a_5019_);
v___x_5024_ = v_reuseFailAlloc_5025_;
goto v_reusejp_5023_;
}
v_reusejp_5023_:
{
return v___x_5024_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_5027_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5027_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprSort(v_snd_4517_, v_a_4436_);
if (lean_obj_tag(v___x_5027_) == 0)
{
lean_object* v_a_5028_; lean_object* v___x_5030_; uint8_t v_isShared_5031_; uint8_t v_isSharedCheck_5072_; 
v_a_5028_ = lean_ctor_get(v___x_5027_, 0);
v_isSharedCheck_5072_ = !lean_is_exclusive(v___x_5027_);
if (v_isSharedCheck_5072_ == 0)
{
v___x_5030_ = v___x_5027_;
v_isShared_5031_ = v_isSharedCheck_5072_;
goto v_resetjp_5029_;
}
else
{
lean_inc(v_a_5028_);
lean_dec(v___x_5027_);
v___x_5030_ = lean_box(0);
v_isShared_5031_ = v_isSharedCheck_5072_;
goto v_resetjp_5029_;
}
v_resetjp_5029_:
{
lean_object* v_snd_5032_; lean_object* v_fst_5033_; lean_object* v___x_5035_; uint8_t v_isShared_5036_; uint8_t v_isSharedCheck_5071_; 
v_snd_5032_ = lean_ctor_get(v_a_5028_, 1);
v_fst_5033_ = lean_ctor_get(v_a_5028_, 0);
v_isSharedCheck_5071_ = !lean_is_exclusive(v_a_5028_);
if (v_isSharedCheck_5071_ == 0)
{
v___x_5035_ = v_a_5028_;
v_isShared_5036_ = v_isSharedCheck_5071_;
goto v_resetjp_5034_;
}
else
{
lean_inc(v_snd_5032_);
lean_inc(v_fst_5033_);
lean_dec(v_a_5028_);
v___x_5035_ = lean_box(0);
v_isShared_5036_ = v_isSharedCheck_5071_;
goto v_resetjp_5034_;
}
v_resetjp_5034_:
{
lean_object* v_stream_5037_; lean_object* v_nameMap_5038_; lean_object* v_levelMap_5039_; lean_object* v_exprMap_5040_; lean_object* v_recursorRuleMap_5041_; lean_object* v_constMap_5042_; lean_object* v_constOrder_5043_; lean_object* v___x_5045_; uint8_t v_isShared_5046_; uint8_t v_isSharedCheck_5070_; 
v_stream_5037_ = lean_ctor_get(v_snd_5032_, 0);
v_nameMap_5038_ = lean_ctor_get(v_snd_5032_, 1);
v_levelMap_5039_ = lean_ctor_get(v_snd_5032_, 2);
v_exprMap_5040_ = lean_ctor_get(v_snd_5032_, 3);
v_recursorRuleMap_5041_ = lean_ctor_get(v_snd_5032_, 4);
v_constMap_5042_ = lean_ctor_get(v_snd_5032_, 5);
v_constOrder_5043_ = lean_ctor_get(v_snd_5032_, 6);
v_isSharedCheck_5070_ = !lean_is_exclusive(v_snd_5032_);
if (v_isSharedCheck_5070_ == 0)
{
v___x_5045_ = v_snd_5032_;
v_isShared_5046_ = v_isSharedCheck_5070_;
goto v_resetjp_5044_;
}
else
{
lean_inc(v_constOrder_5043_);
lean_inc(v_constMap_5042_);
lean_inc(v_recursorRuleMap_5041_);
lean_inc(v_exprMap_5040_);
lean_inc(v_levelMap_5039_);
lean_inc(v_nameMap_5038_);
lean_inc(v_stream_5037_);
lean_dec(v_snd_5032_);
v___x_5045_ = lean_box(0);
v_isShared_5046_ = v_isSharedCheck_5070_;
goto v_resetjp_5044_;
}
v_resetjp_5044_:
{
uint8_t v___x_5047_; 
v___x_5047_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_5040_, v_a_4518_);
if (v___x_5047_ == 0)
{
lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5051_; 
lean_del_object(v___x_4506_);
v___x_5048_ = lean_box(0);
v___x_5049_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_5040_, v_a_4518_, v_fst_5033_);
if (v_isShared_5046_ == 0)
{
lean_ctor_set(v___x_5045_, 3, v___x_5049_);
v___x_5051_ = v___x_5045_;
goto v_reusejp_5050_;
}
else
{
lean_object* v_reuseFailAlloc_5058_; 
v_reuseFailAlloc_5058_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5058_, 0, v_stream_5037_);
lean_ctor_set(v_reuseFailAlloc_5058_, 1, v_nameMap_5038_);
lean_ctor_set(v_reuseFailAlloc_5058_, 2, v_levelMap_5039_);
lean_ctor_set(v_reuseFailAlloc_5058_, 3, v___x_5049_);
lean_ctor_set(v_reuseFailAlloc_5058_, 4, v_recursorRuleMap_5041_);
lean_ctor_set(v_reuseFailAlloc_5058_, 5, v_constMap_5042_);
lean_ctor_set(v_reuseFailAlloc_5058_, 6, v_constOrder_5043_);
v___x_5051_ = v_reuseFailAlloc_5058_;
goto v_reusejp_5050_;
}
v_reusejp_5050_:
{
lean_object* v___x_5053_; 
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___x_5051_);
lean_ctor_set(v___x_5035_, 0, v___x_5048_);
v___x_5053_ = v___x_5035_;
goto v_reusejp_5052_;
}
else
{
lean_object* v_reuseFailAlloc_5057_; 
v_reuseFailAlloc_5057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5057_, 0, v___x_5048_);
lean_ctor_set(v_reuseFailAlloc_5057_, 1, v___x_5051_);
v___x_5053_ = v_reuseFailAlloc_5057_;
goto v_reusejp_5052_;
}
v_reusejp_5052_:
{
lean_object* v___x_5055_; 
if (v_isShared_5031_ == 0)
{
lean_ctor_set(v___x_5030_, 0, v___x_5053_);
v___x_5055_ = v___x_5030_;
goto v_reusejp_5054_;
}
else
{
lean_object* v_reuseFailAlloc_5056_; 
v_reuseFailAlloc_5056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5056_, 0, v___x_5053_);
v___x_5055_ = v_reuseFailAlloc_5056_;
goto v_reusejp_5054_;
}
v_reusejp_5054_:
{
return v___x_5055_;
}
}
}
}
else
{
lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___x_5065_; 
lean_del_object(v___x_5045_);
lean_dec_ref(v_constOrder_5043_);
lean_dec_ref(v_constMap_5042_);
lean_dec_ref(v_recursorRuleMap_5041_);
lean_dec_ref(v_exprMap_5040_);
lean_dec_ref(v_levelMap_5039_);
lean_dec_ref(v_nameMap_5038_);
lean_dec_ref(v_stream_5037_);
lean_del_object(v___x_5035_);
lean_dec(v_fst_5033_);
v___x_5059_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_5060_ = l_Nat_reprFast(v_a_4518_);
v___x_5061_ = lean_string_append(v___x_5059_, v___x_5060_);
lean_dec_ref(v___x_5060_);
v___x_5062_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5063_ = lean_string_append(v___x_5061_, v___x_5062_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_5063_);
v___x_5065_ = v___x_4506_;
goto v_reusejp_5064_;
}
else
{
lean_object* v_reuseFailAlloc_5069_; 
v_reuseFailAlloc_5069_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5069_, 0, v___x_5063_);
v___x_5065_ = v_reuseFailAlloc_5069_;
goto v_reusejp_5064_;
}
v_reusejp_5064_:
{
lean_object* v___x_5067_; 
if (v_isShared_5031_ == 0)
{
lean_ctor_set_tag(v___x_5030_, 1);
lean_ctor_set(v___x_5030_, 0, v___x_5065_);
v___x_5067_ = v___x_5030_;
goto v_reusejp_5066_;
}
else
{
lean_object* v_reuseFailAlloc_5068_; 
v_reuseFailAlloc_5068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5068_, 0, v___x_5065_);
v___x_5067_ = v_reuseFailAlloc_5068_;
goto v_reusejp_5066_;
}
v_reusejp_5066_:
{
return v___x_5067_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5073_; lean_object* v___x_5075_; uint8_t v_isShared_5076_; uint8_t v_isSharedCheck_5080_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_5073_ = lean_ctor_get(v___x_5027_, 0);
v_isSharedCheck_5080_ = !lean_is_exclusive(v___x_5027_);
if (v_isSharedCheck_5080_ == 0)
{
v___x_5075_ = v___x_5027_;
v_isShared_5076_ = v_isSharedCheck_5080_;
goto v_resetjp_5074_;
}
else
{
lean_inc(v_a_5073_);
lean_dec(v___x_5027_);
v___x_5075_ = lean_box(0);
v_isShared_5076_ = v_isSharedCheck_5080_;
goto v_resetjp_5074_;
}
v_resetjp_5074_:
{
lean_object* v___x_5078_; 
if (v_isShared_5076_ == 0)
{
v___x_5078_ = v___x_5075_;
goto v_reusejp_5077_;
}
else
{
lean_object* v_reuseFailAlloc_5079_; 
v_reuseFailAlloc_5079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5079_, 0, v_a_5073_);
v___x_5078_ = v_reuseFailAlloc_5079_;
goto v_reusejp_5077_;
}
v_reusejp_5077_:
{
return v___x_5078_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_4516_);
if (lean_obj_tag(v_tail_4515_) == 0)
{
lean_object* v___x_5081_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5081_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseExprBVar(v_snd_4517_, v_a_4436_);
if (lean_obj_tag(v___x_5081_) == 0)
{
lean_object* v_a_5082_; lean_object* v___x_5084_; uint8_t v_isShared_5085_; uint8_t v_isSharedCheck_5126_; 
v_a_5082_ = lean_ctor_get(v___x_5081_, 0);
v_isSharedCheck_5126_ = !lean_is_exclusive(v___x_5081_);
if (v_isSharedCheck_5126_ == 0)
{
v___x_5084_ = v___x_5081_;
v_isShared_5085_ = v_isSharedCheck_5126_;
goto v_resetjp_5083_;
}
else
{
lean_inc(v_a_5082_);
lean_dec(v___x_5081_);
v___x_5084_ = lean_box(0);
v_isShared_5085_ = v_isSharedCheck_5126_;
goto v_resetjp_5083_;
}
v_resetjp_5083_:
{
lean_object* v_snd_5086_; lean_object* v_fst_5087_; lean_object* v___x_5089_; uint8_t v_isShared_5090_; uint8_t v_isSharedCheck_5125_; 
v_snd_5086_ = lean_ctor_get(v_a_5082_, 1);
v_fst_5087_ = lean_ctor_get(v_a_5082_, 0);
v_isSharedCheck_5125_ = !lean_is_exclusive(v_a_5082_);
if (v_isSharedCheck_5125_ == 0)
{
v___x_5089_ = v_a_5082_;
v_isShared_5090_ = v_isSharedCheck_5125_;
goto v_resetjp_5088_;
}
else
{
lean_inc(v_snd_5086_);
lean_inc(v_fst_5087_);
lean_dec(v_a_5082_);
v___x_5089_ = lean_box(0);
v_isShared_5090_ = v_isSharedCheck_5125_;
goto v_resetjp_5088_;
}
v_resetjp_5088_:
{
lean_object* v_stream_5091_; lean_object* v_nameMap_5092_; lean_object* v_levelMap_5093_; lean_object* v_exprMap_5094_; lean_object* v_recursorRuleMap_5095_; lean_object* v_constMap_5096_; lean_object* v_constOrder_5097_; lean_object* v___x_5099_; uint8_t v_isShared_5100_; uint8_t v_isSharedCheck_5124_; 
v_stream_5091_ = lean_ctor_get(v_snd_5086_, 0);
v_nameMap_5092_ = lean_ctor_get(v_snd_5086_, 1);
v_levelMap_5093_ = lean_ctor_get(v_snd_5086_, 2);
v_exprMap_5094_ = lean_ctor_get(v_snd_5086_, 3);
v_recursorRuleMap_5095_ = lean_ctor_get(v_snd_5086_, 4);
v_constMap_5096_ = lean_ctor_get(v_snd_5086_, 5);
v_constOrder_5097_ = lean_ctor_get(v_snd_5086_, 6);
v_isSharedCheck_5124_ = !lean_is_exclusive(v_snd_5086_);
if (v_isSharedCheck_5124_ == 0)
{
v___x_5099_ = v_snd_5086_;
v_isShared_5100_ = v_isSharedCheck_5124_;
goto v_resetjp_5098_;
}
else
{
lean_inc(v_constOrder_5097_);
lean_inc(v_constMap_5096_);
lean_inc(v_recursorRuleMap_5095_);
lean_inc(v_exprMap_5094_);
lean_inc(v_levelMap_5093_);
lean_inc(v_nameMap_5092_);
lean_inc(v_stream_5091_);
lean_dec(v_snd_5086_);
v___x_5099_ = lean_box(0);
v_isShared_5100_ = v_isSharedCheck_5124_;
goto v_resetjp_5098_;
}
v_resetjp_5098_:
{
uint8_t v___x_5101_; 
v___x_5101_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_exprMap_5094_, v_a_4518_);
if (v___x_5101_ == 0)
{
lean_object* v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5105_; 
lean_del_object(v___x_4506_);
v___x_5102_ = lean_box(0);
v___x_5103_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_exprMap_5094_, v_a_4518_, v_fst_5087_);
if (v_isShared_5100_ == 0)
{
lean_ctor_set(v___x_5099_, 3, v___x_5103_);
v___x_5105_ = v___x_5099_;
goto v_reusejp_5104_;
}
else
{
lean_object* v_reuseFailAlloc_5112_; 
v_reuseFailAlloc_5112_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5112_, 0, v_stream_5091_);
lean_ctor_set(v_reuseFailAlloc_5112_, 1, v_nameMap_5092_);
lean_ctor_set(v_reuseFailAlloc_5112_, 2, v_levelMap_5093_);
lean_ctor_set(v_reuseFailAlloc_5112_, 3, v___x_5103_);
lean_ctor_set(v_reuseFailAlloc_5112_, 4, v_recursorRuleMap_5095_);
lean_ctor_set(v_reuseFailAlloc_5112_, 5, v_constMap_5096_);
lean_ctor_set(v_reuseFailAlloc_5112_, 6, v_constOrder_5097_);
v___x_5105_ = v_reuseFailAlloc_5112_;
goto v_reusejp_5104_;
}
v_reusejp_5104_:
{
lean_object* v___x_5107_; 
if (v_isShared_5090_ == 0)
{
lean_ctor_set(v___x_5089_, 1, v___x_5105_);
lean_ctor_set(v___x_5089_, 0, v___x_5102_);
v___x_5107_ = v___x_5089_;
goto v_reusejp_5106_;
}
else
{
lean_object* v_reuseFailAlloc_5111_; 
v_reuseFailAlloc_5111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5111_, 0, v___x_5102_);
lean_ctor_set(v_reuseFailAlloc_5111_, 1, v___x_5105_);
v___x_5107_ = v_reuseFailAlloc_5111_;
goto v_reusejp_5106_;
}
v_reusejp_5106_:
{
lean_object* v___x_5109_; 
if (v_isShared_5085_ == 0)
{
lean_ctor_set(v___x_5084_, 0, v___x_5107_);
v___x_5109_ = v___x_5084_;
goto v_reusejp_5108_;
}
else
{
lean_object* v_reuseFailAlloc_5110_; 
v_reuseFailAlloc_5110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5110_, 0, v___x_5107_);
v___x_5109_ = v_reuseFailAlloc_5110_;
goto v_reusejp_5108_;
}
v_reusejp_5108_:
{
return v___x_5109_;
}
}
}
}
else
{
lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; lean_object* v___x_5119_; 
lean_del_object(v___x_5099_);
lean_dec_ref(v_constOrder_5097_);
lean_dec_ref(v_constMap_5096_);
lean_dec_ref(v_recursorRuleMap_5095_);
lean_dec_ref(v_exprMap_5094_);
lean_dec_ref(v_levelMap_5093_);
lean_dec_ref(v_nameMap_5092_);
lean_dec_ref(v_stream_5091_);
lean_del_object(v___x_5089_);
lean_dec(v_fst_5087_);
v___x_5113_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addExpr___closed__0));
v___x_5114_ = l_Nat_reprFast(v_a_4518_);
v___x_5115_ = lean_string_append(v___x_5113_, v___x_5114_);
lean_dec_ref(v___x_5114_);
v___x_5116_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5117_ = lean_string_append(v___x_5115_, v___x_5116_);
if (v_isShared_4507_ == 0)
{
lean_ctor_set_tag(v___x_4506_, 18);
lean_ctor_set(v___x_4506_, 0, v___x_5117_);
v___x_5119_ = v___x_4506_;
goto v_reusejp_5118_;
}
else
{
lean_object* v_reuseFailAlloc_5123_; 
v_reuseFailAlloc_5123_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5123_, 0, v___x_5117_);
v___x_5119_ = v_reuseFailAlloc_5123_;
goto v_reusejp_5118_;
}
v_reusejp_5118_:
{
lean_object* v___x_5121_; 
if (v_isShared_5085_ == 0)
{
lean_ctor_set_tag(v___x_5084_, 1);
lean_ctor_set(v___x_5084_, 0, v___x_5119_);
v___x_5121_ = v___x_5084_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v___x_5119_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
return v___x_5121_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5127_; lean_object* v___x_5129_; uint8_t v_isShared_5130_; uint8_t v_isSharedCheck_5134_; 
lean_dec(v_a_4518_);
lean_del_object(v___x_4506_);
v_a_5127_ = lean_ctor_get(v___x_5081_, 0);
v_isSharedCheck_5134_ = !lean_is_exclusive(v___x_5081_);
if (v_isSharedCheck_5134_ == 0)
{
v___x_5129_ = v___x_5081_;
v_isShared_5130_ = v_isSharedCheck_5134_;
goto v_resetjp_5128_;
}
else
{
lean_inc(v_a_5127_);
lean_dec(v___x_5081_);
v___x_5129_ = lean_box(0);
v_isShared_5130_ = v_isSharedCheck_5134_;
goto v_resetjp_5128_;
}
v_resetjp_5128_:
{
lean_object* v___x_5132_; 
if (v_isShared_5130_ == 0)
{
v___x_5132_ = v___x_5129_;
goto v_reusejp_5131_;
}
else
{
lean_object* v_reuseFailAlloc_5133_; 
v_reuseFailAlloc_5133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5133_, 0, v_a_5127_);
v___x_5132_ = v_reuseFailAlloc_5133_;
goto v_reusejp_5131_;
}
v_reusejp_5131_:
{
return v___x_5132_;
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec(v_snd_4517_);
lean_dec(v_tail_4515_);
lean_del_object(v___x_4506_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_mantissa_4508_);
lean_del_object(v___x_4506_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_exponent_4509_);
lean_dec(v_mantissa_4508_);
lean_del_object(v___x_4506_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 2)
{
lean_object* v_n_5136_; lean_object* v___x_5138_; uint8_t v_isShared_5139_; uint8_t v_isSharedCheck_5375_; 
v_n_5136_ = lean_ctor_get(v_snd_4472_, 0);
v_isSharedCheck_5375_ = !lean_is_exclusive(v_snd_4472_);
if (v_isSharedCheck_5375_ == 0)
{
v___x_5138_ = v_snd_4472_;
v_isShared_5139_ = v_isSharedCheck_5375_;
goto v_resetjp_5137_;
}
else
{
lean_inc(v_n_5136_);
lean_dec(v_snd_4472_);
v___x_5138_ = lean_box(0);
v_isShared_5139_ = v_isSharedCheck_5375_;
goto v_resetjp_5137_;
}
v_resetjp_5137_:
{
lean_object* v_mantissa_5140_; lean_object* v_exponent_5141_; lean_object* v_natZero_5142_; lean_object* v_intZero_5143_; uint8_t v_isNeg_5144_; 
v_mantissa_5140_ = lean_ctor_get(v_n_5136_, 0);
lean_inc(v_mantissa_5140_);
v_exponent_5141_ = lean_ctor_get(v_n_5136_, 1);
lean_inc(v_exponent_5141_);
lean_dec_ref(v_n_5136_);
v_natZero_5142_ = lean_unsigned_to_nat(0u);
v_intZero_5143_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_5144_ = lean_int_dec_lt(v_mantissa_5140_, v_intZero_5143_);
if (v_isNeg_5144_ == 0)
{
uint8_t v___x_5145_; 
v___x_5145_ = lean_nat_dec_eq(v_exponent_5141_, v_natZero_5142_);
lean_dec(v_exponent_5141_);
if (v___x_5145_ == 0)
{
lean_dec(v_mantissa_5140_);
lean_del_object(v___x_5138_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
else
{
if (lean_obj_tag(v_tail_4473_) == 1)
{
lean_object* v_head_5146_; lean_object* v_tail_5147_; lean_object* v_fst_5148_; lean_object* v_snd_5149_; lean_object* v_a_5150_; lean_object* v___x_5151_; uint8_t v___x_5152_; 
v_head_5146_ = lean_ctor_get(v_tail_4473_, 0);
lean_inc(v_head_5146_);
v_tail_5147_ = lean_ctor_get(v_tail_4473_, 1);
lean_inc(v_tail_5147_);
lean_dec_ref_known(v_tail_4473_, 2);
v_fst_5148_ = lean_ctor_get(v_head_5146_, 0);
lean_inc(v_fst_5148_);
v_snd_5149_ = lean_ctor_get(v_head_5146_, 1);
lean_inc(v_snd_5149_);
lean_dec(v_head_5146_);
v_a_5150_ = lean_nat_abs(v_mantissa_5140_);
lean_dec(v_mantissa_5140_);
v___x_5151_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__20));
v___x_5152_ = lean_string_dec_eq(v_fst_5148_, v___x_5151_);
if (v___x_5152_ == 0)
{
lean_object* v___x_5153_; uint8_t v___x_5154_; 
v___x_5153_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__21));
v___x_5154_ = lean_string_dec_eq(v_fst_5148_, v___x_5153_);
if (v___x_5154_ == 0)
{
lean_object* v___x_5155_; uint8_t v___x_5156_; 
v___x_5155_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__22));
v___x_5156_ = lean_string_dec_eq(v_fst_5148_, v___x_5155_);
if (v___x_5156_ == 0)
{
lean_object* v___x_5157_; uint8_t v___x_5158_; 
v___x_5157_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__23));
v___x_5158_ = lean_string_dec_eq(v_fst_5148_, v___x_5157_);
lean_dec(v_fst_5148_);
if (v___x_5158_ == 0)
{
lean_dec(v_a_5150_);
lean_dec(v_snd_5149_);
lean_dec(v_tail_5147_);
lean_del_object(v___x_5138_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
else
{
if (lean_obj_tag(v_tail_5147_) == 0)
{
lean_object* v___x_5159_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5159_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelParam(v_snd_5149_, v_a_4436_);
if (lean_obj_tag(v___x_5159_) == 0)
{
lean_object* v_a_5160_; lean_object* v___x_5162_; uint8_t v_isShared_5163_; uint8_t v_isSharedCheck_5204_; 
v_a_5160_ = lean_ctor_get(v___x_5159_, 0);
v_isSharedCheck_5204_ = !lean_is_exclusive(v___x_5159_);
if (v_isSharedCheck_5204_ == 0)
{
v___x_5162_ = v___x_5159_;
v_isShared_5163_ = v_isSharedCheck_5204_;
goto v_resetjp_5161_;
}
else
{
lean_inc(v_a_5160_);
lean_dec(v___x_5159_);
v___x_5162_ = lean_box(0);
v_isShared_5163_ = v_isSharedCheck_5204_;
goto v_resetjp_5161_;
}
v_resetjp_5161_:
{
lean_object* v_snd_5164_; lean_object* v_fst_5165_; lean_object* v___x_5167_; uint8_t v_isShared_5168_; uint8_t v_isSharedCheck_5203_; 
v_snd_5164_ = lean_ctor_get(v_a_5160_, 1);
v_fst_5165_ = lean_ctor_get(v_a_5160_, 0);
v_isSharedCheck_5203_ = !lean_is_exclusive(v_a_5160_);
if (v_isSharedCheck_5203_ == 0)
{
v___x_5167_ = v_a_5160_;
v_isShared_5168_ = v_isSharedCheck_5203_;
goto v_resetjp_5166_;
}
else
{
lean_inc(v_snd_5164_);
lean_inc(v_fst_5165_);
lean_dec(v_a_5160_);
v___x_5167_ = lean_box(0);
v_isShared_5168_ = v_isSharedCheck_5203_;
goto v_resetjp_5166_;
}
v_resetjp_5166_:
{
lean_object* v_stream_5169_; lean_object* v_nameMap_5170_; lean_object* v_levelMap_5171_; lean_object* v_exprMap_5172_; lean_object* v_recursorRuleMap_5173_; lean_object* v_constMap_5174_; lean_object* v_constOrder_5175_; lean_object* v___x_5177_; uint8_t v_isShared_5178_; uint8_t v_isSharedCheck_5202_; 
v_stream_5169_ = lean_ctor_get(v_snd_5164_, 0);
v_nameMap_5170_ = lean_ctor_get(v_snd_5164_, 1);
v_levelMap_5171_ = lean_ctor_get(v_snd_5164_, 2);
v_exprMap_5172_ = lean_ctor_get(v_snd_5164_, 3);
v_recursorRuleMap_5173_ = lean_ctor_get(v_snd_5164_, 4);
v_constMap_5174_ = lean_ctor_get(v_snd_5164_, 5);
v_constOrder_5175_ = lean_ctor_get(v_snd_5164_, 6);
v_isSharedCheck_5202_ = !lean_is_exclusive(v_snd_5164_);
if (v_isSharedCheck_5202_ == 0)
{
v___x_5177_ = v_snd_5164_;
v_isShared_5178_ = v_isSharedCheck_5202_;
goto v_resetjp_5176_;
}
else
{
lean_inc(v_constOrder_5175_);
lean_inc(v_constMap_5174_);
lean_inc(v_recursorRuleMap_5173_);
lean_inc(v_exprMap_5172_);
lean_inc(v_levelMap_5171_);
lean_inc(v_nameMap_5170_);
lean_inc(v_stream_5169_);
lean_dec(v_snd_5164_);
v___x_5177_ = lean_box(0);
v_isShared_5178_ = v_isSharedCheck_5202_;
goto v_resetjp_5176_;
}
v_resetjp_5176_:
{
uint8_t v___x_5179_; 
v___x_5179_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_levelMap_5171_, v_a_5150_);
if (v___x_5179_ == 0)
{
lean_object* v___x_5180_; lean_object* v___x_5181_; lean_object* v___x_5183_; 
lean_del_object(v___x_5138_);
v___x_5180_ = lean_box(0);
v___x_5181_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_levelMap_5171_, v_a_5150_, v_fst_5165_);
if (v_isShared_5178_ == 0)
{
lean_ctor_set(v___x_5177_, 2, v___x_5181_);
v___x_5183_ = v___x_5177_;
goto v_reusejp_5182_;
}
else
{
lean_object* v_reuseFailAlloc_5190_; 
v_reuseFailAlloc_5190_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5190_, 0, v_stream_5169_);
lean_ctor_set(v_reuseFailAlloc_5190_, 1, v_nameMap_5170_);
lean_ctor_set(v_reuseFailAlloc_5190_, 2, v___x_5181_);
lean_ctor_set(v_reuseFailAlloc_5190_, 3, v_exprMap_5172_);
lean_ctor_set(v_reuseFailAlloc_5190_, 4, v_recursorRuleMap_5173_);
lean_ctor_set(v_reuseFailAlloc_5190_, 5, v_constMap_5174_);
lean_ctor_set(v_reuseFailAlloc_5190_, 6, v_constOrder_5175_);
v___x_5183_ = v_reuseFailAlloc_5190_;
goto v_reusejp_5182_;
}
v_reusejp_5182_:
{
lean_object* v___x_5185_; 
if (v_isShared_5168_ == 0)
{
lean_ctor_set(v___x_5167_, 1, v___x_5183_);
lean_ctor_set(v___x_5167_, 0, v___x_5180_);
v___x_5185_ = v___x_5167_;
goto v_reusejp_5184_;
}
else
{
lean_object* v_reuseFailAlloc_5189_; 
v_reuseFailAlloc_5189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5189_, 0, v___x_5180_);
lean_ctor_set(v_reuseFailAlloc_5189_, 1, v___x_5183_);
v___x_5185_ = v_reuseFailAlloc_5189_;
goto v_reusejp_5184_;
}
v_reusejp_5184_:
{
lean_object* v___x_5187_; 
if (v_isShared_5163_ == 0)
{
lean_ctor_set(v___x_5162_, 0, v___x_5185_);
v___x_5187_ = v___x_5162_;
goto v_reusejp_5186_;
}
else
{
lean_object* v_reuseFailAlloc_5188_; 
v_reuseFailAlloc_5188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5188_, 0, v___x_5185_);
v___x_5187_ = v_reuseFailAlloc_5188_;
goto v_reusejp_5186_;
}
v_reusejp_5186_:
{
return v___x_5187_;
}
}
}
}
else
{
lean_object* v___x_5191_; lean_object* v___x_5192_; lean_object* v___x_5193_; lean_object* v___x_5194_; lean_object* v___x_5195_; lean_object* v___x_5197_; 
lean_del_object(v___x_5177_);
lean_dec_ref(v_constOrder_5175_);
lean_dec_ref(v_constMap_5174_);
lean_dec_ref(v_recursorRuleMap_5173_);
lean_dec_ref(v_exprMap_5172_);
lean_dec_ref(v_levelMap_5171_);
lean_dec_ref(v_nameMap_5170_);
lean_dec_ref(v_stream_5169_);
lean_del_object(v___x_5167_);
lean_dec(v_fst_5165_);
v___x_5191_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_5192_ = l_Nat_reprFast(v_a_5150_);
v___x_5193_ = lean_string_append(v___x_5191_, v___x_5192_);
lean_dec_ref(v___x_5192_);
v___x_5194_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5195_ = lean_string_append(v___x_5193_, v___x_5194_);
if (v_isShared_5139_ == 0)
{
lean_ctor_set_tag(v___x_5138_, 18);
lean_ctor_set(v___x_5138_, 0, v___x_5195_);
v___x_5197_ = v___x_5138_;
goto v_reusejp_5196_;
}
else
{
lean_object* v_reuseFailAlloc_5201_; 
v_reuseFailAlloc_5201_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5201_, 0, v___x_5195_);
v___x_5197_ = v_reuseFailAlloc_5201_;
goto v_reusejp_5196_;
}
v_reusejp_5196_:
{
lean_object* v___x_5199_; 
if (v_isShared_5163_ == 0)
{
lean_ctor_set_tag(v___x_5162_, 1);
lean_ctor_set(v___x_5162_, 0, v___x_5197_);
v___x_5199_ = v___x_5162_;
goto v_reusejp_5198_;
}
else
{
lean_object* v_reuseFailAlloc_5200_; 
v_reuseFailAlloc_5200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5200_, 0, v___x_5197_);
v___x_5199_ = v_reuseFailAlloc_5200_;
goto v_reusejp_5198_;
}
v_reusejp_5198_:
{
return v___x_5199_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5205_; lean_object* v___x_5207_; uint8_t v_isShared_5208_; uint8_t v_isSharedCheck_5212_; 
lean_dec(v_a_5150_);
lean_del_object(v___x_5138_);
v_a_5205_ = lean_ctor_get(v___x_5159_, 0);
v_isSharedCheck_5212_ = !lean_is_exclusive(v___x_5159_);
if (v_isSharedCheck_5212_ == 0)
{
v___x_5207_ = v___x_5159_;
v_isShared_5208_ = v_isSharedCheck_5212_;
goto v_resetjp_5206_;
}
else
{
lean_inc(v_a_5205_);
lean_dec(v___x_5159_);
v___x_5207_ = lean_box(0);
v_isShared_5208_ = v_isSharedCheck_5212_;
goto v_resetjp_5206_;
}
v_resetjp_5206_:
{
lean_object* v___x_5210_; 
if (v_isShared_5208_ == 0)
{
v___x_5210_ = v___x_5207_;
goto v_reusejp_5209_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v_a_5205_);
v___x_5210_ = v_reuseFailAlloc_5211_;
goto v_reusejp_5209_;
}
v_reusejp_5209_:
{
return v___x_5210_;
}
}
}
}
else
{
lean_dec(v_a_5150_);
lean_dec(v_snd_5149_);
lean_dec(v_tail_5147_);
lean_del_object(v___x_5138_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_5148_);
if (lean_obj_tag(v_tail_5147_) == 0)
{
lean_object* v___x_5213_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5213_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelImax(v_snd_5149_, v_a_4436_);
lean_dec(v_snd_5149_);
if (lean_obj_tag(v___x_5213_) == 0)
{
lean_object* v_a_5214_; lean_object* v___x_5216_; uint8_t v_isShared_5217_; uint8_t v_isSharedCheck_5258_; 
v_a_5214_ = lean_ctor_get(v___x_5213_, 0);
v_isSharedCheck_5258_ = !lean_is_exclusive(v___x_5213_);
if (v_isSharedCheck_5258_ == 0)
{
v___x_5216_ = v___x_5213_;
v_isShared_5217_ = v_isSharedCheck_5258_;
goto v_resetjp_5215_;
}
else
{
lean_inc(v_a_5214_);
lean_dec(v___x_5213_);
v___x_5216_ = lean_box(0);
v_isShared_5217_ = v_isSharedCheck_5258_;
goto v_resetjp_5215_;
}
v_resetjp_5215_:
{
lean_object* v_snd_5218_; lean_object* v_fst_5219_; lean_object* v___x_5221_; uint8_t v_isShared_5222_; uint8_t v_isSharedCheck_5257_; 
v_snd_5218_ = lean_ctor_get(v_a_5214_, 1);
v_fst_5219_ = lean_ctor_get(v_a_5214_, 0);
v_isSharedCheck_5257_ = !lean_is_exclusive(v_a_5214_);
if (v_isSharedCheck_5257_ == 0)
{
v___x_5221_ = v_a_5214_;
v_isShared_5222_ = v_isSharedCheck_5257_;
goto v_resetjp_5220_;
}
else
{
lean_inc(v_snd_5218_);
lean_inc(v_fst_5219_);
lean_dec(v_a_5214_);
v___x_5221_ = lean_box(0);
v_isShared_5222_ = v_isSharedCheck_5257_;
goto v_resetjp_5220_;
}
v_resetjp_5220_:
{
lean_object* v_stream_5223_; lean_object* v_nameMap_5224_; lean_object* v_levelMap_5225_; lean_object* v_exprMap_5226_; lean_object* v_recursorRuleMap_5227_; lean_object* v_constMap_5228_; lean_object* v_constOrder_5229_; lean_object* v___x_5231_; uint8_t v_isShared_5232_; uint8_t v_isSharedCheck_5256_; 
v_stream_5223_ = lean_ctor_get(v_snd_5218_, 0);
v_nameMap_5224_ = lean_ctor_get(v_snd_5218_, 1);
v_levelMap_5225_ = lean_ctor_get(v_snd_5218_, 2);
v_exprMap_5226_ = lean_ctor_get(v_snd_5218_, 3);
v_recursorRuleMap_5227_ = lean_ctor_get(v_snd_5218_, 4);
v_constMap_5228_ = lean_ctor_get(v_snd_5218_, 5);
v_constOrder_5229_ = lean_ctor_get(v_snd_5218_, 6);
v_isSharedCheck_5256_ = !lean_is_exclusive(v_snd_5218_);
if (v_isSharedCheck_5256_ == 0)
{
v___x_5231_ = v_snd_5218_;
v_isShared_5232_ = v_isSharedCheck_5256_;
goto v_resetjp_5230_;
}
else
{
lean_inc(v_constOrder_5229_);
lean_inc(v_constMap_5228_);
lean_inc(v_recursorRuleMap_5227_);
lean_inc(v_exprMap_5226_);
lean_inc(v_levelMap_5225_);
lean_inc(v_nameMap_5224_);
lean_inc(v_stream_5223_);
lean_dec(v_snd_5218_);
v___x_5231_ = lean_box(0);
v_isShared_5232_ = v_isSharedCheck_5256_;
goto v_resetjp_5230_;
}
v_resetjp_5230_:
{
uint8_t v___x_5233_; 
v___x_5233_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_levelMap_5225_, v_a_5150_);
if (v___x_5233_ == 0)
{
lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5237_; 
lean_del_object(v___x_5138_);
v___x_5234_ = lean_box(0);
v___x_5235_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_levelMap_5225_, v_a_5150_, v_fst_5219_);
if (v_isShared_5232_ == 0)
{
lean_ctor_set(v___x_5231_, 2, v___x_5235_);
v___x_5237_ = v___x_5231_;
goto v_reusejp_5236_;
}
else
{
lean_object* v_reuseFailAlloc_5244_; 
v_reuseFailAlloc_5244_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5244_, 0, v_stream_5223_);
lean_ctor_set(v_reuseFailAlloc_5244_, 1, v_nameMap_5224_);
lean_ctor_set(v_reuseFailAlloc_5244_, 2, v___x_5235_);
lean_ctor_set(v_reuseFailAlloc_5244_, 3, v_exprMap_5226_);
lean_ctor_set(v_reuseFailAlloc_5244_, 4, v_recursorRuleMap_5227_);
lean_ctor_set(v_reuseFailAlloc_5244_, 5, v_constMap_5228_);
lean_ctor_set(v_reuseFailAlloc_5244_, 6, v_constOrder_5229_);
v___x_5237_ = v_reuseFailAlloc_5244_;
goto v_reusejp_5236_;
}
v_reusejp_5236_:
{
lean_object* v___x_5239_; 
if (v_isShared_5222_ == 0)
{
lean_ctor_set(v___x_5221_, 1, v___x_5237_);
lean_ctor_set(v___x_5221_, 0, v___x_5234_);
v___x_5239_ = v___x_5221_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5243_; 
v_reuseFailAlloc_5243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5243_, 0, v___x_5234_);
lean_ctor_set(v_reuseFailAlloc_5243_, 1, v___x_5237_);
v___x_5239_ = v_reuseFailAlloc_5243_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
lean_object* v___x_5241_; 
if (v_isShared_5217_ == 0)
{
lean_ctor_set(v___x_5216_, 0, v___x_5239_);
v___x_5241_ = v___x_5216_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5242_; 
v_reuseFailAlloc_5242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5242_, 0, v___x_5239_);
v___x_5241_ = v_reuseFailAlloc_5242_;
goto v_reusejp_5240_;
}
v_reusejp_5240_:
{
return v___x_5241_;
}
}
}
}
else
{
lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5248_; lean_object* v___x_5249_; lean_object* v___x_5251_; 
lean_del_object(v___x_5231_);
lean_dec_ref(v_constOrder_5229_);
lean_dec_ref(v_constMap_5228_);
lean_dec_ref(v_recursorRuleMap_5227_);
lean_dec_ref(v_exprMap_5226_);
lean_dec_ref(v_levelMap_5225_);
lean_dec_ref(v_nameMap_5224_);
lean_dec_ref(v_stream_5223_);
lean_del_object(v___x_5221_);
lean_dec(v_fst_5219_);
v___x_5245_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_5246_ = l_Nat_reprFast(v_a_5150_);
v___x_5247_ = lean_string_append(v___x_5245_, v___x_5246_);
lean_dec_ref(v___x_5246_);
v___x_5248_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5249_ = lean_string_append(v___x_5247_, v___x_5248_);
if (v_isShared_5139_ == 0)
{
lean_ctor_set_tag(v___x_5138_, 18);
lean_ctor_set(v___x_5138_, 0, v___x_5249_);
v___x_5251_ = v___x_5138_;
goto v_reusejp_5250_;
}
else
{
lean_object* v_reuseFailAlloc_5255_; 
v_reuseFailAlloc_5255_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5255_, 0, v___x_5249_);
v___x_5251_ = v_reuseFailAlloc_5255_;
goto v_reusejp_5250_;
}
v_reusejp_5250_:
{
lean_object* v___x_5253_; 
if (v_isShared_5217_ == 0)
{
lean_ctor_set_tag(v___x_5216_, 1);
lean_ctor_set(v___x_5216_, 0, v___x_5251_);
v___x_5253_ = v___x_5216_;
goto v_reusejp_5252_;
}
else
{
lean_object* v_reuseFailAlloc_5254_; 
v_reuseFailAlloc_5254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5254_, 0, v___x_5251_);
v___x_5253_ = v_reuseFailAlloc_5254_;
goto v_reusejp_5252_;
}
v_reusejp_5252_:
{
return v___x_5253_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5259_; lean_object* v___x_5261_; uint8_t v_isShared_5262_; uint8_t v_isSharedCheck_5266_; 
lean_dec(v_a_5150_);
lean_del_object(v___x_5138_);
v_a_5259_ = lean_ctor_get(v___x_5213_, 0);
v_isSharedCheck_5266_ = !lean_is_exclusive(v___x_5213_);
if (v_isSharedCheck_5266_ == 0)
{
v___x_5261_ = v___x_5213_;
v_isShared_5262_ = v_isSharedCheck_5266_;
goto v_resetjp_5260_;
}
else
{
lean_inc(v_a_5259_);
lean_dec(v___x_5213_);
v___x_5261_ = lean_box(0);
v_isShared_5262_ = v_isSharedCheck_5266_;
goto v_resetjp_5260_;
}
v_resetjp_5260_:
{
lean_object* v___x_5264_; 
if (v_isShared_5262_ == 0)
{
v___x_5264_ = v___x_5261_;
goto v_reusejp_5263_;
}
else
{
lean_object* v_reuseFailAlloc_5265_; 
v_reuseFailAlloc_5265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5265_, 0, v_a_5259_);
v___x_5264_ = v_reuseFailAlloc_5265_;
goto v_reusejp_5263_;
}
v_reusejp_5263_:
{
return v___x_5264_;
}
}
}
}
else
{
lean_dec(v_a_5150_);
lean_dec(v_snd_5149_);
lean_dec(v_tail_5147_);
lean_del_object(v___x_5138_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_5148_);
if (lean_obj_tag(v_tail_5147_) == 0)
{
lean_object* v___x_5267_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5267_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelMax(v_snd_5149_, v_a_4436_);
lean_dec(v_snd_5149_);
if (lean_obj_tag(v___x_5267_) == 0)
{
lean_object* v_a_5268_; lean_object* v___x_5270_; uint8_t v_isShared_5271_; uint8_t v_isSharedCheck_5312_; 
v_a_5268_ = lean_ctor_get(v___x_5267_, 0);
v_isSharedCheck_5312_ = !lean_is_exclusive(v___x_5267_);
if (v_isSharedCheck_5312_ == 0)
{
v___x_5270_ = v___x_5267_;
v_isShared_5271_ = v_isSharedCheck_5312_;
goto v_resetjp_5269_;
}
else
{
lean_inc(v_a_5268_);
lean_dec(v___x_5267_);
v___x_5270_ = lean_box(0);
v_isShared_5271_ = v_isSharedCheck_5312_;
goto v_resetjp_5269_;
}
v_resetjp_5269_:
{
lean_object* v_snd_5272_; lean_object* v_fst_5273_; lean_object* v___x_5275_; uint8_t v_isShared_5276_; uint8_t v_isSharedCheck_5311_; 
v_snd_5272_ = lean_ctor_get(v_a_5268_, 1);
v_fst_5273_ = lean_ctor_get(v_a_5268_, 0);
v_isSharedCheck_5311_ = !lean_is_exclusive(v_a_5268_);
if (v_isSharedCheck_5311_ == 0)
{
v___x_5275_ = v_a_5268_;
v_isShared_5276_ = v_isSharedCheck_5311_;
goto v_resetjp_5274_;
}
else
{
lean_inc(v_snd_5272_);
lean_inc(v_fst_5273_);
lean_dec(v_a_5268_);
v___x_5275_ = lean_box(0);
v_isShared_5276_ = v_isSharedCheck_5311_;
goto v_resetjp_5274_;
}
v_resetjp_5274_:
{
lean_object* v_stream_5277_; lean_object* v_nameMap_5278_; lean_object* v_levelMap_5279_; lean_object* v_exprMap_5280_; lean_object* v_recursorRuleMap_5281_; lean_object* v_constMap_5282_; lean_object* v_constOrder_5283_; lean_object* v___x_5285_; uint8_t v_isShared_5286_; uint8_t v_isSharedCheck_5310_; 
v_stream_5277_ = lean_ctor_get(v_snd_5272_, 0);
v_nameMap_5278_ = lean_ctor_get(v_snd_5272_, 1);
v_levelMap_5279_ = lean_ctor_get(v_snd_5272_, 2);
v_exprMap_5280_ = lean_ctor_get(v_snd_5272_, 3);
v_recursorRuleMap_5281_ = lean_ctor_get(v_snd_5272_, 4);
v_constMap_5282_ = lean_ctor_get(v_snd_5272_, 5);
v_constOrder_5283_ = lean_ctor_get(v_snd_5272_, 6);
v_isSharedCheck_5310_ = !lean_is_exclusive(v_snd_5272_);
if (v_isSharedCheck_5310_ == 0)
{
v___x_5285_ = v_snd_5272_;
v_isShared_5286_ = v_isSharedCheck_5310_;
goto v_resetjp_5284_;
}
else
{
lean_inc(v_constOrder_5283_);
lean_inc(v_constMap_5282_);
lean_inc(v_recursorRuleMap_5281_);
lean_inc(v_exprMap_5280_);
lean_inc(v_levelMap_5279_);
lean_inc(v_nameMap_5278_);
lean_inc(v_stream_5277_);
lean_dec(v_snd_5272_);
v___x_5285_ = lean_box(0);
v_isShared_5286_ = v_isSharedCheck_5310_;
goto v_resetjp_5284_;
}
v_resetjp_5284_:
{
uint8_t v___x_5287_; 
v___x_5287_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_levelMap_5279_, v_a_5150_);
if (v___x_5287_ == 0)
{
lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v___x_5291_; 
lean_del_object(v___x_5138_);
v___x_5288_ = lean_box(0);
v___x_5289_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_levelMap_5279_, v_a_5150_, v_fst_5273_);
if (v_isShared_5286_ == 0)
{
lean_ctor_set(v___x_5285_, 2, v___x_5289_);
v___x_5291_ = v___x_5285_;
goto v_reusejp_5290_;
}
else
{
lean_object* v_reuseFailAlloc_5298_; 
v_reuseFailAlloc_5298_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5298_, 0, v_stream_5277_);
lean_ctor_set(v_reuseFailAlloc_5298_, 1, v_nameMap_5278_);
lean_ctor_set(v_reuseFailAlloc_5298_, 2, v___x_5289_);
lean_ctor_set(v_reuseFailAlloc_5298_, 3, v_exprMap_5280_);
lean_ctor_set(v_reuseFailAlloc_5298_, 4, v_recursorRuleMap_5281_);
lean_ctor_set(v_reuseFailAlloc_5298_, 5, v_constMap_5282_);
lean_ctor_set(v_reuseFailAlloc_5298_, 6, v_constOrder_5283_);
v___x_5291_ = v_reuseFailAlloc_5298_;
goto v_reusejp_5290_;
}
v_reusejp_5290_:
{
lean_object* v___x_5293_; 
if (v_isShared_5276_ == 0)
{
lean_ctor_set(v___x_5275_, 1, v___x_5291_);
lean_ctor_set(v___x_5275_, 0, v___x_5288_);
v___x_5293_ = v___x_5275_;
goto v_reusejp_5292_;
}
else
{
lean_object* v_reuseFailAlloc_5297_; 
v_reuseFailAlloc_5297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5297_, 0, v___x_5288_);
lean_ctor_set(v_reuseFailAlloc_5297_, 1, v___x_5291_);
v___x_5293_ = v_reuseFailAlloc_5297_;
goto v_reusejp_5292_;
}
v_reusejp_5292_:
{
lean_object* v___x_5295_; 
if (v_isShared_5271_ == 0)
{
lean_ctor_set(v___x_5270_, 0, v___x_5293_);
v___x_5295_ = v___x_5270_;
goto v_reusejp_5294_;
}
else
{
lean_object* v_reuseFailAlloc_5296_; 
v_reuseFailAlloc_5296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5296_, 0, v___x_5293_);
v___x_5295_ = v_reuseFailAlloc_5296_;
goto v_reusejp_5294_;
}
v_reusejp_5294_:
{
return v___x_5295_;
}
}
}
}
else
{
lean_object* v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; lean_object* v___x_5303_; lean_object* v___x_5305_; 
lean_del_object(v___x_5285_);
lean_dec_ref(v_constOrder_5283_);
lean_dec_ref(v_constMap_5282_);
lean_dec_ref(v_recursorRuleMap_5281_);
lean_dec_ref(v_exprMap_5280_);
lean_dec_ref(v_levelMap_5279_);
lean_dec_ref(v_nameMap_5278_);
lean_dec_ref(v_stream_5277_);
lean_del_object(v___x_5275_);
lean_dec(v_fst_5273_);
v___x_5299_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_5300_ = l_Nat_reprFast(v_a_5150_);
v___x_5301_ = lean_string_append(v___x_5299_, v___x_5300_);
lean_dec_ref(v___x_5300_);
v___x_5302_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5303_ = lean_string_append(v___x_5301_, v___x_5302_);
if (v_isShared_5139_ == 0)
{
lean_ctor_set_tag(v___x_5138_, 18);
lean_ctor_set(v___x_5138_, 0, v___x_5303_);
v___x_5305_ = v___x_5138_;
goto v_reusejp_5304_;
}
else
{
lean_object* v_reuseFailAlloc_5309_; 
v_reuseFailAlloc_5309_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5309_, 0, v___x_5303_);
v___x_5305_ = v_reuseFailAlloc_5309_;
goto v_reusejp_5304_;
}
v_reusejp_5304_:
{
lean_object* v___x_5307_; 
if (v_isShared_5271_ == 0)
{
lean_ctor_set_tag(v___x_5270_, 1);
lean_ctor_set(v___x_5270_, 0, v___x_5305_);
v___x_5307_ = v___x_5270_;
goto v_reusejp_5306_;
}
else
{
lean_object* v_reuseFailAlloc_5308_; 
v_reuseFailAlloc_5308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5308_, 0, v___x_5305_);
v___x_5307_ = v_reuseFailAlloc_5308_;
goto v_reusejp_5306_;
}
v_reusejp_5306_:
{
return v___x_5307_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5313_; lean_object* v___x_5315_; uint8_t v_isShared_5316_; uint8_t v_isSharedCheck_5320_; 
lean_dec(v_a_5150_);
lean_del_object(v___x_5138_);
v_a_5313_ = lean_ctor_get(v___x_5267_, 0);
v_isSharedCheck_5320_ = !lean_is_exclusive(v___x_5267_);
if (v_isSharedCheck_5320_ == 0)
{
v___x_5315_ = v___x_5267_;
v_isShared_5316_ = v_isSharedCheck_5320_;
goto v_resetjp_5314_;
}
else
{
lean_inc(v_a_5313_);
lean_dec(v___x_5267_);
v___x_5315_ = lean_box(0);
v_isShared_5316_ = v_isSharedCheck_5320_;
goto v_resetjp_5314_;
}
v_resetjp_5314_:
{
lean_object* v___x_5318_; 
if (v_isShared_5316_ == 0)
{
v___x_5318_ = v___x_5315_;
goto v_reusejp_5317_;
}
else
{
lean_object* v_reuseFailAlloc_5319_; 
v_reuseFailAlloc_5319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5319_, 0, v_a_5313_);
v___x_5318_ = v_reuseFailAlloc_5319_;
goto v_reusejp_5317_;
}
v_reusejp_5317_:
{
return v___x_5318_;
}
}
}
}
else
{
lean_dec(v_a_5150_);
lean_dec(v_snd_5149_);
lean_dec(v_tail_5147_);
lean_del_object(v___x_5138_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_5148_);
if (lean_obj_tag(v_tail_5147_) == 0)
{
lean_object* v___x_5321_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5321_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseLevelSucc(v_snd_5149_, v_a_4436_);
if (lean_obj_tag(v___x_5321_) == 0)
{
lean_object* v_a_5322_; lean_object* v___x_5324_; uint8_t v_isShared_5325_; uint8_t v_isSharedCheck_5366_; 
v_a_5322_ = lean_ctor_get(v___x_5321_, 0);
v_isSharedCheck_5366_ = !lean_is_exclusive(v___x_5321_);
if (v_isSharedCheck_5366_ == 0)
{
v___x_5324_ = v___x_5321_;
v_isShared_5325_ = v_isSharedCheck_5366_;
goto v_resetjp_5323_;
}
else
{
lean_inc(v_a_5322_);
lean_dec(v___x_5321_);
v___x_5324_ = lean_box(0);
v_isShared_5325_ = v_isSharedCheck_5366_;
goto v_resetjp_5323_;
}
v_resetjp_5323_:
{
lean_object* v_snd_5326_; lean_object* v_fst_5327_; lean_object* v___x_5329_; uint8_t v_isShared_5330_; uint8_t v_isSharedCheck_5365_; 
v_snd_5326_ = lean_ctor_get(v_a_5322_, 1);
v_fst_5327_ = lean_ctor_get(v_a_5322_, 0);
v_isSharedCheck_5365_ = !lean_is_exclusive(v_a_5322_);
if (v_isSharedCheck_5365_ == 0)
{
v___x_5329_ = v_a_5322_;
v_isShared_5330_ = v_isSharedCheck_5365_;
goto v_resetjp_5328_;
}
else
{
lean_inc(v_snd_5326_);
lean_inc(v_fst_5327_);
lean_dec(v_a_5322_);
v___x_5329_ = lean_box(0);
v_isShared_5330_ = v_isSharedCheck_5365_;
goto v_resetjp_5328_;
}
v_resetjp_5328_:
{
lean_object* v_stream_5331_; lean_object* v_nameMap_5332_; lean_object* v_levelMap_5333_; lean_object* v_exprMap_5334_; lean_object* v_recursorRuleMap_5335_; lean_object* v_constMap_5336_; lean_object* v_constOrder_5337_; lean_object* v___x_5339_; uint8_t v_isShared_5340_; uint8_t v_isSharedCheck_5364_; 
v_stream_5331_ = lean_ctor_get(v_snd_5326_, 0);
v_nameMap_5332_ = lean_ctor_get(v_snd_5326_, 1);
v_levelMap_5333_ = lean_ctor_get(v_snd_5326_, 2);
v_exprMap_5334_ = lean_ctor_get(v_snd_5326_, 3);
v_recursorRuleMap_5335_ = lean_ctor_get(v_snd_5326_, 4);
v_constMap_5336_ = lean_ctor_get(v_snd_5326_, 5);
v_constOrder_5337_ = lean_ctor_get(v_snd_5326_, 6);
v_isSharedCheck_5364_ = !lean_is_exclusive(v_snd_5326_);
if (v_isSharedCheck_5364_ == 0)
{
v___x_5339_ = v_snd_5326_;
v_isShared_5340_ = v_isSharedCheck_5364_;
goto v_resetjp_5338_;
}
else
{
lean_inc(v_constOrder_5337_);
lean_inc(v_constMap_5336_);
lean_inc(v_recursorRuleMap_5335_);
lean_inc(v_exprMap_5334_);
lean_inc(v_levelMap_5333_);
lean_inc(v_nameMap_5332_);
lean_inc(v_stream_5331_);
lean_dec(v_snd_5326_);
v___x_5339_ = lean_box(0);
v_isShared_5340_ = v_isSharedCheck_5364_;
goto v_resetjp_5338_;
}
v_resetjp_5338_:
{
uint8_t v___x_5341_; 
v___x_5341_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_levelMap_5333_, v_a_5150_);
if (v___x_5341_ == 0)
{
lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5345_; 
lean_del_object(v___x_5138_);
v___x_5342_ = lean_box(0);
v___x_5343_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_levelMap_5333_, v_a_5150_, v_fst_5327_);
if (v_isShared_5340_ == 0)
{
lean_ctor_set(v___x_5339_, 2, v___x_5343_);
v___x_5345_ = v___x_5339_;
goto v_reusejp_5344_;
}
else
{
lean_object* v_reuseFailAlloc_5352_; 
v_reuseFailAlloc_5352_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5352_, 0, v_stream_5331_);
lean_ctor_set(v_reuseFailAlloc_5352_, 1, v_nameMap_5332_);
lean_ctor_set(v_reuseFailAlloc_5352_, 2, v___x_5343_);
lean_ctor_set(v_reuseFailAlloc_5352_, 3, v_exprMap_5334_);
lean_ctor_set(v_reuseFailAlloc_5352_, 4, v_recursorRuleMap_5335_);
lean_ctor_set(v_reuseFailAlloc_5352_, 5, v_constMap_5336_);
lean_ctor_set(v_reuseFailAlloc_5352_, 6, v_constOrder_5337_);
v___x_5345_ = v_reuseFailAlloc_5352_;
goto v_reusejp_5344_;
}
v_reusejp_5344_:
{
lean_object* v___x_5347_; 
if (v_isShared_5330_ == 0)
{
lean_ctor_set(v___x_5329_, 1, v___x_5345_);
lean_ctor_set(v___x_5329_, 0, v___x_5342_);
v___x_5347_ = v___x_5329_;
goto v_reusejp_5346_;
}
else
{
lean_object* v_reuseFailAlloc_5351_; 
v_reuseFailAlloc_5351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5351_, 0, v___x_5342_);
lean_ctor_set(v_reuseFailAlloc_5351_, 1, v___x_5345_);
v___x_5347_ = v_reuseFailAlloc_5351_;
goto v_reusejp_5346_;
}
v_reusejp_5346_:
{
lean_object* v___x_5349_; 
if (v_isShared_5325_ == 0)
{
lean_ctor_set(v___x_5324_, 0, v___x_5347_);
v___x_5349_ = v___x_5324_;
goto v_reusejp_5348_;
}
else
{
lean_object* v_reuseFailAlloc_5350_; 
v_reuseFailAlloc_5350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5350_, 0, v___x_5347_);
v___x_5349_ = v_reuseFailAlloc_5350_;
goto v_reusejp_5348_;
}
v_reusejp_5348_:
{
return v___x_5349_;
}
}
}
}
else
{
lean_object* v___x_5353_; lean_object* v___x_5354_; lean_object* v___x_5355_; lean_object* v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5359_; 
lean_del_object(v___x_5339_);
lean_dec_ref(v_constOrder_5337_);
lean_dec_ref(v_constMap_5336_);
lean_dec_ref(v_recursorRuleMap_5335_);
lean_dec_ref(v_exprMap_5334_);
lean_dec_ref(v_levelMap_5333_);
lean_dec_ref(v_nameMap_5332_);
lean_dec_ref(v_stream_5331_);
lean_del_object(v___x_5329_);
lean_dec(v_fst_5327_);
v___x_5353_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addLevel___closed__0));
v___x_5354_ = l_Nat_reprFast(v_a_5150_);
v___x_5355_ = lean_string_append(v___x_5353_, v___x_5354_);
lean_dec_ref(v___x_5354_);
v___x_5356_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5357_ = lean_string_append(v___x_5355_, v___x_5356_);
if (v_isShared_5139_ == 0)
{
lean_ctor_set_tag(v___x_5138_, 18);
lean_ctor_set(v___x_5138_, 0, v___x_5357_);
v___x_5359_ = v___x_5138_;
goto v_reusejp_5358_;
}
else
{
lean_object* v_reuseFailAlloc_5363_; 
v_reuseFailAlloc_5363_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5363_, 0, v___x_5357_);
v___x_5359_ = v_reuseFailAlloc_5363_;
goto v_reusejp_5358_;
}
v_reusejp_5358_:
{
lean_object* v___x_5361_; 
if (v_isShared_5325_ == 0)
{
lean_ctor_set_tag(v___x_5324_, 1);
lean_ctor_set(v___x_5324_, 0, v___x_5359_);
v___x_5361_ = v___x_5324_;
goto v_reusejp_5360_;
}
else
{
lean_object* v_reuseFailAlloc_5362_; 
v_reuseFailAlloc_5362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5362_, 0, v___x_5359_);
v___x_5361_ = v_reuseFailAlloc_5362_;
goto v_reusejp_5360_;
}
v_reusejp_5360_:
{
return v___x_5361_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5367_; lean_object* v___x_5369_; uint8_t v_isShared_5370_; uint8_t v_isSharedCheck_5374_; 
lean_dec(v_a_5150_);
lean_del_object(v___x_5138_);
v_a_5367_ = lean_ctor_get(v___x_5321_, 0);
v_isSharedCheck_5374_ = !lean_is_exclusive(v___x_5321_);
if (v_isSharedCheck_5374_ == 0)
{
v___x_5369_ = v___x_5321_;
v_isShared_5370_ = v_isSharedCheck_5374_;
goto v_resetjp_5368_;
}
else
{
lean_inc(v_a_5367_);
lean_dec(v___x_5321_);
v___x_5369_ = lean_box(0);
v_isShared_5370_ = v_isSharedCheck_5374_;
goto v_resetjp_5368_;
}
v_resetjp_5368_:
{
lean_object* v___x_5372_; 
if (v_isShared_5370_ == 0)
{
v___x_5372_ = v___x_5369_;
goto v_reusejp_5371_;
}
else
{
lean_object* v_reuseFailAlloc_5373_; 
v_reuseFailAlloc_5373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5373_, 0, v_a_5367_);
v___x_5372_ = v_reuseFailAlloc_5373_;
goto v_reusejp_5371_;
}
v_reusejp_5371_:
{
return v___x_5372_;
}
}
}
}
else
{
lean_dec(v_a_5150_);
lean_dec(v_snd_5149_);
lean_dec(v_tail_5147_);
lean_del_object(v___x_5138_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_mantissa_5140_);
lean_del_object(v___x_5138_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_exponent_5141_);
lean_dec(v_mantissa_5140_);
lean_del_object(v___x_5138_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec_ref(v_fst_4471_);
if (lean_obj_tag(v_snd_4472_) == 2)
{
lean_object* v_n_5376_; lean_object* v___x_5378_; uint8_t v_isShared_5379_; uint8_t v_isSharedCheck_5503_; 
v_n_5376_ = lean_ctor_get(v_snd_4472_, 0);
v_isSharedCheck_5503_ = !lean_is_exclusive(v_snd_4472_);
if (v_isSharedCheck_5503_ == 0)
{
v___x_5378_ = v_snd_4472_;
v_isShared_5379_ = v_isSharedCheck_5503_;
goto v_resetjp_5377_;
}
else
{
lean_inc(v_n_5376_);
lean_dec(v_snd_4472_);
v___x_5378_ = lean_box(0);
v_isShared_5379_ = v_isSharedCheck_5503_;
goto v_resetjp_5377_;
}
v_resetjp_5377_:
{
lean_object* v_mantissa_5380_; lean_object* v_exponent_5381_; lean_object* v_natZero_5382_; lean_object* v_intZero_5383_; uint8_t v_isNeg_5384_; 
v_mantissa_5380_ = lean_ctor_get(v_n_5376_, 0);
lean_inc(v_mantissa_5380_);
v_exponent_5381_ = lean_ctor_get(v_n_5376_, 1);
lean_inc(v_exponent_5381_);
lean_dec_ref(v_n_5376_);
v_natZero_5382_ = lean_unsigned_to_nat(0u);
v_intZero_5383_ = lean_obj_once(&l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3, &l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3_once, _init_l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__3);
v_isNeg_5384_ = lean_int_dec_lt(v_mantissa_5380_, v_intZero_5383_);
if (v_isNeg_5384_ == 0)
{
uint8_t v___x_5385_; 
v___x_5385_ = lean_nat_dec_eq(v_exponent_5381_, v_natZero_5382_);
lean_dec(v_exponent_5381_);
if (v___x_5385_ == 0)
{
lean_dec(v_mantissa_5380_);
lean_del_object(v___x_5378_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
else
{
if (lean_obj_tag(v_tail_4473_) == 1)
{
lean_object* v_head_5386_; lean_object* v_tail_5387_; lean_object* v_fst_5388_; lean_object* v_snd_5389_; lean_object* v_a_5390_; lean_object* v___x_5391_; uint8_t v___x_5392_; 
v_head_5386_ = lean_ctor_get(v_tail_4473_, 0);
lean_inc(v_head_5386_);
v_tail_5387_ = lean_ctor_get(v_tail_4473_, 1);
lean_inc(v_tail_5387_);
lean_dec_ref_known(v_tail_4473_, 2);
v_fst_5388_ = lean_ctor_get(v_head_5386_, 0);
lean_inc(v_fst_5388_);
v_snd_5389_ = lean_ctor_get(v_head_5386_, 1);
lean_inc(v_snd_5389_);
lean_dec(v_head_5386_);
v_a_5390_ = lean_nat_abs(v_mantissa_5380_);
lean_dec(v_mantissa_5380_);
v___x_5391_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr___closed__4));
v___x_5392_ = lean_string_dec_eq(v_fst_5388_, v___x_5391_);
if (v___x_5392_ == 0)
{
lean_object* v___x_5393_; uint8_t v___x_5394_; 
v___x_5393_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___closed__24));
v___x_5394_ = lean_string_dec_eq(v_fst_5388_, v___x_5393_);
lean_dec(v_fst_5388_);
if (v___x_5394_ == 0)
{
lean_dec(v_a_5390_);
lean_dec(v_snd_5389_);
lean_dec(v_tail_5387_);
lean_del_object(v___x_5378_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
else
{
if (lean_obj_tag(v_tail_5387_) == 0)
{
lean_object* v___x_5395_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5395_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameNum(v_snd_5389_, v_a_4436_);
lean_dec(v_snd_5389_);
if (lean_obj_tag(v___x_5395_) == 0)
{
lean_object* v_a_5396_; lean_object* v___x_5398_; uint8_t v_isShared_5399_; uint8_t v_isSharedCheck_5440_; 
v_a_5396_ = lean_ctor_get(v___x_5395_, 0);
v_isSharedCheck_5440_ = !lean_is_exclusive(v___x_5395_);
if (v_isSharedCheck_5440_ == 0)
{
v___x_5398_ = v___x_5395_;
v_isShared_5399_ = v_isSharedCheck_5440_;
goto v_resetjp_5397_;
}
else
{
lean_inc(v_a_5396_);
lean_dec(v___x_5395_);
v___x_5398_ = lean_box(0);
v_isShared_5399_ = v_isSharedCheck_5440_;
goto v_resetjp_5397_;
}
v_resetjp_5397_:
{
lean_object* v_snd_5400_; lean_object* v_fst_5401_; lean_object* v___x_5403_; uint8_t v_isShared_5404_; uint8_t v_isSharedCheck_5439_; 
v_snd_5400_ = lean_ctor_get(v_a_5396_, 1);
v_fst_5401_ = lean_ctor_get(v_a_5396_, 0);
v_isSharedCheck_5439_ = !lean_is_exclusive(v_a_5396_);
if (v_isSharedCheck_5439_ == 0)
{
v___x_5403_ = v_a_5396_;
v_isShared_5404_ = v_isSharedCheck_5439_;
goto v_resetjp_5402_;
}
else
{
lean_inc(v_snd_5400_);
lean_inc(v_fst_5401_);
lean_dec(v_a_5396_);
v___x_5403_ = lean_box(0);
v_isShared_5404_ = v_isSharedCheck_5439_;
goto v_resetjp_5402_;
}
v_resetjp_5402_:
{
lean_object* v_stream_5405_; lean_object* v_nameMap_5406_; lean_object* v_levelMap_5407_; lean_object* v_exprMap_5408_; lean_object* v_recursorRuleMap_5409_; lean_object* v_constMap_5410_; lean_object* v_constOrder_5411_; lean_object* v___x_5413_; uint8_t v_isShared_5414_; uint8_t v_isSharedCheck_5438_; 
v_stream_5405_ = lean_ctor_get(v_snd_5400_, 0);
v_nameMap_5406_ = lean_ctor_get(v_snd_5400_, 1);
v_levelMap_5407_ = lean_ctor_get(v_snd_5400_, 2);
v_exprMap_5408_ = lean_ctor_get(v_snd_5400_, 3);
v_recursorRuleMap_5409_ = lean_ctor_get(v_snd_5400_, 4);
v_constMap_5410_ = lean_ctor_get(v_snd_5400_, 5);
v_constOrder_5411_ = lean_ctor_get(v_snd_5400_, 6);
v_isSharedCheck_5438_ = !lean_is_exclusive(v_snd_5400_);
if (v_isSharedCheck_5438_ == 0)
{
v___x_5413_ = v_snd_5400_;
v_isShared_5414_ = v_isSharedCheck_5438_;
goto v_resetjp_5412_;
}
else
{
lean_inc(v_constOrder_5411_);
lean_inc(v_constMap_5410_);
lean_inc(v_recursorRuleMap_5409_);
lean_inc(v_exprMap_5408_);
lean_inc(v_levelMap_5407_);
lean_inc(v_nameMap_5406_);
lean_inc(v_stream_5405_);
lean_dec(v_snd_5400_);
v___x_5413_ = lean_box(0);
v_isShared_5414_ = v_isSharedCheck_5438_;
goto v_resetjp_5412_;
}
v_resetjp_5412_:
{
uint8_t v___x_5415_; 
v___x_5415_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_nameMap_5406_, v_a_5390_);
if (v___x_5415_ == 0)
{
lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5419_; 
lean_del_object(v___x_5378_);
v___x_5416_ = lean_box(0);
v___x_5417_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_nameMap_5406_, v_a_5390_, v_fst_5401_);
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 1, v___x_5417_);
v___x_5419_ = v___x_5413_;
goto v_reusejp_5418_;
}
else
{
lean_object* v_reuseFailAlloc_5426_; 
v_reuseFailAlloc_5426_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5426_, 0, v_stream_5405_);
lean_ctor_set(v_reuseFailAlloc_5426_, 1, v___x_5417_);
lean_ctor_set(v_reuseFailAlloc_5426_, 2, v_levelMap_5407_);
lean_ctor_set(v_reuseFailAlloc_5426_, 3, v_exprMap_5408_);
lean_ctor_set(v_reuseFailAlloc_5426_, 4, v_recursorRuleMap_5409_);
lean_ctor_set(v_reuseFailAlloc_5426_, 5, v_constMap_5410_);
lean_ctor_set(v_reuseFailAlloc_5426_, 6, v_constOrder_5411_);
v___x_5419_ = v_reuseFailAlloc_5426_;
goto v_reusejp_5418_;
}
v_reusejp_5418_:
{
lean_object* v___x_5421_; 
if (v_isShared_5404_ == 0)
{
lean_ctor_set(v___x_5403_, 1, v___x_5419_);
lean_ctor_set(v___x_5403_, 0, v___x_5416_);
v___x_5421_ = v___x_5403_;
goto v_reusejp_5420_;
}
else
{
lean_object* v_reuseFailAlloc_5425_; 
v_reuseFailAlloc_5425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5425_, 0, v___x_5416_);
lean_ctor_set(v_reuseFailAlloc_5425_, 1, v___x_5419_);
v___x_5421_ = v_reuseFailAlloc_5425_;
goto v_reusejp_5420_;
}
v_reusejp_5420_:
{
lean_object* v___x_5423_; 
if (v_isShared_5399_ == 0)
{
lean_ctor_set(v___x_5398_, 0, v___x_5421_);
v___x_5423_ = v___x_5398_;
goto v_reusejp_5422_;
}
else
{
lean_object* v_reuseFailAlloc_5424_; 
v_reuseFailAlloc_5424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5424_, 0, v___x_5421_);
v___x_5423_ = v_reuseFailAlloc_5424_;
goto v_reusejp_5422_;
}
v_reusejp_5422_:
{
return v___x_5423_;
}
}
}
}
else
{
lean_object* v___x_5427_; lean_object* v___x_5428_; lean_object* v___x_5429_; lean_object* v___x_5430_; lean_object* v___x_5431_; lean_object* v___x_5433_; 
lean_del_object(v___x_5413_);
lean_dec_ref(v_constOrder_5411_);
lean_dec_ref(v_constMap_5410_);
lean_dec_ref(v_recursorRuleMap_5409_);
lean_dec_ref(v_exprMap_5408_);
lean_dec_ref(v_levelMap_5407_);
lean_dec_ref(v_nameMap_5406_);
lean_dec_ref(v_stream_5405_);
lean_del_object(v___x_5403_);
lean_dec(v_fst_5401_);
v___x_5427_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_5428_ = l_Nat_reprFast(v_a_5390_);
v___x_5429_ = lean_string_append(v___x_5427_, v___x_5428_);
lean_dec_ref(v___x_5428_);
v___x_5430_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5431_ = lean_string_append(v___x_5429_, v___x_5430_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set_tag(v___x_5378_, 18);
lean_ctor_set(v___x_5378_, 0, v___x_5431_);
v___x_5433_ = v___x_5378_;
goto v_reusejp_5432_;
}
else
{
lean_object* v_reuseFailAlloc_5437_; 
v_reuseFailAlloc_5437_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5437_, 0, v___x_5431_);
v___x_5433_ = v_reuseFailAlloc_5437_;
goto v_reusejp_5432_;
}
v_reusejp_5432_:
{
lean_object* v___x_5435_; 
if (v_isShared_5399_ == 0)
{
lean_ctor_set_tag(v___x_5398_, 1);
lean_ctor_set(v___x_5398_, 0, v___x_5433_);
v___x_5435_ = v___x_5398_;
goto v_reusejp_5434_;
}
else
{
lean_object* v_reuseFailAlloc_5436_; 
v_reuseFailAlloc_5436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5436_, 0, v___x_5433_);
v___x_5435_ = v_reuseFailAlloc_5436_;
goto v_reusejp_5434_;
}
v_reusejp_5434_:
{
return v___x_5435_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5441_; lean_object* v___x_5443_; uint8_t v_isShared_5444_; uint8_t v_isSharedCheck_5448_; 
lean_dec(v_a_5390_);
lean_del_object(v___x_5378_);
v_a_5441_ = lean_ctor_get(v___x_5395_, 0);
v_isSharedCheck_5448_ = !lean_is_exclusive(v___x_5395_);
if (v_isSharedCheck_5448_ == 0)
{
v___x_5443_ = v___x_5395_;
v_isShared_5444_ = v_isSharedCheck_5448_;
goto v_resetjp_5442_;
}
else
{
lean_inc(v_a_5441_);
lean_dec(v___x_5395_);
v___x_5443_ = lean_box(0);
v_isShared_5444_ = v_isSharedCheck_5448_;
goto v_resetjp_5442_;
}
v_resetjp_5442_:
{
lean_object* v___x_5446_; 
if (v_isShared_5444_ == 0)
{
v___x_5446_ = v___x_5443_;
goto v_reusejp_5445_;
}
else
{
lean_object* v_reuseFailAlloc_5447_; 
v_reuseFailAlloc_5447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5447_, 0, v_a_5441_);
v___x_5446_ = v_reuseFailAlloc_5447_;
goto v_reusejp_5445_;
}
v_reusejp_5445_:
{
return v___x_5446_;
}
}
}
}
else
{
lean_dec(v_a_5390_);
lean_dec(v_snd_5389_);
lean_dec(v_tail_5387_);
lean_del_object(v___x_5378_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_fst_5388_);
if (lean_obj_tag(v_tail_5387_) == 0)
{
lean_object* v___x_5449_; 
lean_del_object(v___x_4456_);
lean_dec(v_kvPairs_4454_);
lean_del_object(v___x_4452_);
v___x_5449_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseNameStr(v_snd_5389_, v_a_4436_);
lean_dec(v_snd_5389_);
if (lean_obj_tag(v___x_5449_) == 0)
{
lean_object* v_a_5450_; lean_object* v___x_5452_; uint8_t v_isShared_5453_; uint8_t v_isSharedCheck_5494_; 
v_a_5450_ = lean_ctor_get(v___x_5449_, 0);
v_isSharedCheck_5494_ = !lean_is_exclusive(v___x_5449_);
if (v_isSharedCheck_5494_ == 0)
{
v___x_5452_ = v___x_5449_;
v_isShared_5453_ = v_isSharedCheck_5494_;
goto v_resetjp_5451_;
}
else
{
lean_inc(v_a_5450_);
lean_dec(v___x_5449_);
v___x_5452_ = lean_box(0);
v_isShared_5453_ = v_isSharedCheck_5494_;
goto v_resetjp_5451_;
}
v_resetjp_5451_:
{
lean_object* v_snd_5454_; lean_object* v_fst_5455_; lean_object* v___x_5457_; uint8_t v_isShared_5458_; uint8_t v_isSharedCheck_5493_; 
v_snd_5454_ = lean_ctor_get(v_a_5450_, 1);
v_fst_5455_ = lean_ctor_get(v_a_5450_, 0);
v_isSharedCheck_5493_ = !lean_is_exclusive(v_a_5450_);
if (v_isSharedCheck_5493_ == 0)
{
v___x_5457_ = v_a_5450_;
v_isShared_5458_ = v_isSharedCheck_5493_;
goto v_resetjp_5456_;
}
else
{
lean_inc(v_snd_5454_);
lean_inc(v_fst_5455_);
lean_dec(v_a_5450_);
v___x_5457_ = lean_box(0);
v_isShared_5458_ = v_isSharedCheck_5493_;
goto v_resetjp_5456_;
}
v_resetjp_5456_:
{
lean_object* v_stream_5459_; lean_object* v_nameMap_5460_; lean_object* v_levelMap_5461_; lean_object* v_exprMap_5462_; lean_object* v_recursorRuleMap_5463_; lean_object* v_constMap_5464_; lean_object* v_constOrder_5465_; lean_object* v___x_5467_; uint8_t v_isShared_5468_; uint8_t v_isSharedCheck_5492_; 
v_stream_5459_ = lean_ctor_get(v_snd_5454_, 0);
v_nameMap_5460_ = lean_ctor_get(v_snd_5454_, 1);
v_levelMap_5461_ = lean_ctor_get(v_snd_5454_, 2);
v_exprMap_5462_ = lean_ctor_get(v_snd_5454_, 3);
v_recursorRuleMap_5463_ = lean_ctor_get(v_snd_5454_, 4);
v_constMap_5464_ = lean_ctor_get(v_snd_5454_, 5);
v_constOrder_5465_ = lean_ctor_get(v_snd_5454_, 6);
v_isSharedCheck_5492_ = !lean_is_exclusive(v_snd_5454_);
if (v_isSharedCheck_5492_ == 0)
{
v___x_5467_ = v_snd_5454_;
v_isShared_5468_ = v_isSharedCheck_5492_;
goto v_resetjp_5466_;
}
else
{
lean_inc(v_constOrder_5465_);
lean_inc(v_constMap_5464_);
lean_inc(v_recursorRuleMap_5463_);
lean_inc(v_exprMap_5462_);
lean_inc(v_levelMap_5461_);
lean_inc(v_nameMap_5460_);
lean_inc(v_stream_5459_);
lean_dec(v_snd_5454_);
v___x_5467_ = lean_box(0);
v_isShared_5468_ = v_isSharedCheck_5492_;
goto v_resetjp_5466_;
}
v_resetjp_5466_:
{
uint8_t v___x_5469_; 
v___x_5469_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_nameMap_5460_, v_a_5390_);
if (v___x_5469_ == 0)
{
lean_object* v___x_5470_; lean_object* v___x_5471_; lean_object* v___x_5473_; 
lean_del_object(v___x_5378_);
v___x_5470_ = lean_box(0);
v___x_5471_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_LeanExport_Parse_0__LeanExport_Parse_M_run_spec__0___redArg(v_nameMap_5460_, v_a_5390_, v_fst_5455_);
if (v_isShared_5468_ == 0)
{
lean_ctor_set(v___x_5467_, 1, v___x_5471_);
v___x_5473_ = v___x_5467_;
goto v_reusejp_5472_;
}
else
{
lean_object* v_reuseFailAlloc_5480_; 
v_reuseFailAlloc_5480_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5480_, 0, v_stream_5459_);
lean_ctor_set(v_reuseFailAlloc_5480_, 1, v___x_5471_);
lean_ctor_set(v_reuseFailAlloc_5480_, 2, v_levelMap_5461_);
lean_ctor_set(v_reuseFailAlloc_5480_, 3, v_exprMap_5462_);
lean_ctor_set(v_reuseFailAlloc_5480_, 4, v_recursorRuleMap_5463_);
lean_ctor_set(v_reuseFailAlloc_5480_, 5, v_constMap_5464_);
lean_ctor_set(v_reuseFailAlloc_5480_, 6, v_constOrder_5465_);
v___x_5473_ = v_reuseFailAlloc_5480_;
goto v_reusejp_5472_;
}
v_reusejp_5472_:
{
lean_object* v___x_5475_; 
if (v_isShared_5458_ == 0)
{
lean_ctor_set(v___x_5457_, 1, v___x_5473_);
lean_ctor_set(v___x_5457_, 0, v___x_5470_);
v___x_5475_ = v___x_5457_;
goto v_reusejp_5474_;
}
else
{
lean_object* v_reuseFailAlloc_5479_; 
v_reuseFailAlloc_5479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5479_, 0, v___x_5470_);
lean_ctor_set(v_reuseFailAlloc_5479_, 1, v___x_5473_);
v___x_5475_ = v_reuseFailAlloc_5479_;
goto v_reusejp_5474_;
}
v_reusejp_5474_:
{
lean_object* v___x_5477_; 
if (v_isShared_5453_ == 0)
{
lean_ctor_set(v___x_5452_, 0, v___x_5475_);
v___x_5477_ = v___x_5452_;
goto v_reusejp_5476_;
}
else
{
lean_object* v_reuseFailAlloc_5478_; 
v_reuseFailAlloc_5478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5478_, 0, v___x_5475_);
v___x_5477_ = v_reuseFailAlloc_5478_;
goto v_reusejp_5476_;
}
v_reusejp_5476_:
{
return v___x_5477_;
}
}
}
}
else
{
lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; lean_object* v___x_5487_; 
lean_del_object(v___x_5467_);
lean_dec_ref(v_constOrder_5465_);
lean_dec_ref(v_constMap_5464_);
lean_dec_ref(v_recursorRuleMap_5463_);
lean_dec_ref(v_exprMap_5462_);
lean_dec_ref(v_levelMap_5461_);
lean_dec_ref(v_nameMap_5460_);
lean_dec_ref(v_stream_5459_);
lean_del_object(v___x_5457_);
lean_dec(v_fst_5455_);
v___x_5481_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__0));
v___x_5482_ = l_Nat_reprFast(v_a_5390_);
v___x_5483_ = lean_string_append(v___x_5481_, v___x_5482_);
lean_dec_ref(v___x_5482_);
v___x_5484_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_addName___closed__1));
v___x_5485_ = lean_string_append(v___x_5483_, v___x_5484_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set_tag(v___x_5378_, 18);
lean_ctor_set(v___x_5378_, 0, v___x_5485_);
v___x_5487_ = v___x_5378_;
goto v_reusejp_5486_;
}
else
{
lean_object* v_reuseFailAlloc_5491_; 
v_reuseFailAlloc_5491_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5491_, 0, v___x_5485_);
v___x_5487_ = v_reuseFailAlloc_5491_;
goto v_reusejp_5486_;
}
v_reusejp_5486_:
{
lean_object* v___x_5489_; 
if (v_isShared_5453_ == 0)
{
lean_ctor_set_tag(v___x_5452_, 1);
lean_ctor_set(v___x_5452_, 0, v___x_5487_);
v___x_5489_ = v___x_5452_;
goto v_reusejp_5488_;
}
else
{
lean_object* v_reuseFailAlloc_5490_; 
v_reuseFailAlloc_5490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5490_, 0, v___x_5487_);
v___x_5489_ = v_reuseFailAlloc_5490_;
goto v_reusejp_5488_;
}
v_reusejp_5488_:
{
return v___x_5489_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5495_; lean_object* v___x_5497_; uint8_t v_isShared_5498_; uint8_t v_isSharedCheck_5502_; 
lean_dec(v_a_5390_);
lean_del_object(v___x_5378_);
v_a_5495_ = lean_ctor_get(v___x_5449_, 0);
v_isSharedCheck_5502_ = !lean_is_exclusive(v___x_5449_);
if (v_isSharedCheck_5502_ == 0)
{
v___x_5497_ = v___x_5449_;
v_isShared_5498_ = v_isSharedCheck_5502_;
goto v_resetjp_5496_;
}
else
{
lean_inc(v_a_5495_);
lean_dec(v___x_5449_);
v___x_5497_ = lean_box(0);
v_isShared_5498_ = v_isSharedCheck_5502_;
goto v_resetjp_5496_;
}
v_resetjp_5496_:
{
lean_object* v___x_5500_; 
if (v_isShared_5498_ == 0)
{
v___x_5500_ = v___x_5497_;
goto v_reusejp_5499_;
}
else
{
lean_object* v_reuseFailAlloc_5501_; 
v_reuseFailAlloc_5501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5501_, 0, v_a_5495_);
v___x_5500_ = v_reuseFailAlloc_5501_;
goto v_reusejp_5499_;
}
v_reusejp_5499_:
{
return v___x_5500_;
}
}
}
}
else
{
lean_dec(v_a_5390_);
lean_dec(v_snd_5389_);
lean_dec(v_tail_5387_);
lean_del_object(v___x_5378_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_mantissa_5380_);
lean_del_object(v___x_5378_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_exponent_5381_);
lean_dec(v_mantissa_5380_);
lean_del_object(v___x_5378_);
lean_dec(v_tail_4473_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
else
{
lean_dec(v_tail_4473_);
lean_dec(v_snd_4472_);
lean_dec_ref(v_a_4436_);
goto v___jp_4458_;
}
}
}
v___jp_5504_:
{
lean_object* v_fst_5507_; lean_object* v_snd_5508_; 
v_fst_5507_ = lean_ctor_get(v_head_5505_, 0);
lean_inc(v_fst_5507_);
v_snd_5508_ = lean_ctor_get(v_head_5505_, 1);
lean_inc(v_snd_5508_);
lean_dec_ref(v_head_5505_);
v_fst_4471_ = v_fst_5507_;
v_snd_4472_ = v_snd_5508_;
v_tail_4473_ = v_tail_5506_;
goto v___jp_4470_;
}
}
}
else
{
lean_object* v___x_5554_; lean_object* v___x_5556_; 
lean_dec(v_a_4450_);
lean_dec_ref(v_a_4436_);
v___x_5554_ = ((lean_object*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseJsonObj___closed__2));
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 0, v___x_5554_);
v___x_5556_ = v___x_4452_;
goto v_reusejp_5555_;
}
else
{
lean_object* v_reuseFailAlloc_5557_; 
v_reuseFailAlloc_5557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5557_, 0, v___x_5554_);
v___x_5556_ = v_reuseFailAlloc_5557_;
goto v_reusejp_5555_;
}
v_reusejp_5555_:
{
return v___x_5556_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem___boxed(lean_object* v_line_5559_, lean_object* v_a_5560_, lean_object* v_a_5561_){
_start:
{
lean_object* v_res_5562_; 
v_res_5562_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem(v_line_5559_, v_a_5560_);
return v_res_5562_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2(lean_object* v_00_u03b2_5563_, lean_object* v_m_5564_, lean_object* v_a_5565_){
_start:
{
uint8_t v___x_5566_; 
v___x_5566_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___redArg(v_m_5564_, v_a_5565_);
return v___x_5566_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2___boxed(lean_object* v_00_u03b2_5567_, lean_object* v_m_5568_, lean_object* v_a_5569_){
_start:
{
uint8_t v_res_5570_; lean_object* v_r_5571_; 
v_res_5570_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_LeanExport_Parse_0__LeanExport_Parse_parseItem_spec__2(v_00_u03b2_5567_, v_m_5568_, v_a_5569_);
lean_dec(v_a_5569_);
lean_dec_ref(v_m_5568_);
v_r_5571_ = lean_box(v_res_5570_);
return v_r_5571_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems_go(lean_object* v_a_5572_){
_start:
{
lean_object* v_stream_5574_; lean_object* v_getLine_5575_; lean_object* v___x_5576_; 
v_stream_5574_ = lean_ctor_get(v_a_5572_, 0);
v_getLine_5575_ = lean_ctor_get(v_stream_5574_, 3);
lean_inc_ref(v_getLine_5575_);
v___x_5576_ = lean_apply_1(v_getLine_5575_, lean_box(0));
if (lean_obj_tag(v___x_5576_) == 0)
{
lean_object* v_a_5577_; lean_object* v___x_5579_; uint8_t v_isShared_5580_; uint8_t v_isSharedCheck_5593_; 
v_a_5577_ = lean_ctor_get(v___x_5576_, 0);
v_isSharedCheck_5593_ = !lean_is_exclusive(v___x_5576_);
if (v_isSharedCheck_5593_ == 0)
{
v___x_5579_ = v___x_5576_;
v_isShared_5580_ = v_isSharedCheck_5593_;
goto v_resetjp_5578_;
}
else
{
lean_inc(v_a_5577_);
lean_dec(v___x_5576_);
v___x_5579_ = lean_box(0);
v_isShared_5580_ = v_isSharedCheck_5593_;
goto v_resetjp_5578_;
}
v_resetjp_5578_:
{
lean_object* v___x_5581_; lean_object* v___x_5582_; uint8_t v___x_5583_; 
v___x_5581_ = lean_string_utf8_byte_size(v_a_5577_);
v___x_5582_ = lean_unsigned_to_nat(0u);
v___x_5583_ = lean_nat_dec_eq(v___x_5581_, v___x_5582_);
if (v___x_5583_ == 0)
{
lean_object* v___x_5584_; 
lean_del_object(v___x_5579_);
v___x_5584_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseItem(v_a_5577_, v_a_5572_);
if (lean_obj_tag(v___x_5584_) == 0)
{
lean_object* v_a_5585_; lean_object* v_snd_5586_; 
v_a_5585_ = lean_ctor_get(v___x_5584_, 0);
lean_inc(v_a_5585_);
lean_dec_ref_known(v___x_5584_, 1);
v_snd_5586_ = lean_ctor_get(v_a_5585_, 1);
lean_inc(v_snd_5586_);
lean_dec(v_a_5585_);
v_a_5572_ = v_snd_5586_;
goto _start;
}
else
{
return v___x_5584_;
}
}
else
{
lean_object* v___x_5588_; lean_object* v___x_5589_; lean_object* v___x_5591_; 
lean_dec(v_a_5577_);
v___x_5588_ = lean_box(0);
v___x_5589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5589_, 0, v___x_5588_);
lean_ctor_set(v___x_5589_, 1, v_a_5572_);
if (v_isShared_5580_ == 0)
{
lean_ctor_set(v___x_5579_, 0, v___x_5589_);
v___x_5591_ = v___x_5579_;
goto v_reusejp_5590_;
}
else
{
lean_object* v_reuseFailAlloc_5592_; 
v_reuseFailAlloc_5592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5592_, 0, v___x_5589_);
v___x_5591_ = v_reuseFailAlloc_5592_;
goto v_reusejp_5590_;
}
v_reusejp_5590_:
{
return v___x_5591_;
}
}
}
}
else
{
lean_object* v_a_5594_; lean_object* v___x_5596_; uint8_t v_isShared_5597_; uint8_t v_isSharedCheck_5601_; 
lean_dec_ref(v_a_5572_);
v_a_5594_ = lean_ctor_get(v___x_5576_, 0);
v_isSharedCheck_5601_ = !lean_is_exclusive(v___x_5576_);
if (v_isSharedCheck_5601_ == 0)
{
v___x_5596_ = v___x_5576_;
v_isShared_5597_ = v_isSharedCheck_5601_;
goto v_resetjp_5595_;
}
else
{
lean_inc(v_a_5594_);
lean_dec(v___x_5576_);
v___x_5596_ = lean_box(0);
v_isShared_5597_ = v_isSharedCheck_5601_;
goto v_resetjp_5595_;
}
v_resetjp_5595_:
{
lean_object* v___x_5599_; 
if (v_isShared_5597_ == 0)
{
v___x_5599_ = v___x_5596_;
goto v_reusejp_5598_;
}
else
{
lean_object* v_reuseFailAlloc_5600_; 
v_reuseFailAlloc_5600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5600_, 0, v_a_5594_);
v___x_5599_ = v_reuseFailAlloc_5600_;
goto v_reusejp_5598_;
}
v_reusejp_5598_:
{
return v___x_5599_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems_go___boxed(lean_object* v_a_5602_, lean_object* v_a_5603_){
_start:
{
lean_object* v_res_5604_; 
v_res_5604_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems_go(v_a_5602_);
return v_res_5604_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems(lean_object* v_a_5605_){
_start:
{
lean_object* v___x_5607_; 
v___x_5607_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems_go(v_a_5605_);
return v___x_5607_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems___boxed(lean_object* v_a_5608_, lean_object* v_a_5609_){
_start:
{
lean_object* v_res_5610_; 
v_res_5610_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems(v_a_5608_);
return v_res_5610_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseMdata(lean_object* v_a_5611_){
_start:
{
lean_object* v_stream_5613_; lean_object* v_getLine_5614_; lean_object* v___x_5615_; 
v_stream_5613_ = lean_ctor_get(v_a_5611_, 0);
v_getLine_5614_ = lean_ctor_get(v_stream_5613_, 3);
lean_inc_ref(v_getLine_5614_);
v___x_5615_ = lean_apply_1(v_getLine_5614_, lean_box(0));
if (lean_obj_tag(v___x_5615_) == 0)
{
lean_object* v___x_5617_; uint8_t v_isShared_5618_; uint8_t v_isSharedCheck_5624_; 
v_isSharedCheck_5624_ = !lean_is_exclusive(v___x_5615_);
if (v_isSharedCheck_5624_ == 0)
{
lean_object* v_unused_5625_; 
v_unused_5625_ = lean_ctor_get(v___x_5615_, 0);
lean_dec(v_unused_5625_);
v___x_5617_ = v___x_5615_;
v_isShared_5618_ = v_isSharedCheck_5624_;
goto v_resetjp_5616_;
}
else
{
lean_dec(v___x_5615_);
v___x_5617_ = lean_box(0);
v_isShared_5618_ = v_isSharedCheck_5624_;
goto v_resetjp_5616_;
}
v_resetjp_5616_:
{
lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5622_; 
v___x_5619_ = lean_box(0);
v___x_5620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5620_, 0, v___x_5619_);
lean_ctor_set(v___x_5620_, 1, v_a_5611_);
if (v_isShared_5618_ == 0)
{
lean_ctor_set(v___x_5617_, 0, v___x_5620_);
v___x_5622_ = v___x_5617_;
goto v_reusejp_5621_;
}
else
{
lean_object* v_reuseFailAlloc_5623_; 
v_reuseFailAlloc_5623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5623_, 0, v___x_5620_);
v___x_5622_ = v_reuseFailAlloc_5623_;
goto v_reusejp_5621_;
}
v_reusejp_5621_:
{
return v___x_5622_;
}
}
}
else
{
lean_object* v_a_5626_; lean_object* v___x_5628_; uint8_t v_isShared_5629_; uint8_t v_isSharedCheck_5633_; 
lean_dec_ref(v_a_5611_);
v_a_5626_ = lean_ctor_get(v___x_5615_, 0);
v_isSharedCheck_5633_ = !lean_is_exclusive(v___x_5615_);
if (v_isSharedCheck_5633_ == 0)
{
v___x_5628_ = v___x_5615_;
v_isShared_5629_ = v_isSharedCheck_5633_;
goto v_resetjp_5627_;
}
else
{
lean_inc(v_a_5626_);
lean_dec(v___x_5615_);
v___x_5628_ = lean_box(0);
v_isShared_5629_ = v_isSharedCheck_5633_;
goto v_resetjp_5627_;
}
v_resetjp_5627_:
{
lean_object* v___x_5631_; 
if (v_isShared_5629_ == 0)
{
v___x_5631_ = v___x_5628_;
goto v_reusejp_5630_;
}
else
{
lean_object* v_reuseFailAlloc_5632_; 
v_reuseFailAlloc_5632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5632_, 0, v_a_5626_);
v___x_5631_ = v_reuseFailAlloc_5632_;
goto v_reusejp_5630_;
}
v_reusejp_5630_:
{
return v___x_5631_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseMdata___boxed(lean_object* v_a_5634_, lean_object* v_a_5635_){
_start:
{
lean_object* v_res_5636_; 
v_res_5636_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseMdata(v_a_5634_);
return v_res_5636_;
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseFile(lean_object* v_a_5637_){
_start:
{
lean_object* v___x_5639_; 
v___x_5639_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseMdata(v_a_5637_);
if (lean_obj_tag(v___x_5639_) == 0)
{
lean_object* v_a_5640_; lean_object* v_snd_5641_; lean_object* v___x_5642_; 
v_a_5640_ = lean_ctor_get(v___x_5639_, 0);
lean_inc(v_a_5640_);
lean_dec_ref_known(v___x_5639_, 1);
v_snd_5641_ = lean_ctor_get(v_a_5640_, 1);
lean_inc(v_snd_5641_);
lean_dec(v_a_5640_);
v___x_5642_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseItems_go(v_snd_5641_);
return v___x_5642_;
}
else
{
return v___x_5639_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanExport_Parse_0__LeanExport_Parse_parseFile___boxed(lean_object* v_a_5643_, lean_object* v_a_5644_){
_start:
{
lean_object* v_res_5645_; 
v_res_5645_ = l___private_LeanExport_Parse_0__LeanExport_Parse_parseFile(v_a_5643_);
return v_res_5645_;
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream(lean_object* v_stream_5646_){
_start:
{
lean_object* v___x_5648_; lean_object* v___x_5649_; 
v___x_5648_ = lean_alloc_closure((void*)(l___private_LeanExport_Parse_0__LeanExport_Parse_parseFile___boxed), 2, 0);
v___x_5649_ = l___private_LeanExport_Parse_0__LeanExport_Parse_M_run___redArg(v___x_5648_, v_stream_5646_);
if (lean_obj_tag(v___x_5649_) == 0)
{
lean_object* v_a_5650_; lean_object* v___x_5652_; uint8_t v_isShared_5653_; uint8_t v_isSharedCheck_5668_; 
v_a_5650_ = lean_ctor_get(v___x_5649_, 0);
v_isSharedCheck_5668_ = !lean_is_exclusive(v___x_5649_);
if (v_isSharedCheck_5668_ == 0)
{
v___x_5652_ = v___x_5649_;
v_isShared_5653_ = v_isSharedCheck_5668_;
goto v_resetjp_5651_;
}
else
{
lean_inc(v_a_5650_);
lean_dec(v___x_5649_);
v___x_5652_ = lean_box(0);
v_isShared_5653_ = v_isSharedCheck_5668_;
goto v_resetjp_5651_;
}
v_resetjp_5651_:
{
lean_object* v_snd_5654_; lean_object* v___x_5656_; uint8_t v_isShared_5657_; uint8_t v_isSharedCheck_5666_; 
v_snd_5654_ = lean_ctor_get(v_a_5650_, 1);
v_isSharedCheck_5666_ = !lean_is_exclusive(v_a_5650_);
if (v_isSharedCheck_5666_ == 0)
{
lean_object* v_unused_5667_; 
v_unused_5667_ = lean_ctor_get(v_a_5650_, 0);
lean_dec(v_unused_5667_);
v___x_5656_ = v_a_5650_;
v_isShared_5657_ = v_isSharedCheck_5666_;
goto v_resetjp_5655_;
}
else
{
lean_inc(v_snd_5654_);
lean_dec(v_a_5650_);
v___x_5656_ = lean_box(0);
v_isShared_5657_ = v_isSharedCheck_5666_;
goto v_resetjp_5655_;
}
v_resetjp_5655_:
{
lean_object* v_constMap_5658_; lean_object* v_constOrder_5659_; lean_object* v___x_5661_; 
v_constMap_5658_ = lean_ctor_get(v_snd_5654_, 5);
lean_inc_ref(v_constMap_5658_);
v_constOrder_5659_ = lean_ctor_get(v_snd_5654_, 6);
lean_inc_ref(v_constOrder_5659_);
lean_dec(v_snd_5654_);
if (v_isShared_5657_ == 0)
{
lean_ctor_set(v___x_5656_, 1, v_constOrder_5659_);
lean_ctor_set(v___x_5656_, 0, v_constMap_5658_);
v___x_5661_ = v___x_5656_;
goto v_reusejp_5660_;
}
else
{
lean_object* v_reuseFailAlloc_5665_; 
v_reuseFailAlloc_5665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5665_, 0, v_constMap_5658_);
lean_ctor_set(v_reuseFailAlloc_5665_, 1, v_constOrder_5659_);
v___x_5661_ = v_reuseFailAlloc_5665_;
goto v_reusejp_5660_;
}
v_reusejp_5660_:
{
lean_object* v___x_5663_; 
if (v_isShared_5653_ == 0)
{
lean_ctor_set(v___x_5652_, 0, v___x_5661_);
v___x_5663_ = v___x_5652_;
goto v_reusejp_5662_;
}
else
{
lean_object* v_reuseFailAlloc_5664_; 
v_reuseFailAlloc_5664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5664_, 0, v___x_5661_);
v___x_5663_ = v_reuseFailAlloc_5664_;
goto v_reusejp_5662_;
}
v_reusejp_5662_:
{
return v___x_5663_;
}
}
}
}
}
else
{
lean_object* v_a_5669_; lean_object* v___x_5671_; uint8_t v_isShared_5672_; uint8_t v_isSharedCheck_5676_; 
v_a_5669_ = lean_ctor_get(v___x_5649_, 0);
v_isSharedCheck_5676_ = !lean_is_exclusive(v___x_5649_);
if (v_isSharedCheck_5676_ == 0)
{
v___x_5671_ = v___x_5649_;
v_isShared_5672_ = v_isSharedCheck_5676_;
goto v_resetjp_5670_;
}
else
{
lean_inc(v_a_5669_);
lean_dec(v___x_5649_);
v___x_5671_ = lean_box(0);
v_isShared_5672_ = v_isSharedCheck_5676_;
goto v_resetjp_5670_;
}
v_resetjp_5670_:
{
lean_object* v___x_5674_; 
if (v_isShared_5672_ == 0)
{
v___x_5674_ = v___x_5671_;
goto v_reusejp_5673_;
}
else
{
lean_object* v_reuseFailAlloc_5675_; 
v_reuseFailAlloc_5675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5675_, 0, v_a_5669_);
v___x_5674_ = v_reuseFailAlloc_5675_;
goto v_reusejp_5673_;
}
v_reusejp_5673_:
{
return v___x_5674_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LeanExport_parseStream___boxed(lean_object* v_stream_5677_, lean_object* v_a_5678_){
_start:
{
lean_object* v_res_5679_; 
v_res_5679_ = l_LeanExport_parseStream(v_stream_5677_);
return v_res_5679_;
}
}
lean_object* runtime_initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* runtime_initialize_Lean_Declaration(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Parsec_String(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json_Parser(uint8_t builtin);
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
res = runtime_initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_LeanExport_instInhabitedExportedEnv_default = _init_l_LeanExport_instInhabitedExportedEnv_default();
lean_mark_persistent(l_LeanExport_instInhabitedExportedEnv_default);
l_LeanExport_instInhabitedExportedEnv = _init_l_LeanExport_instInhabitedExportedEnv();
lean_mark_persistent(l_LeanExport_instInhabitedExportedEnv);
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
lean_object* initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Std_Internal_Parsec_String(uint8_t builtin);
lean_object* initialize_Lean_Data_Json_Parser(uint8_t builtin);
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
res = initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Parsec_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json_Parser(builtin);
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
