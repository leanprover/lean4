// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.LRAT.Cert
// Imports: public import Std.Tactic.BVDecide.LRAT.Checker public import Lean.CoreM public import Std.Tactic.BVDecide.Syntax import Lean.Meta.Tactic.BVDecide.LRAT.Trim import Std.Tactic.BVDecide.LRAT.Parser import Lean.Meta.Tactic.BVDecide.External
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instToExprNat;
lean_object* l_Lean_instToExprArrayOfToLevel___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instToExprProdOfToLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instToExprInt;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_readBinFile(lean_object*);
struct lean_results_1 l_Std_Tactic_BVDecide_LRAT_parseLRATProof(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_io_mono_nanos_now();
struct lean_results_1 l_IO_lazyPure___redArg(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LRAT_trim(lean_object*);
lean_object* l_Std_Tactic_BVDecide_LRAT_lratProofToString(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Internal_Sat_CNF_dimacs(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_External_satQuery(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_put_str(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_flush(lean_object*);
lean_object* lean_io_create_tempfile();
lean_object* lean_io_remove_file(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LRAT"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Action"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "addEmpty"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(93, 190, 57, 97, 43, 82, 204, 195)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(252, 170, 87, 126, 210, 40, 34, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__16_value),LEAN_SCALAR_PTR_LITERAL(104, 109, 74, 91, 62, 109, 218, 23)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__19;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toArray"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__21_value),LEAN_SCALAR_PTR_LITERAL(225, 54, 189, 64, 249, 49, 198, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__22_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__25_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__28_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__29_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__28_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__29_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "addRup"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__32 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__32_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(93, 190, 57, 97, 43, 82, 204, 195)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(252, 170, 87, 126, 210, 40, 34, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__32_value),LEAN_SCALAR_PTR_LITERAL(165, 250, 224, 102, 206, 35, 100, 254)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__34;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "addRat"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__38 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__38_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(93, 190, 57, 97, 43, 82, 204, 195)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(252, 170, 87, 126, 210, 40, 34, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__38_value),LEAN_SCALAR_PTR_LITERAL(126, 188, 16, 206, 14, 241, 53, 87)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__40;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__41 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__41_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__41_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__42 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__42_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__43;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__44 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__44_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__45 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__45_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__46_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__44_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__46_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__45_value),LEAN_SCALAR_PTR_LITERAL(117, 121, 37, 123, 104, 28, 189, 89)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__46 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__46_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__47;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__48;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__44_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__49 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__49_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__50;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__52;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__53;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__54 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__54_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__55_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__41_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__55_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__54_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__55 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__55_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__56_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__56;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__57 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__57_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__58_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__41_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__58_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__57_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__58 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__58_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__59_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__59;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "del"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__60 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__60_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(93, 190, 57, 97, 43, 82, 204, 195)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(252, 170, 87, 126, 210, 40, 34, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__60_value),LEAN_SCALAR_PTR_LITERAL(104, 230, 17, 1, 168, 25, 208, 83)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__62_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__62;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "IntAction"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(93, 190, 57, 97, 43, 82, 204, 195)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__3_value),LEAN_SCALAR_PTR_LITERAL(90, 57, 146, 191, 99, 77, 0, 56)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__6;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Trimming LRAT proof"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Parsing LRAT file"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__6___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sat"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__2_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__3_value),LEAN_SCALAR_PTR_LITERAL(174, 199, 37, 233, 64, 174, 173, 134)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "LRAT proof has "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__8_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = " steps after trimming"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__9 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__9_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = " steps before trimming"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__10 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__10_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "SAT solver produced invalid LRAT: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__11 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Running SAT solver"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Obtaining LRAT certificate"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Serializing SAT problem to DIMACS file"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_runExternal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_runExternal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___closed__1_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_runExternal___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_runExternal___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2));
v___x_8_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__1));
v___x_9_ = l_Lean_mkConst(v___x_8_, v___x_7_);
return v___x_9_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__6(void){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_13_ = lean_box(0);
v___x_14_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__5));
v___x_15_ = l_Lean_mkConst(v___x_14_, v___x_13_);
return v___x_15_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__7(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v_beta_18_; 
v___x_16_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__6);
v___x_17_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3);
v_beta_18_ = l_Lean_Expr_app___override(v___x_17_, v___x_16_);
return v_beta_18_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10(void){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v_alpha_24_; 
v___x_22_ = lean_box(0);
v___x_23_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__9));
v_alpha_24_ = l_Lean_mkConst(v___x_23_, v___x_22_);
return v_alpha_24_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__19(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18));
v___x_42_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__17));
v___x_43_ = l_Lean_mkConst(v___x_42_, v___x_41_);
return v___x_43_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2));
v___x_50_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__22));
v___x_51_ = l_Lean_mkConst(v___x_50_, v___x_49_);
return v___x_51_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2));
v___x_57_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__25));
v___x_58_ = l_Lean_mkConst(v___x_57_, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27(void){
_start:
{
lean_object* v_alpha_59_; lean_object* v___x_60_; lean_object* v_nil_61_; 
v_alpha_59_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10);
v___x_60_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26);
v_nil_61_ = l_Lean_Expr_app___override(v___x_60_, v_alpha_59_);
return v_nil_61_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_66_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__2));
v___x_67_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__29));
v___x_68_ = l_Lean_mkConst(v___x_67_, v___x_66_);
return v___x_68_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31(void){
_start:
{
lean_object* v_alpha_69_; lean_object* v___x_70_; lean_object* v_cons_71_; 
v_alpha_69_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10);
v___x_70_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30);
v_cons_71_ = l_Lean_Expr_app___override(v___x_70_, v_alpha_69_);
return v_cons_71_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__34(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_80_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18));
v___x_81_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__33));
v___x_82_ = l_Lean_mkConst(v___x_81_, v___x_80_);
return v___x_82_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v_type_85_; 
v___x_83_ = lean_box(0);
v___x_84_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__5));
v_type_85_ = l_Lean_Expr_const___override(v___x_84_, v___x_83_);
return v_type_85_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36(void){
_start:
{
lean_object* v_type_86_; lean_object* v___x_87_; lean_object* v_nil_88_; 
v_type_86_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35);
v___x_87_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26);
v_nil_88_ = l_Lean_Expr_app___override(v___x_87_, v_type_86_);
return v_nil_88_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37(void){
_start:
{
lean_object* v_type_89_; lean_object* v___x_90_; lean_object* v_cons_91_; 
v_type_89_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35);
v___x_90_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30);
v_cons_91_ = l_Lean_Expr_app___override(v___x_90_, v_type_89_);
return v_cons_91_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__40(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18));
v___x_101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__39));
v___x_102_ = l_Lean_mkConst(v___x_101_, v___x_100_);
return v___x_102_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__43(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v_00_u03b2Type_108_; 
v___x_106_ = lean_box(0);
v___x_107_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__42));
v_00_u03b2Type_108_ = l_Lean_mkConst(v___x_107_, v___x_106_);
return v_00_u03b2Type_108_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__47(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_114_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18));
v___x_115_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__46));
v___x_116_ = l_Lean_mkConst(v___x_115_, v___x_114_);
return v___x_116_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__48(void){
_start:
{
lean_object* v_alpha_117_; lean_object* v___x_118_; lean_object* v_00_u03b2Type_119_; 
v_alpha_117_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10);
v___x_118_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__3);
v_00_u03b2Type_119_ = l_Lean_Expr_app___override(v___x_118_, v_alpha_117_);
return v_00_u03b2Type_119_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__50(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_122_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18));
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__49));
v___x_124_ = l_Lean_mkConst(v___x_123_, v___x_122_);
return v___x_124_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51(void){
_start:
{
lean_object* v_00_u03b2Type_125_; lean_object* v_alpha_126_; lean_object* v___x_127_; lean_object* v_type_128_; 
v_00_u03b2Type_125_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__48, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__48_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__48);
v_alpha_126_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10);
v___x_127_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__50, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__50_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__50);
v_type_128_ = l_Lean_mkAppB(v___x_127_, v_alpha_126_, v_00_u03b2Type_125_);
return v_type_128_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__52(void){
_start:
{
lean_object* v_type_129_; lean_object* v___x_130_; lean_object* v_nil_131_; 
v_type_129_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51);
v___x_130_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__26);
v_nil_131_ = l_Lean_Expr_app___override(v___x_130_, v_type_129_);
return v_nil_131_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__53(void){
_start:
{
lean_object* v_type_132_; lean_object* v___x_133_; lean_object* v_cons_134_; 
v_type_132_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51);
v___x_133_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__30);
v_cons_134_ = l_Lean_Expr_app___override(v___x_133_, v_type_132_);
return v_cons_134_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__56(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = lean_box(0);
v___x_140_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__55));
v___x_141_ = l_Lean_mkConst(v___x_140_, v___x_139_);
return v___x_141_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__59(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = lean_box(0);
v___x_147_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__58));
v___x_148_ = l_Lean_mkConst(v___x_147_, v___x_146_);
return v___x_148_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__62(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__18));
v___x_158_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__61));
v___x_159_ = l_Lean_mkConst(v___x_158_, v___x_157_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0(lean_object* v___x_160_, lean_object* v___x_161_, lean_object* v___x_162_, lean_object* v_action_163_){
_start:
{
lean_object* v_beta_164_; lean_object* v_alpha_165_; 
v_beta_164_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__7, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__7_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__7);
v_alpha_165_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__10);
switch(lean_ptr_tag(v_action_163_))
{
case 0:
{
lean_object* v_id_166_; lean_object* v_rupHints_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v_nil_171_; lean_object* v_cons_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
lean_dec_ref(v___x_162_);
lean_dec_ref(v___x_161_);
v_id_166_ = lean_ctor_get(v_action_163_, 0);
lean_inc(v_id_166_);
v_rupHints_167_ = lean_ctor_get(v_action_163_, 1);
lean_inc_ref(v_rupHints_167_);
lean_dec_ref_known(v_action_163_, 2);
v___x_168_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__19, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__19_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__19);
v___x_169_ = l_Lean_mkNatLit(v_id_166_);
v___x_170_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23);
v_nil_171_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27);
v_cons_172_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31);
v___x_173_ = lean_array_to_list(v_rupHints_167_);
v___x_174_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_160_, v_nil_171_, v_cons_172_, v___x_173_);
v___x_175_ = l_Lean_mkAppB(v___x_170_, v_alpha_165_, v___x_174_);
v___x_176_ = l_Lean_mkApp4(v___x_168_, v_beta_164_, v_alpha_165_, v___x_169_, v___x_175_);
return v___x_176_;
}
case 1:
{
lean_object* v_id_177_; lean_object* v_c_178_; lean_object* v_rupHints_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v_type_182_; lean_object* v___x_183_; lean_object* v_nil_184_; lean_object* v_cons_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v_nil_189_; lean_object* v_cons_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
lean_dec_ref(v___x_162_);
v_id_177_ = lean_ctor_get(v_action_163_, 0);
lean_inc(v_id_177_);
v_c_178_ = lean_ctor_get(v_action_163_, 1);
lean_inc(v_c_178_);
v_rupHints_179_ = lean_ctor_get(v_action_163_, 2);
lean_inc_ref(v_rupHints_179_);
lean_dec_ref_known(v_action_163_, 3);
v___x_180_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__34, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__34_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__34);
v___x_181_ = l_Lean_mkNatLit(v_id_177_);
v_type_182_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35);
v___x_183_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23);
v_nil_184_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36);
v_cons_185_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37);
v___x_186_ = lean_array_to_list(v_c_178_);
v___x_187_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_161_, v_nil_184_, v_cons_185_, v___x_186_);
v___x_188_ = l_Lean_mkAppB(v___x_183_, v_type_182_, v___x_187_);
v_nil_189_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27);
v_cons_190_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31);
v___x_191_ = lean_array_to_list(v_rupHints_179_);
v___x_192_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_160_, v_nil_189_, v_cons_190_, v___x_191_);
v___x_193_ = l_Lean_mkAppB(v___x_183_, v_alpha_165_, v___x_192_);
v___x_194_ = l_Lean_mkApp5(v___x_180_, v_beta_164_, v_alpha_165_, v___x_181_, v___x_188_, v___x_193_);
return v___x_194_;
}
case 2:
{
lean_object* v_id_195_; lean_object* v_c_196_; lean_object* v_pivot_197_; lean_object* v_rupHints_198_; lean_object* v_ratHints_199_; lean_object* v___x_200_; lean_object* v_fst_201_; lean_object* v_snd_202_; lean_object* v_type_203_; lean_object* v_nil_204_; lean_object* v_cons_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v_00_u03b2Type_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___y_215_; uint8_t v___x_229_; 
v_id_195_ = lean_ctor_get(v_action_163_, 0);
lean_inc(v_id_195_);
v_c_196_ = lean_ctor_get(v_action_163_, 1);
lean_inc(v_c_196_);
v_pivot_197_ = lean_ctor_get(v_action_163_, 2);
lean_inc_ref(v_pivot_197_);
v_rupHints_198_ = lean_ctor_get(v_action_163_, 3);
lean_inc_ref(v_rupHints_198_);
v_ratHints_199_ = lean_ctor_get(v_action_163_, 4);
lean_inc_ref(v_ratHints_199_);
lean_dec_ref_known(v_action_163_, 5);
v___x_200_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23);
v_fst_201_ = lean_ctor_get(v_pivot_197_, 0);
lean_inc(v_fst_201_);
v_snd_202_ = lean_ctor_get(v_pivot_197_, 1);
lean_inc(v_snd_202_);
lean_dec_ref(v_pivot_197_);
v_type_203_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__35);
v_nil_204_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__36);
v_cons_205_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__37);
v___x_206_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__40, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__40_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__40);
v___x_207_ = l_Lean_mkNatLit(v_id_195_);
v___x_208_ = lean_array_to_list(v_c_196_);
v___x_209_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_161_, v_nil_204_, v_cons_205_, v___x_208_);
v___x_210_ = l_Lean_mkAppB(v___x_200_, v_type_203_, v___x_209_);
v_00_u03b2Type_211_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__43, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__43_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__43);
v___x_212_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__47, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__47_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__47);
v___x_213_ = l_Lean_mkNatLit(v_fst_201_);
v___x_229_ = lean_unbox(v_snd_202_);
lean_dec(v_snd_202_);
if (v___x_229_ == 0)
{
lean_object* v___x_230_; 
v___x_230_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__56, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__56_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__56);
v___y_215_ = v___x_230_;
goto v___jp_214_;
}
else
{
lean_object* v___x_231_; 
v___x_231_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__59, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__59_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__59);
v___y_215_ = v___x_231_;
goto v___jp_214_;
}
v___jp_214_:
{
lean_object* v___x_216_; lean_object* v_nil_217_; lean_object* v_cons_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v_type_222_; lean_object* v_nil_223_; lean_object* v_cons_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
lean_inc_ref(v___y_215_);
v___x_216_ = l_Lean_mkApp4(v___x_212_, v_alpha_165_, v_00_u03b2Type_211_, v___x_213_, v___y_215_);
v_nil_217_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27);
v_cons_218_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31);
v___x_219_ = lean_array_to_list(v_rupHints_198_);
v___x_220_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_160_, v_nil_217_, v_cons_218_, v___x_219_);
v___x_221_ = l_Lean_mkAppB(v___x_200_, v_alpha_165_, v___x_220_);
v_type_222_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__51);
v_nil_223_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__52, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__52_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__52);
v_cons_224_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__53, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__53_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__53);
v___x_225_ = lean_array_to_list(v_ratHints_199_);
v___x_226_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_162_, v_nil_223_, v_cons_224_, v___x_225_);
v___x_227_ = l_Lean_mkAppB(v___x_200_, v_type_222_, v___x_226_);
v___x_228_ = l_Lean_mkApp7(v___x_206_, v_beta_164_, v_alpha_165_, v___x_207_, v___x_210_, v___x_216_, v___x_221_, v___x_227_);
return v___x_228_;
}
}
case 3:
{
lean_object* v_ids_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v_nil_235_; lean_object* v_cons_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
lean_dec_ref(v___x_162_);
lean_dec_ref(v___x_161_);
v_ids_232_ = lean_ctor_get(v_action_163_, 0);
lean_inc_ref(v_ids_232_);
lean_dec_ref_known(v_action_163_, 1);
v___x_233_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__62, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__62_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__62);
v___x_234_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__23);
v_nil_235_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__27);
v_cons_236_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0___closed__31);
v___x_237_ = lean_array_to_list(v_ids_232_);
v___x_238_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_160_, v_nil_235_, v_cons_236_, v___x_237_);
v___x_239_ = l_Lean_mkAppB(v___x_234_, v_alpha_165_, v___x_238_);
v___x_240_ = l_Lean_mkApp3(v___x_233_, v_beta_164_, v_alpha_165_, v___x_239_);
return v___x_240_;
}
default: LEAN_UNREACHABLE();
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__0(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_241_ = l_Lean_instToExprNat;
v___x_242_ = lean_box(0);
v___x_243_ = l_Lean_instToExprArrayOfToLevel___redArg(v___x_242_, v___x_241_);
return v___x_243_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__1(void){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_244_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__0);
v___x_245_ = l_Lean_instToExprNat;
v___x_246_ = lean_box(0);
v___x_247_ = l_Lean_instToExprProdOfToLevel___redArg(v___x_246_, v___x_246_, v___x_245_, v___x_244_);
return v___x_247_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__2(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___f_251_; 
v___x_248_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__1);
v___x_249_ = l_Lean_instToExprInt;
v___x_250_ = l_Lean_instToExprNat;
v___f_251_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0), 4, 3);
lean_closure_set(v___f_251_, 0, v___x_250_);
lean_closure_set(v___f_251_, 1, v___x_249_);
lean_closure_set(v___f_251_, 2, v___x_248_);
return v___f_251_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__5(void){
_start:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_259_ = lean_box(0);
v___x_260_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__4));
v___x_261_ = l_Lean_mkConst(v___x_260_, v___x_259_);
return v___x_261_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__6(void){
_start:
{
lean_object* v___x_262_; lean_object* v___f_263_; lean_object* v___x_264_; 
v___x_262_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__5, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__5_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__5);
v___f_263_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__2);
v___x_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_264_, 0, v___f_263_);
lean_ctor_set(v___x_264_, 1, v___x_262_);
return v___x_264_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction(void){
_start:
{
lean_object* v___x_265_; 
v___x_265_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___closed__6);
return v___x_265_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_266_ = lean_unsigned_to_nat(32u);
v___x_267_ = lean_mk_empty_array_with_capacity(v___x_266_);
v___x_268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_268_, 0, v___x_267_);
return v___x_268_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_269_ = ((size_t)5ULL);
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = lean_unsigned_to_nat(32u);
v___x_272_ = lean_mk_empty_array_with_capacity(v___x_271_);
v___x_273_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__0);
v___x_274_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_274_, 0, v___x_273_);
lean_ctor_set(v___x_274_, 1, v___x_272_);
lean_ctor_set(v___x_274_, 2, v___x_270_);
lean_ctor_set(v___x_274_, 3, v___x_270_);
lean_ctor_set_usize(v___x_274_, 4, v___x_269_);
return v___x_274_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(lean_object* v___y_275_){
_start:
{
lean_object* v___x_277_; lean_object* v_traceState_278_; lean_object* v_traces_279_; lean_object* v___x_280_; lean_object* v_traceState_281_; lean_object* v_env_282_; lean_object* v_nextMacroScope_283_; lean_object* v_ngen_284_; lean_object* v_auxDeclNGen_285_; lean_object* v_cache_286_; lean_object* v_recordedDeps_287_; lean_object* v_messages_288_; lean_object* v_infoState_289_; lean_object* v_snapshotTasks_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_309_; 
v___x_277_ = lean_st_ref_get(v___y_275_);
v_traceState_278_ = lean_ctor_get(v___x_277_, 4);
lean_inc_ref(v_traceState_278_);
lean_dec(v___x_277_);
v_traces_279_ = lean_ctor_get(v_traceState_278_, 0);
lean_inc_ref(v_traces_279_);
lean_dec_ref(v_traceState_278_);
v___x_280_ = lean_st_ref_take(v___y_275_);
v_traceState_281_ = lean_ctor_get(v___x_280_, 4);
v_env_282_ = lean_ctor_get(v___x_280_, 0);
v_nextMacroScope_283_ = lean_ctor_get(v___x_280_, 1);
v_ngen_284_ = lean_ctor_get(v___x_280_, 2);
v_auxDeclNGen_285_ = lean_ctor_get(v___x_280_, 3);
v_cache_286_ = lean_ctor_get(v___x_280_, 5);
v_recordedDeps_287_ = lean_ctor_get(v___x_280_, 6);
v_messages_288_ = lean_ctor_get(v___x_280_, 7);
v_infoState_289_ = lean_ctor_get(v___x_280_, 8);
v_snapshotTasks_290_ = lean_ctor_get(v___x_280_, 9);
v_isSharedCheck_309_ = !lean_is_exclusive(v___x_280_);
if (v_isSharedCheck_309_ == 0)
{
v___x_292_ = v___x_280_;
v_isShared_293_ = v_isSharedCheck_309_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_snapshotTasks_290_);
lean_inc(v_infoState_289_);
lean_inc(v_messages_288_);
lean_inc(v_recordedDeps_287_);
lean_inc(v_cache_286_);
lean_inc(v_traceState_281_);
lean_inc(v_auxDeclNGen_285_);
lean_inc(v_ngen_284_);
lean_inc(v_nextMacroScope_283_);
lean_inc(v_env_282_);
lean_dec(v___x_280_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_309_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
uint64_t v_tid_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_307_; 
v_tid_294_ = lean_ctor_get_uint64(v_traceState_281_, sizeof(void*)*1);
v_isSharedCheck_307_ = !lean_is_exclusive(v_traceState_281_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; 
v_unused_308_ = lean_ctor_get(v_traceState_281_, 0);
lean_dec(v_unused_308_);
v___x_296_ = v_traceState_281_;
v_isShared_297_ = v_isSharedCheck_307_;
goto v_resetjp_295_;
}
else
{
lean_dec(v_traceState_281_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_307_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; lean_object* v___x_300_; 
v___x_298_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___closed__1);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 0, v___x_298_);
v___x_300_ = v___x_296_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_298_);
lean_ctor_set_uint64(v_reuseFailAlloc_306_, sizeof(void*)*1, v_tid_294_);
v___x_300_ = v_reuseFailAlloc_306_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_302_; 
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 4, v___x_300_);
v___x_302_ = v___x_292_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_env_282_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_nextMacroScope_283_);
lean_ctor_set(v_reuseFailAlloc_305_, 2, v_ngen_284_);
lean_ctor_set(v_reuseFailAlloc_305_, 3, v_auxDeclNGen_285_);
lean_ctor_set(v_reuseFailAlloc_305_, 4, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_305_, 5, v_cache_286_);
lean_ctor_set(v_reuseFailAlloc_305_, 6, v_recordedDeps_287_);
lean_ctor_set(v_reuseFailAlloc_305_, 7, v_messages_288_);
lean_ctor_set(v_reuseFailAlloc_305_, 8, v_infoState_289_);
lean_ctor_set(v_reuseFailAlloc_305_, 9, v_snapshotTasks_290_);
v___x_302_ = v_reuseFailAlloc_305_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_303_; uint8_t v_tag_304_; 
v___x_303_ = lean_st_ref_put(v___y_275_, v___x_302_);
v_tag_304_ = 0;
struct lean_results_1 _res = {v_traces_279_, v_tag_304_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg___boxed(lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(v___y_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v___y_310_);
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1(lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(v___y_314_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___boxed(lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1(v___y_318_, v___y_319_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
return v_res_321_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(lean_object* v_opts_322_, lean_object* v_opt_323_){
_start:
{
lean_object* v_name_324_; lean_object* v_defValue_325_; lean_object* v_map_326_; lean_object* v___x_327_; 
v_name_324_ = lean_ctor_get(v_opt_323_, 0);
v_defValue_325_ = lean_ctor_get(v_opt_323_, 1);
v_map_326_ = lean_ctor_get(v_opts_322_, 0);
v___x_327_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_326_, v_name_324_);
if (!lean_is_scalar(v___x_327_))
{
lean_object* v_val_329_; 
v_val_329_ = lean_ctor_get(v___x_327_, 0);
lean_inc(v_val_329_);
lean_dec_ref_known(v___x_327_, 1);
if (lean_obj_tag(v_val_329_) == 1)
{
uint8_t v_v_330_; 
v_v_330_ = lean_ctor_get_uint8(v_val_329_, 0);
lean_dec_ref_known(v_val_329_, 0);
return v_v_330_;
}
else
{
uint8_t v___x_331_; 
lean_dec(v_val_329_);
v___x_331_ = lean_unbox(v_defValue_325_);
return v___x_331_;
}
}
else
{
uint8_t v___x_328_; 
v___x_328_ = lean_unbox(v_defValue_325_);
return v___x_328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2___boxed(lean_object* v_opts_332_, lean_object* v_opt_333_){
_start:
{
uint8_t v_res_334_; lean_object* v_r_335_; 
v_res_334_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_332_, v_opt_333_);
lean_dec_ref(v_opt_333_);
lean_dec_ref(v_opts_332_);
v_r_335_ = lean_box(v_res_334_);
return v_r_335_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(lean_object* v_e_336_){
_start:
{
if (lean_ptr_tag(v_e_336_) == 0)
{
lean_object* v_a_338_; lean_object* v___x_339_; uint8_t v_tag_340_; 
v_a_338_ = lean_ctor_get(v_e_336_, 0);
lean_inc(v_a_338_);
lean_dec_ref_known(v_e_336_, 1);
v___x_339_ = lean_mk_io_user_error(v_a_338_);
v_tag_340_ = 1;
struct lean_results_1 _res = {v___x_339_, v_tag_340_};
return _res;
}
else
{
lean_object* v_a_341_; uint8_t v_tag_342_; 
v_a_341_ = lean_ctor_get(v_e_336_, 0);
lean_inc(v_a_341_);
lean_dec_ref_known(v_e_336_, 1);
v_tag_342_ = 0;
struct lean_results_1 _res = {v_a_341_, v_tag_342_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg___boxed(lean_object* v_e_343_, lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(v_e_343_);
v_res_345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_345_, 0, _res.v0);
}
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4(lean_object* v_00_u03b1_346_, lean_object* v_e_347_){
_start:
{
return l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(v_e_347_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___boxed(lean_object* v_00_u03b1_351_, lean_object* v_e_352_, lean_object* v_a_353_){
_start:
{
lean_object* v_res_354_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4(v_00_u03b1_351_, v_e_352_);
v_res_354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_354_, 0, _res.v0);
}
return v_res_354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0(lean_object* v_x_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
lean_object* v___x_364_; uint8_t v_tag_365_; 
v___x_364_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___closed__2));
v_tag_365_ = 0;
struct lean_results_1 _res = {v___x_364_, v_tag_365_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0___boxed(lean_object* v_x_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__0(v_x_366_, v___y_367_, v___y_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec_ref(v_x_366_);
return v_res_370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1(lean_object* v_x_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
lean_object* v___x_380_; uint8_t v_tag_381_; 
v___x_380_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___closed__2));
v_tag_381_ = 0;
struct lean_results_1 _res = {v___x_380_, v_tag_381_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1___boxed(lean_object* v_x_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__1(v_x_382_, v___y_383_, v___y_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec_ref(v_x_382_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__2(lean_object* v_a_387_, lean_object* v_x_388_){
_start:
{
return l_Std_Tactic_BVDecide_LRAT_parseLRATProof(v_a_387_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__2___boxed(lean_object* v_a_391_, lean_object* v_x_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__2(v_a_391_, v_x_392_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
return v_res_393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__3(lean_object* v_a_394_, lean_object* v_x_395_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_LRAT_trim(v_a_394_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__3___boxed(lean_object* v_a_398_, lean_object* v_x_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__3(v_a_398_, v_x_399_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
lean_dec_ref(v_a_398_);
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(lean_object* v_x_401_){
_start:
{
if (lean_ptr_tag(v_x_401_) == 0)
{
lean_object* v_a_403_; uint8_t v_tag_404_; 
v_a_403_ = lean_ctor_get(v_x_401_, 0);
v_tag_404_ = 1;
lean_inc(v_a_403_);
struct lean_results_1 _res = {v_a_403_, v_tag_404_};
return _res;
}
else
{
lean_object* v_a_405_; uint8_t v_tag_406_; 
v_a_405_ = lean_ctor_get(v_x_401_, 0);
v_tag_406_ = 0;
lean_inc(v_a_405_);
struct lean_results_1 _res = {v_a_405_, v_tag_406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg___boxed(lean_object* v_x_407_, lean_object* v___y_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_x_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec_ref(v_x_407_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4_spec__6(size_t v_sz_410_, size_t v_i_411_, lean_object* v_bs_412_){
_start:
{
uint8_t v___x_413_; 
v___x_413_ = lean_usize_dec_lt(v_i_411_, v_sz_410_);
if (v___x_413_ == 0)
{
return v_bs_412_;
}
else
{
lean_object* v_v_414_; lean_object* v_msg_415_; lean_object* v___x_416_; lean_object* v_bs_x27_417_; size_t v___x_418_; size_t v___x_419_; lean_object* v___x_420_; 
v_v_414_ = lean_array_uget_borrowed(v_bs_412_, v_i_411_);
v_msg_415_ = lean_ctor_get(v_v_414_, 1);
lean_inc_ref(v_msg_415_);
v___x_416_ = lean_unsigned_to_nat(0u);
v_bs_x27_417_ = lean_array_uset(v_bs_412_, v_i_411_, v___x_416_);
v___x_418_ = ((size_t)1ULL);
v___x_419_ = lean_usize_add(v_i_411_, v___x_418_);
v___x_420_ = lean_array_uset(v_bs_x27_417_, v_i_411_, v_msg_415_);
v_i_411_ = v___x_419_;
v_bs_412_ = v___x_420_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4_spec__6___boxed(lean_object* v_sz_422_, lean_object* v_i_423_, lean_object* v_bs_424_){
_start:
{
size_t v_sz_boxed_425_; size_t v_i_boxed_426_; lean_object* v_res_427_; 
v_sz_boxed_425_ = lean_unbox_usize(v_sz_422_);
lean_dec(v_sz_422_);
v_i_boxed_426_ = lean_unbox_usize(v_i_423_);
lean_dec(v_i_423_);
v_res_427_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4_spec__6(v_sz_boxed_425_, v_i_boxed_426_, v_bs_424_);
return v_res_427_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_428_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_429_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__0);
v___x_430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
return v___x_430_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1);
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
lean_ctor_set(v___x_433_, 2, v___x_432_);
lean_ctor_set(v___x_433_, 3, v___x_432_);
lean_ctor_set(v___x_433_, 4, v___x_431_);
lean_ctor_set(v___x_433_, 5, v___x_431_);
lean_ctor_set(v___x_433_, 6, v___x_431_);
lean_ctor_set(v___x_433_, 7, v___x_431_);
lean_ctor_set(v___x_433_, 8, v___x_431_);
lean_ctor_set(v___x_433_, 9, v___x_431_);
lean_ctor_set(v___x_433_, 10, v___x_431_);
return v___x_433_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_434_ = lean_unsigned_to_nat(32u);
v___x_435_ = lean_mk_empty_array_with_capacity(v___x_434_);
v___x_436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
return v___x_436_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_437_ = ((size_t)5ULL);
v___x_438_ = lean_unsigned_to_nat(0u);
v___x_439_ = lean_unsigned_to_nat(32u);
v___x_440_ = lean_mk_empty_array_with_capacity(v___x_439_);
v___x_441_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__3);
v___x_442_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_442_, 0, v___x_441_);
lean_ctor_set(v___x_442_, 1, v___x_440_);
lean_ctor_set(v___x_442_, 2, v___x_438_);
lean_ctor_set(v___x_442_, 3, v___x_438_);
lean_ctor_set_usize(v___x_442_, 4, v___x_437_);
return v___x_442_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_443_ = lean_box(1);
v___x_444_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__4);
v___x_445_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__1);
v___x_446_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
lean_ctor_set(v___x_446_, 1, v___x_444_);
lean_ctor_set(v___x_446_, 2, v___x_443_);
return v___x_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0(lean_object* v_msgData_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v___x_451_; lean_object* v_toCold_452_; lean_object* v_env_453_; lean_object* v_options_454_; uint8_t v___x_455_; lean_object* v_env_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; uint8_t v_tag_461_; 
v___x_451_ = lean_st_ref_get(v___y_449_);
v_toCold_452_ = lean_ctor_get(v___y_448_, 0);
v_env_453_ = lean_ctor_get(v___x_451_, 0);
lean_inc_ref(v_env_453_);
lean_dec(v___x_451_);
v_options_454_ = lean_ctor_get(v_toCold_452_, 2);
v___x_455_ = 0;
v_env_456_ = l_Lean_Environment_setRecordingDeps(v_env_453_, v___x_455_);
v___x_457_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__2);
v___x_458_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___closed__5);
lean_inc_ref(v_options_454_);
v___x_459_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_459_, 0, v_env_456_);
lean_ctor_set(v___x_459_, 1, v___x_457_);
lean_ctor_set(v___x_459_, 2, v___x_458_);
lean_ctor_set(v___x_459_, 3, v_options_454_);
v___x_460_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v_msgData_447_);
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0___boxed(lean_object* v_msgData_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
lean_object* v_res_466_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0(v_msgData_462_, v___y_463_, v___y_464_);
v_res_466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_466_, 0, _res.v0);
}
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
return v_res_466_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4(lean_object* v_oldTraces_467_, lean_object* v_data_468_, lean_object* v_ref_469_, lean_object* v_msg_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_toCold_474_; lean_object* v_currRecDepth_475_; lean_object* v_ref_476_; uint16_t v_optionFlags_477_; uint8_t v_suppressElabErrors_478_; uint8_t v_checkDeprecated_479_; uint8_t v_isRecordingDeps_480_; lean_object* v_ref_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v_traceState_484_; lean_object* v_traces_485_; lean_object* v___x_486_; size_t v_sz_487_; size_t v___x_488_; lean_object* v___x_489_; lean_object* v_msg_490_; lean_object* v___y_491_; uint8_t v___y_492_; lean_object* v___x_493_; lean_object* v_traceState_494_; lean_object* v_env_495_; lean_object* v_nextMacroScope_496_; lean_object* v_ngen_497_; lean_object* v_auxDeclNGen_498_; lean_object* v_cache_499_; lean_object* v_recordedDeps_500_; lean_object* v_messages_501_; lean_object* v_infoState_502_; lean_object* v_snapshotTasks_503_; lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_524_; 
v_toCold_474_ = lean_ctor_get(v___y_471_, 0);
v_currRecDepth_475_ = lean_ctor_get(v___y_471_, 1);
v_ref_476_ = lean_ctor_get(v___y_471_, 2);
v_optionFlags_477_ = lean_ctor_get_uint16(v___y_471_, sizeof(void*)*3);
v_suppressElabErrors_478_ = lean_ctor_get_uint8(v___y_471_, sizeof(void*)*3 + 2);
v_checkDeprecated_479_ = lean_ctor_get_uint8(v___y_471_, sizeof(void*)*3 + 3);
v_isRecordingDeps_480_ = lean_ctor_get_uint8(v___y_471_, sizeof(void*)*3 + 4);
v_ref_481_ = l_Lean_replaceRef(v_ref_469_, v_ref_476_);
lean_inc(v_currRecDepth_475_);
lean_inc_ref(v_toCold_474_);
v___x_482_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_482_, 0, v_toCold_474_);
lean_ctor_set(v___x_482_, 1, v_currRecDepth_475_);
lean_ctor_set(v___x_482_, 2, v_ref_481_);
lean_ctor_set_uint16(v___x_482_, sizeof(void*)*3, v_optionFlags_477_);
lean_ctor_set_uint8(v___x_482_, sizeof(void*)*3 + 2, v_suppressElabErrors_478_);
lean_ctor_set_uint8(v___x_482_, sizeof(void*)*3 + 3, v_checkDeprecated_479_);
lean_ctor_set_uint8(v___x_482_, sizeof(void*)*3 + 4, v_isRecordingDeps_480_);
v___x_483_ = lean_st_ref_get(v___y_472_);
v_traceState_484_ = lean_ctor_get(v___x_483_, 4);
lean_inc_ref(v_traceState_484_);
lean_dec(v___x_483_);
v_traces_485_ = lean_ctor_get(v_traceState_484_, 0);
lean_inc_ref(v_traces_485_);
lean_dec_ref(v_traceState_484_);
v___x_486_ = l_Lean_PersistentArray_toArray___redArg(v_traces_485_);
lean_dec_ref(v_traces_485_);
v_sz_487_ = lean_array_size(v___x_486_);
v___x_488_ = ((size_t)0ULL);
v___x_489_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4_spec__6(v_sz_487_, v___x_488_, v___x_486_);
v_msg_490_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_490_, 0, v_data_468_);
lean_ctor_set(v_msg_490_, 1, v_msg_470_);
lean_ctor_set(v_msg_490_, 2, v___x_489_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0(v_msg_490_, v___x_482_, v___y_472_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
lean_dec_ref_known(v___x_482_, 3);
v___x_493_ = lean_st_ref_take(v___y_472_);
v_traceState_494_ = lean_ctor_get(v___x_493_, 4);
v_env_495_ = lean_ctor_get(v___x_493_, 0);
v_nextMacroScope_496_ = lean_ctor_get(v___x_493_, 1);
v_ngen_497_ = lean_ctor_get(v___x_493_, 2);
v_auxDeclNGen_498_ = lean_ctor_get(v___x_493_, 3);
v_cache_499_ = lean_ctor_get(v___x_493_, 5);
v_recordedDeps_500_ = lean_ctor_get(v___x_493_, 6);
v_messages_501_ = lean_ctor_get(v___x_493_, 7);
v_infoState_502_ = lean_ctor_get(v___x_493_, 8);
v_snapshotTasks_503_ = lean_ctor_get(v___x_493_, 9);
v_isSharedCheck_524_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_524_ == 0)
{
v___x_505_ = v___x_493_;
v_isShared_506_ = v_isSharedCheck_524_;
goto v_resetjp_504_;
}
else
{
lean_inc(v_snapshotTasks_503_);
lean_inc(v_infoState_502_);
lean_inc(v_messages_501_);
lean_inc(v_recordedDeps_500_);
lean_inc(v_cache_499_);
lean_inc(v_traceState_494_);
lean_inc(v_auxDeclNGen_498_);
lean_inc(v_ngen_497_);
lean_inc(v_nextMacroScope_496_);
lean_inc(v_env_495_);
lean_dec(v___x_493_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_524_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
uint64_t v_tid_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_522_; 
v_tid_507_ = lean_ctor_get_uint64(v_traceState_494_, sizeof(void*)*1);
v_isSharedCheck_522_ = !lean_is_exclusive(v_traceState_494_);
if (v_isSharedCheck_522_ == 0)
{
lean_object* v_unused_523_; 
v_unused_523_ = lean_ctor_get(v_traceState_494_, 0);
lean_dec(v_unused_523_);
v___x_509_ = v_traceState_494_;
v_isShared_510_ = v_isSharedCheck_522_;
goto v_resetjp_508_;
}
else
{
lean_dec(v_traceState_494_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_522_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_511_ = lean_box(0);
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v_ref_469_);
lean_ctor_set(v___x_512_, 1, v___y_491_);
v___x_513_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_467_, v___x_512_);
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 0, v___x_513_);
v___x_515_ = v___x_509_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_513_);
lean_ctor_set_uint64(v_reuseFailAlloc_521_, sizeof(void*)*1, v_tid_507_);
v___x_515_ = v_reuseFailAlloc_521_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_517_; 
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v___x_515_);
v___x_517_ = v___x_505_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_env_495_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_nextMacroScope_496_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_ngen_497_);
lean_ctor_set(v_reuseFailAlloc_520_, 3, v_auxDeclNGen_498_);
lean_ctor_set(v_reuseFailAlloc_520_, 4, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_520_, 5, v_cache_499_);
lean_ctor_set(v_reuseFailAlloc_520_, 6, v_recordedDeps_500_);
lean_ctor_set(v_reuseFailAlloc_520_, 7, v_messages_501_);
lean_ctor_set(v_reuseFailAlloc_520_, 8, v_infoState_502_);
lean_ctor_set(v_reuseFailAlloc_520_, 9, v_snapshotTasks_503_);
v___x_517_ = v_reuseFailAlloc_520_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; uint8_t v_tag_519_; 
v___x_518_ = lean_st_ref_put(v___y_472_, v___x_517_);
v_tag_519_ = 0;
struct lean_results_1 _res = {v___x_511_, v_tag_519_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4___boxed(lean_object* v_oldTraces_525_, lean_object* v_data_526_, lean_object* v_ref_527_, lean_object* v_msg_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_){
_start:
{
lean_object* v_res_532_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4(v_oldTraces_525_, v_data_526_, v_ref_527_, v_msg_528_, v___y_529_, v___y_530_);
v_res_532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_532_, 0, _res.v0);
}
lean_dec(v___y_530_);
lean_dec_ref(v___y_529_);
return v_res_532_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__6(lean_object* v_e_533_){
_start:
{
if (lean_ptr_tag(v_e_533_) == 0)
{
uint8_t v___x_534_; 
v___x_534_ = 2;
return v___x_534_;
}
else
{
uint8_t v___x_535_; 
v___x_535_ = 0;
return v___x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__6___boxed(lean_object* v_e_536_){
_start:
{
uint8_t v_res_537_; lean_object* v_r_538_; 
v_res_537_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__6(v_e_536_);
lean_dec_ref(v_e_536_);
v_r_538_ = lean_box(v_res_537_);
return v_r_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(lean_object* v_opts_539_, lean_object* v_opt_540_){
_start:
{
lean_object* v_name_541_; lean_object* v_defValue_542_; lean_object* v_map_543_; lean_object* v___x_544_; 
v_name_541_ = lean_ctor_get(v_opt_540_, 0);
v_defValue_542_ = lean_ctor_get(v_opt_540_, 1);
v_map_543_ = lean_ctor_get(v_opts_539_, 0);
v___x_544_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_543_, v_name_541_);
if (!lean_is_scalar(v___x_544_))
{
lean_object* v_val_545_; 
v_val_545_ = lean_ctor_get(v___x_544_, 0);
lean_inc(v_val_545_);
lean_dec_ref_known(v___x_544_, 1);
if (lean_obj_tag(v_val_545_) == 3)
{
lean_object* v_v_546_; 
v_v_546_ = lean_ctor_get(v_val_545_, 0);
lean_inc(v_v_546_);
lean_dec_ref_known(v_val_545_, 1);
return v_v_546_;
}
else
{
lean_dec(v_val_545_);
lean_inc(v_defValue_542_);
return v_defValue_542_;
}
}
else
{
lean_inc(v_defValue_542_);
return v_defValue_542_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7___boxed(lean_object* v_opts_547_, lean_object* v_opt_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_547_, v_opt_548_);
lean_dec_ref(v_opt_548_);
lean_dec_ref(v_opts_547_);
return v_res_549_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1(void){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__0));
v___x_552_ = l_Lean_stringToMessageData(v___x_551_);
return v___x_552_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3(lean_object* v_cls_553_, uint8_t v_collapsed_554_, lean_object* v_tag_555_, lean_object* v_opts_556_, uint8_t v_clsEnabled_557_, lean_object* v_oldTraces_558_, lean_object* v_msg_559_, lean_object* v_resStartStop_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
lean_object* v_fst_564_; lean_object* v_snd_565_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v_data_569_; lean_object* v_fst_575_; lean_object* v_snd_576_; lean_object* v___x_577_; uint8_t v___x_578_; lean_object* v___y_580_; lean_object* v_a_581_; uint8_t v___y_596_; double v___y_629_; 
v_fst_564_ = lean_ctor_get(v_resStartStop_560_, 0);
lean_inc(v_fst_564_);
v_snd_565_ = lean_ctor_get(v_resStartStop_560_, 1);
lean_inc(v_snd_565_);
lean_dec_ref(v_resStartStop_560_);
v_fst_575_ = lean_ctor_get(v_snd_565_, 0);
lean_inc(v_fst_575_);
v_snd_576_ = lean_ctor_get(v_snd_565_, 1);
lean_inc(v_snd_576_);
lean_dec(v_snd_565_);
v___x_577_ = l_Lean_trace_profiler;
v___x_578_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_556_, v___x_577_);
if (v___x_578_ == 0)
{
v___y_596_ = v___x_578_;
goto v___jp_595_;
}
else
{
lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_634_ = l_Lean_trace_profiler_useHeartbeats;
v___x_635_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_556_, v___x_634_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; lean_object* v___x_637_; double v___x_638_; double v___x_639_; double v___x_640_; 
v___x_636_ = l_Lean_trace_profiler_threshold;
v___x_637_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_556_, v___x_636_);
v___x_638_ = lean_float_of_nat(v___x_637_);
lean_dec(v___x_637_);
v___x_639_ = lean_float_of_bits(4652007308841189376ULL);
v___x_640_ = lean_float_div(v___x_638_, v___x_639_);
v___y_629_ = v___x_640_;
goto v___jp_628_;
}
else
{
lean_object* v___x_641_; lean_object* v___x_642_; double v___x_643_; 
v___x_641_ = l_Lean_trace_profiler_threshold;
v___x_642_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_556_, v___x_641_);
v___x_643_ = lean_float_of_nat(v___x_642_);
lean_dec(v___x_642_);
v___y_629_ = v___x_643_;
goto v___jp_628_;
}
}
v___jp_566_:
{
lean_object* v___y_570_; uint8_t v___y_571_; 
lean_inc(v___y_567_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4(v_oldTraces_558_, v_data_569_, v___y_567_, v___y_568_, v___y_561_, v___y_562_);
v___y_570_ = _res.v0;
v___y_571_ = _res.v1;
}
if (v___y_571_ == 0)
{
lean_object* v___y_572_; uint8_t v___y_573_; 
lean_dec(v___y_570_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_564_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
lean_dec(v_fst_564_);
struct lean_results_1 _res = {v___y_572_, v___y_573_};
return _res;
}
else
{
uint8_t v_tag_574_; 
lean_dec(v_fst_564_);
v_tag_574_ = 1;
struct lean_results_1 _res = {v___y_570_, v_tag_574_};
return _res;
}
}
v___jp_579_:
{
uint8_t v_result_582_; lean_object* v___x_583_; lean_object* v___x_584_; double v___x_585_; lean_object* v_data_586_; 
v_result_582_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__6(v_fst_564_);
v___x_583_ = lean_box(v_result_582_);
v___x_584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_584_, 0, v___x_583_);
v___x_585_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_555_);
lean_inc_ref(v___x_584_);
lean_inc(v_cls_553_);
v_data_586_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_586_, 0, v_cls_553_);
lean_ctor_set(v_data_586_, 1, v___x_584_);
lean_ctor_set(v_data_586_, 2, v_tag_555_);
lean_ctor_set_float(v_data_586_, sizeof(void*)*3, v___x_585_);
lean_ctor_set_float(v_data_586_, sizeof(void*)*3 + 8, v___x_585_);
lean_ctor_set_uint8(v_data_586_, sizeof(void*)*3 + 16, v_collapsed_554_);
if (v___x_578_ == 0)
{
lean_dec_ref_known(v___x_584_, 1);
lean_dec(v_snd_576_);
lean_dec(v_fst_575_);
lean_dec_ref(v_tag_555_);
lean_dec(v_cls_553_);
v___y_567_ = v___y_580_;
v___y_568_ = v_a_581_;
v_data_569_ = v_data_586_;
goto v___jp_566_;
}
else
{
lean_object* v_data_587_; double v___x_588_; double v___x_589_; 
lean_dec_ref_known(v_data_586_, 3);
v_data_587_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_587_, 0, v_cls_553_);
lean_ctor_set(v_data_587_, 1, v___x_584_);
lean_ctor_set(v_data_587_, 2, v_tag_555_);
v___x_588_ = lean_unbox_float(v_fst_575_);
lean_dec(v_fst_575_);
lean_ctor_set_float(v_data_587_, sizeof(void*)*3, v___x_588_);
v___x_589_ = lean_unbox_float(v_snd_576_);
lean_dec(v_snd_576_);
lean_ctor_set_float(v_data_587_, sizeof(void*)*3 + 8, v___x_589_);
lean_ctor_set_uint8(v_data_587_, sizeof(void*)*3 + 16, v_collapsed_554_);
v___y_567_ = v___y_580_;
v___y_568_ = v_a_581_;
v_data_569_ = v_data_587_;
goto v___jp_566_;
}
}
v___jp_590_:
{
lean_object* v_ref_591_; lean_object* v___x_592_; 
v_ref_591_ = lean_ctor_get(v___y_561_, 2);
lean_inc(v___y_562_);
lean_inc_ref(v___y_561_);
lean_inc(v_fst_564_);
v___x_592_ = lean_apply_4(v_msg_559_, v_fst_564_, v___y_561_, v___y_562_, lean_box(0));
if (lean_ptr_tag(v___x_592_) == 0)
{
lean_object* v_a_593_; 
v_a_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_a_593_);
lean_dec_ref_known(v___x_592_, 1);
v___y_580_ = v_ref_591_;
v_a_581_ = v_a_593_;
goto v___jp_579_;
}
else
{
lean_object* v___x_594_; 
lean_dec_ref_known(v___x_592_, 1);
v___x_594_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1);
v___y_580_ = v_ref_591_;
v_a_581_ = v___x_594_;
goto v___jp_579_;
}
}
v___jp_595_:
{
if (v_clsEnabled_557_ == 0)
{
if (v___y_596_ == 0)
{
lean_object* v___x_597_; lean_object* v_traceState_598_; lean_object* v_env_599_; lean_object* v_nextMacroScope_600_; lean_object* v_ngen_601_; lean_object* v_auxDeclNGen_602_; lean_object* v_cache_603_; lean_object* v_recordedDeps_604_; lean_object* v_messages_605_; lean_object* v_infoState_606_; lean_object* v_snapshotTasks_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_627_; 
lean_dec(v_snd_576_);
lean_dec(v_fst_575_);
lean_dec_ref(v_msg_559_);
lean_dec_ref(v_tag_555_);
lean_dec(v_cls_553_);
v___x_597_ = lean_st_ref_take(v___y_562_);
v_traceState_598_ = lean_ctor_get(v___x_597_, 4);
v_env_599_ = lean_ctor_get(v___x_597_, 0);
v_nextMacroScope_600_ = lean_ctor_get(v___x_597_, 1);
v_ngen_601_ = lean_ctor_get(v___x_597_, 2);
v_auxDeclNGen_602_ = lean_ctor_get(v___x_597_, 3);
v_cache_603_ = lean_ctor_get(v___x_597_, 5);
v_recordedDeps_604_ = lean_ctor_get(v___x_597_, 6);
v_messages_605_ = lean_ctor_get(v___x_597_, 7);
v_infoState_606_ = lean_ctor_get(v___x_597_, 8);
v_snapshotTasks_607_ = lean_ctor_get(v___x_597_, 9);
v_isSharedCheck_627_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_627_ == 0)
{
v___x_609_ = v___x_597_;
v_isShared_610_ = v_isSharedCheck_627_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_snapshotTasks_607_);
lean_inc(v_infoState_606_);
lean_inc(v_messages_605_);
lean_inc(v_recordedDeps_604_);
lean_inc(v_cache_603_);
lean_inc(v_traceState_598_);
lean_inc(v_auxDeclNGen_602_);
lean_inc(v_ngen_601_);
lean_inc(v_nextMacroScope_600_);
lean_inc(v_env_599_);
lean_dec(v___x_597_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_627_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
uint64_t v_tid_611_; lean_object* v_traces_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_626_; 
v_tid_611_ = lean_ctor_get_uint64(v_traceState_598_, sizeof(void*)*1);
v_traces_612_ = lean_ctor_get(v_traceState_598_, 0);
v_isSharedCheck_626_ = !lean_is_exclusive(v_traceState_598_);
if (v_isSharedCheck_626_ == 0)
{
v___x_614_ = v_traceState_598_;
v_isShared_615_ = v_isSharedCheck_626_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_traces_612_);
lean_dec(v_traceState_598_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_626_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_616_; lean_object* v___x_618_; 
v___x_616_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_558_, v_traces_612_);
lean_dec_ref(v_traces_612_);
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v___x_616_);
v___x_618_ = v___x_614_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_616_);
lean_ctor_set_uint64(v_reuseFailAlloc_625_, sizeof(void*)*1, v_tid_611_);
v___x_618_ = v_reuseFailAlloc_625_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
lean_object* v___x_620_; 
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 4, v___x_618_);
v___x_620_ = v___x_609_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_env_599_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_nextMacroScope_600_);
lean_ctor_set(v_reuseFailAlloc_624_, 2, v_ngen_601_);
lean_ctor_set(v_reuseFailAlloc_624_, 3, v_auxDeclNGen_602_);
lean_ctor_set(v_reuseFailAlloc_624_, 4, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_624_, 5, v_cache_603_);
lean_ctor_set(v_reuseFailAlloc_624_, 6, v_recordedDeps_604_);
lean_ctor_set(v_reuseFailAlloc_624_, 7, v_messages_605_);
lean_ctor_set(v_reuseFailAlloc_624_, 8, v_infoState_606_);
lean_ctor_set(v_reuseFailAlloc_624_, 9, v_snapshotTasks_607_);
v___x_620_ = v_reuseFailAlloc_624_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
lean_object* v___x_621_; lean_object* v___y_622_; uint8_t v___y_623_; 
v___x_621_ = lean_st_ref_put(v___y_562_, v___x_620_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_564_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
lean_dec(v_fst_564_);
struct lean_results_1 _res = {v___y_622_, v___y_623_};
return _res;
}
}
}
}
}
else
{
goto v___jp_590_;
}
}
else
{
goto v___jp_590_;
}
}
v___jp_628_:
{
double v___x_630_; double v___x_631_; double v___x_632_; uint8_t v___x_633_; 
v___x_630_ = lean_unbox_float(v_snd_576_);
v___x_631_ = lean_unbox_float(v_fst_575_);
v___x_632_ = lean_float_sub(v___x_630_, v___x_631_);
v___x_633_ = lean_float_decLt(v___y_629_, v___x_632_);
v___y_596_ = v___x_633_;
goto v___jp_595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___boxed(lean_object* v_cls_644_, lean_object* v_collapsed_645_, lean_object* v_tag_646_, lean_object* v_opts_647_, lean_object* v_clsEnabled_648_, lean_object* v_oldTraces_649_, lean_object* v_msg_650_, lean_object* v_resStartStop_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
uint8_t v_collapsed_boxed_655_; uint8_t v_clsEnabled_boxed_656_; lean_object* v_res_657_; 
v_collapsed_boxed_655_ = lean_unbox(v_collapsed_645_);
v_clsEnabled_boxed_656_ = lean_unbox(v_clsEnabled_648_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3(v_cls_644_, v_collapsed_boxed_655_, v_tag_646_, v_opts_647_, v_clsEnabled_boxed_656_, v_oldTraces_649_, v_msg_650_, v_resStartStop_651_, v___y_652_, v___y_653_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec_ref(v_opts_647_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(lean_object* v_msg_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
lean_object* v_ref_662_; lean_object* v___y_663_; uint8_t v___y_664_; lean_object* v___x_665_; uint8_t v_tag_666_; 
v_ref_662_ = lean_ctor_get(v___y_659_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0(v_msg_658_, v___y_659_, v___y_660_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
lean_inc(v_ref_662_);
v___x_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_665_, 0, v_ref_662_);
lean_ctor_set(v___x_665_, 1, v___y_663_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___x_665_, v_tag_666_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg___boxed(lean_object* v_msg_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
lean_object* v_res_671_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(v_msg_667_, v___y_668_, v___y_669_);
v_res_671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_671_, 0, _res.v0);
}
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
return v_res_671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0(lean_object* v_cls_675_, lean_object* v_msg_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_ref_680_; lean_object* v___y_681_; uint8_t v___y_682_; lean_object* v___x_683_; lean_object* v_traceState_684_; lean_object* v_env_685_; lean_object* v_nextMacroScope_686_; lean_object* v_ngen_687_; lean_object* v_auxDeclNGen_688_; lean_object* v_cache_689_; lean_object* v_recordedDeps_690_; lean_object* v_messages_691_; lean_object* v_infoState_692_; lean_object* v_snapshotTasks_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_721_; 
v_ref_680_ = lean_ctor_get(v___y_677_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0_spec__0(v_msg_676_, v___y_677_, v___y_678_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
v___x_683_ = lean_st_ref_take(v___y_678_);
v_traceState_684_ = lean_ctor_get(v___x_683_, 4);
v_env_685_ = lean_ctor_get(v___x_683_, 0);
v_nextMacroScope_686_ = lean_ctor_get(v___x_683_, 1);
v_ngen_687_ = lean_ctor_get(v___x_683_, 2);
v_auxDeclNGen_688_ = lean_ctor_get(v___x_683_, 3);
v_cache_689_ = lean_ctor_get(v___x_683_, 5);
v_recordedDeps_690_ = lean_ctor_get(v___x_683_, 6);
v_messages_691_ = lean_ctor_get(v___x_683_, 7);
v_infoState_692_ = lean_ctor_get(v___x_683_, 8);
v_snapshotTasks_693_ = lean_ctor_get(v___x_683_, 9);
v_isSharedCheck_721_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_721_ == 0)
{
v___x_695_ = v___x_683_;
v_isShared_696_ = v_isSharedCheck_721_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_snapshotTasks_693_);
lean_inc(v_infoState_692_);
lean_inc(v_messages_691_);
lean_inc(v_recordedDeps_690_);
lean_inc(v_cache_689_);
lean_inc(v_traceState_684_);
lean_inc(v_auxDeclNGen_688_);
lean_inc(v_ngen_687_);
lean_inc(v_nextMacroScope_686_);
lean_inc(v_env_685_);
lean_dec(v___x_683_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_721_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
uint64_t v_tid_697_; lean_object* v_traces_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_720_; 
v_tid_697_ = lean_ctor_get_uint64(v_traceState_684_, sizeof(void*)*1);
v_traces_698_ = lean_ctor_get(v_traceState_684_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v_traceState_684_);
if (v_isSharedCheck_720_ == 0)
{
v___x_700_ = v_traceState_684_;
v_isShared_701_ = v_isSharedCheck_720_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_traces_698_);
lean_dec(v_traceState_684_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_720_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___x_702_; lean_object* v___x_703_; double v___x_704_; uint8_t v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_713_; 
v___x_702_ = lean_box(0);
v___x_703_ = lean_box(0);
v___x_704_ = lean_float_of_bits(0ULL);
v___x_705_ = 0;
v___x_706_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__0));
v___x_707_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_707_, 0, v_cls_675_);
lean_ctor_set(v___x_707_, 1, v___x_703_);
lean_ctor_set(v___x_707_, 2, v___x_706_);
lean_ctor_set_float(v___x_707_, sizeof(void*)*3, v___x_704_);
lean_ctor_set_float(v___x_707_, sizeof(void*)*3 + 8, v___x_704_);
lean_ctor_set_uint8(v___x_707_, sizeof(void*)*3 + 16, v___x_705_);
v___x_708_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__1));
v___x_709_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_709_, 0, v___x_707_);
lean_ctor_set(v___x_709_, 1, v___y_681_);
lean_ctor_set(v___x_709_, 2, v___x_708_);
lean_inc(v_ref_680_);
v___x_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_710_, 0, v_ref_680_);
lean_ctor_set(v___x_710_, 1, v___x_709_);
v___x_711_ = l_Lean_PersistentArray_push___redArg(v_traces_698_, v___x_710_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 0, v___x_711_);
v___x_713_ = v___x_700_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_711_);
lean_ctor_set_uint64(v_reuseFailAlloc_719_, sizeof(void*)*1, v_tid_697_);
v___x_713_ = v_reuseFailAlloc_719_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
lean_object* v___x_715_; 
if (v_isShared_696_ == 0)
{
lean_ctor_set(v___x_695_, 4, v___x_713_);
v___x_715_ = v___x_695_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v_env_685_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_nextMacroScope_686_);
lean_ctor_set(v_reuseFailAlloc_718_, 2, v_ngen_687_);
lean_ctor_set(v_reuseFailAlloc_718_, 3, v_auxDeclNGen_688_);
lean_ctor_set(v_reuseFailAlloc_718_, 4, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_718_, 5, v_cache_689_);
lean_ctor_set(v_reuseFailAlloc_718_, 6, v_recordedDeps_690_);
lean_ctor_set(v_reuseFailAlloc_718_, 7, v_messages_691_);
lean_ctor_set(v_reuseFailAlloc_718_, 8, v_infoState_692_);
lean_ctor_set(v_reuseFailAlloc_718_, 9, v_snapshotTasks_693_);
v___x_715_ = v_reuseFailAlloc_718_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
lean_object* v___x_716_; uint8_t v_tag_717_; 
v___x_716_ = lean_st_ref_put(v___y_678_, v___x_715_);
v_tag_717_ = 0;
struct lean_results_1 _res = {v___x_702_, v_tag_717_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___boxed(lean_object* v_cls_722_, lean_object* v_msg_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v_res_727_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0(v_cls_722_, v_msg_723_, v___y_724_, v___y_725_);
v_res_727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_727_, 0, _res.v0);
}
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
return v_res_727_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7(void){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
v___x_739_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4));
v___x_740_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__6));
v___x_741_ = l_Lean_Name_append(v___x_740_, v___x_739_);
return v___x_741_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12(void){
_start:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__11));
v___x_747_ = l_Lean_stringToMessageData(v___x_746_);
return v___x_747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_load(lean_object* v_lratPath_748_, uint8_t v_trimProofs_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_toCold_753_; lean_object* v_ref_754_; lean_object* v___f_755_; lean_object* v___f_756_; lean_object* v___y_757_; uint8_t v___y_758_; 
v_toCold_753_ = lean_ctor_get(v_a_750_, 0);
v_ref_754_ = lean_ctor_get(v_a_750_, 2);
v___f_755_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__0));
v___f_756_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__1));
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_lratPath_748_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
if (v___y_758_ == 0)
{
lean_object* v_options_759_; lean_object* v_inheritedTraceOptions_760_; uint8_t v_hasTrace_761_; lean_object* v___f_762_; lean_object* v___x_763_; lean_object* v_proof_765_; lean_object* v___y_766_; lean_object* v_options_767_; lean_object* v_inheritedTraceOptions_768_; lean_object* v___y_769_; lean_object* v_proof_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v___y_797_; uint8_t v___x_799_; lean_object* v___x_800_; lean_object* v___y_802_; lean_object* v___y_803_; uint8_t v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v_a_808_; lean_object* v___y_818_; lean_object* v___y_819_; uint8_t v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v_a_824_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; uint8_t v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v_a_833_; lean_object* v___y_846_; lean_object* v___y_847_; lean_object* v___y_848_; uint8_t v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v_a_852_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; uint8_t v___y_859_; lean_object* v___y_860_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v_a_938_; lean_object* v___y_954_; 
v_options_759_ = lean_ctor_get(v_toCold_753_, 2);
v_inheritedTraceOptions_760_ = lean_ctor_get(v_toCold_753_, 11);
v_hasTrace_761_ = lean_ctor_get_uint8(v_options_759_, sizeof(void*)*1);
v___f_762_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__2___boxed), 2, 1);
lean_closure_set(v___f_762_, 0, v___y_757_);
v___x_763_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4));
v___x_799_ = 1;
v___x_800_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__0));
if (v_hasTrace_761_ == 0)
{
lean_object* v___y_956_; uint8_t v___y_957_; 
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_762_);
v___y_956_ = _res.v0;
v___y_957_ = _res.v1;
}
if (v___y_957_ == 0)
{
if (lean_obj_tag(v___y_956_) == 0)
{
lean_object* v_a_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v_a_958_ = lean_ctor_get(v___y_956_, 0);
lean_inc(v_a_958_);
lean_dec_ref_known(v___y_956_, 1);
v___x_959_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12);
v___x_960_ = l_Lean_stringToMessageData(v_a_958_);
v___x_961_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_961_, 0, v___x_959_);
lean_ctor_set(v___x_961_, 1, v___x_960_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(v___x_961_, v_a_750_, v_a_751_);
v___x_962_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_962_, 0, _res.v0);
}
v___y_954_ = v___x_962_;
goto v___jp_953_;
}
else
{
lean_object* v_a_963_; 
v_a_963_ = lean_ctor_get(v___y_956_, 0);
lean_inc(v_a_963_);
lean_dec_ref_known(v___y_956_, 1);
v_a_938_ = v_a_963_;
goto v___jp_937_;
}
}
else
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v_tag_968_; 
v___x_964_ = lean_io_error_to_string(v___y_956_);
v___x_965_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_965_, 0, v___x_964_);
v___x_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
lean_inc(v_ref_754_);
v___x_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_967_, 0, v_ref_754_);
lean_ctor_set(v___x_967_, 1, v___x_966_);
v_tag_968_ = 1;
struct lean_results_1 _res = {v___x_967_, v_tag_968_};
return _res;
}
}
else
{
lean_object* v___x_969_; uint8_t v___x_970_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v_a_974_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v_a_989_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v_a_994_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v_a_999_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v_a_1011_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v_a_1016_; 
v___x_969_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7);
v___x_970_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_760_, v_options_759_, v___x_969_);
if (v___x_970_ == 0)
{
lean_object* v___x_1051_; uint8_t v___x_1052_; 
v___x_1051_ = l_Lean_trace_profiler;
v___x_1052_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_options_759_, v___x_1051_);
if (v___x_1052_ == 0)
{
lean_object* v___y_1053_; uint8_t v___y_1054_; 
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_762_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
if (lean_obj_tag(v___y_1053_) == 0)
{
lean_object* v_a_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
v_a_1055_ = lean_ctor_get(v___y_1053_, 0);
lean_inc(v_a_1055_);
lean_dec_ref_known(v___y_1053_, 1);
v___x_1056_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12);
v___x_1057_ = l_Lean_stringToMessageData(v_a_1055_);
v___x_1058_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1056_);
lean_ctor_set(v___x_1058_, 1, v___x_1057_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(v___x_1058_, v_a_750_, v_a_751_);
v___x_1059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1059_, 0, _res.v0);
}
v___y_954_ = v___x_1059_;
goto v___jp_953_;
}
else
{
lean_object* v_a_1060_; 
v_a_1060_ = lean_ctor_get(v___y_1053_, 0);
lean_inc(v_a_1060_);
lean_dec_ref_known(v___y_1053_, 1);
v_a_938_ = v_a_1060_;
goto v___jp_937_;
}
}
else
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; uint8_t v_tag_1065_; 
v___x_1061_ = lean_io_error_to_string(v___y_1053_);
v___x_1062_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
v___x_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_inc(v_ref_754_);
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v_ref_754_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
v_tag_1065_ = 1;
struct lean_results_1 _res = {v___x_1064_, v_tag_1065_};
return _res;
}
}
else
{
goto v___jp_1018_;
}
}
else
{
goto v___jp_1018_;
}
v___jp_971_:
{
lean_object* v___x_975_; double v___x_976_; double v___x_977_; double v___x_978_; double v___x_979_; double v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_975_ = lean_io_mono_nanos_now();
v___x_976_ = lean_float_of_nat(v___y_972_);
lean_dec(v___y_972_);
v___x_977_ = lean_float_of_bits(4741671816366391296ULL);
v___x_978_ = lean_float_div(v___x_976_, v___x_977_);
v___x_979_ = lean_float_of_nat(v___x_975_);
lean_dec(v___x_975_);
v___x_980_ = lean_float_div(v___x_979_, v___x_977_);
v___x_981_ = lean_box_float(v___x_978_);
v___x_982_ = lean_box_float(v___x_980_);
v___x_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_983_, 0, v___x_981_);
lean_ctor_set(v___x_983_, 1, v___x_982_);
v___x_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_984_, 0, v_a_974_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3(v___x_763_, v___x_799_, v___x_800_, v_options_759_, v___x_970_, v___y_973_, v___f_756_, v___x_984_, v_a_750_, v_a_751_);
v___x_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_985_, 0, _res.v0);
}
v___y_954_ = v___x_985_;
goto v___jp_953_;
}
v___jp_986_:
{
lean_object* v___x_990_; 
v___x_990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_990_, 0, v_a_989_);
v___y_972_ = v___y_987_;
v___y_973_ = v___y_988_;
v_a_974_ = v___x_990_;
goto v___jp_971_;
}
v___jp_991_:
{
lean_object* v___x_995_; 
v___x_995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_995_, 0, v_a_994_);
v___y_972_ = v___y_992_;
v___y_973_ = v___y_993_;
v_a_974_ = v___x_995_;
goto v___jp_971_;
}
v___jp_996_:
{
lean_object* v___x_1000_; double v___x_1001_; double v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1000_ = lean_io_get_num_heartbeats();
v___x_1001_ = lean_float_of_nat(v___y_998_);
lean_dec(v___y_998_);
v___x_1002_ = lean_float_of_nat(v___x_1000_);
lean_dec(v___x_1000_);
v___x_1003_ = lean_box_float(v___x_1001_);
v___x_1004_ = lean_box_float(v___x_1002_);
v___x_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1003_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
v___x_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1006_, 0, v_a_999_);
lean_ctor_set(v___x_1006_, 1, v___x_1005_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3(v___x_763_, v___x_799_, v___x_800_, v_options_759_, v___x_970_, v___y_997_, v___f_756_, v___x_1006_, v_a_750_, v_a_751_);
v___x_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1007_, 0, _res.v0);
}
v___y_954_ = v___x_1007_;
goto v___jp_953_;
}
v___jp_1008_:
{
lean_object* v___x_1012_; 
v___x_1012_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1012_, 0, v_a_1011_);
v___y_997_ = v___y_1009_;
v___y_998_ = v___y_1010_;
v_a_999_ = v___x_1012_;
goto v___jp_996_;
}
v___jp_1013_:
{
lean_object* v___x_1017_; 
v___x_1017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1017_, 0, v_a_1016_);
v___y_997_ = v___y_1014_;
v___y_998_ = v___y_1015_;
v_a_999_ = v___x_1017_;
goto v___jp_996_;
}
v___jp_1018_:
{
lean_object* v___y_1019_; uint8_t v___y_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(v_a_751_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
v___x_1021_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1022_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_options_759_, v___x_1021_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; 
v___x_1023_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_762_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
if (v___y_1025_ == 0)
{
if (lean_obj_tag(v___y_1024_) == 0)
{
lean_object* v_a_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___y_1030_; uint8_t v___y_1031_; 
v_a_1026_ = lean_ctor_get(v___y_1024_, 0);
lean_inc(v_a_1026_);
lean_dec_ref_known(v___y_1024_, 1);
v___x_1027_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12);
v___x_1028_ = l_Lean_stringToMessageData(v_a_1026_);
v___x_1029_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1027_);
lean_ctor_set(v___x_1029_, 1, v___x_1028_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(v___x_1029_, v_a_750_, v_a_751_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
v___y_987_ = v___x_1023_;
v___y_988_ = v___y_1019_;
v_a_989_ = v___y_1030_;
goto v___jp_986_;
}
else
{
lean_object* v_a_1032_; 
v_a_1032_ = lean_ctor_get(v___y_1024_, 0);
lean_inc(v_a_1032_);
lean_dec_ref_known(v___y_1024_, 1);
v___y_992_ = v___x_1023_;
v___y_993_ = v___y_1019_;
v_a_994_ = v_a_1032_;
goto v___jp_991_;
}
}
else
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1033_ = lean_io_error_to_string(v___y_1024_);
v___x_1034_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
v___x_1035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
lean_inc(v_ref_754_);
v___x_1036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1036_, 0, v_ref_754_);
lean_ctor_set(v___x_1036_, 1, v___x_1035_);
v___y_987_ = v___x_1023_;
v___y_988_ = v___y_1019_;
v_a_989_ = v___x_1036_;
goto v___jp_986_;
}
}
else
{
lean_object* v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v___x_1037_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_762_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
if (lean_obj_tag(v___y_1038_) == 0)
{
lean_object* v_a_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___y_1044_; uint8_t v___y_1045_; 
v_a_1040_ = lean_ctor_get(v___y_1038_, 0);
lean_inc(v_a_1040_);
lean_dec_ref_known(v___y_1038_, 1);
v___x_1041_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__12);
v___x_1042_ = l_Lean_stringToMessageData(v_a_1040_);
v___x_1043_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1041_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(v___x_1043_, v_a_750_, v_a_751_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
v___y_1009_ = v___y_1019_;
v___y_1010_ = v___x_1037_;
v_a_1011_ = v___y_1044_;
goto v___jp_1008_;
}
else
{
lean_object* v_a_1046_; 
v_a_1046_ = lean_ctor_get(v___y_1038_, 0);
lean_inc(v_a_1046_);
lean_dec_ref_known(v___y_1038_, 1);
v___y_1014_ = v___y_1019_;
v___y_1015_ = v___x_1037_;
v_a_1016_ = v_a_1046_;
goto v___jp_1013_;
}
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1047_ = lean_io_error_to_string(v___y_1038_);
v___x_1048_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
v___x_1049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
lean_inc(v_ref_754_);
v___x_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1050_, 0, v_ref_754_);
lean_ctor_set(v___x_1050_, 1, v___x_1049_);
v___y_1009_ = v___y_1019_;
v___y_1010_ = v___x_1037_;
v_a_1011_ = v___x_1050_;
goto v___jp_1008_;
}
}
}
}
v___jp_764_:
{
lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_770_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7);
v___x_771_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_768_, v_options_767_, v___x_770_);
if (v___x_771_ == 0)
{
uint8_t v_tag_772_; 
v_tag_772_ = 0;
struct lean_results_1 _res = {v_proof_765_, v_tag_772_};
return _res;
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___y_781_; uint8_t v___y_782_; 
v___x_773_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__8));
v___x_774_ = lean_array_get_size(v_proof_765_);
v___x_775_ = l_Nat_reprFast(v___x_774_);
v___x_776_ = lean_string_append(v___x_773_, v___x_775_);
lean_dec_ref(v___x_775_);
v___x_777_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__9));
v___x_778_ = lean_string_append(v___x_776_, v___x_777_);
v___x_779_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
v___x_780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0(v___x_763_, v___x_780_, v___y_766_, v___y_769_);
v___y_781_ = _res.v0;
v___y_782_ = _res.v1;
}
if (v___y_782_ == 0)
{
uint8_t v_tag_783_; 
lean_dec(v___y_781_);
v_tag_783_ = 0;
struct lean_results_1 _res = {v_proof_765_, v_tag_783_};
return _res;
}
else
{
uint8_t v_tag_784_; 
lean_dec_ref(v_proof_765_);
v_tag_784_ = 1;
struct lean_results_1 _res = {v___y_781_, v_tag_784_};
return _res;
}
}
}
v___jp_785_:
{
lean_object* v_toCold_789_; lean_object* v_options_790_; uint8_t v_hasTrace_791_; 
v_toCold_789_ = lean_ctor_get(v___y_787_, 0);
v_options_790_ = lean_ctor_get(v_toCold_789_, 2);
v_hasTrace_791_ = lean_ctor_get_uint8(v_options_790_, sizeof(void*)*1);
if (v_hasTrace_791_ == 0)
{
uint8_t v_tag_792_; 
v_tag_792_ = 0;
struct lean_results_1 _res = {v_proof_786_, v_tag_792_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_793_; 
v_inheritedTraceOptions_793_ = lean_ctor_get(v_toCold_789_, 11);
v_proof_765_ = v_proof_786_;
v___y_766_ = v___y_787_;
v_options_767_ = v_options_790_;
v_inheritedTraceOptions_768_ = v_inheritedTraceOptions_793_;
v___y_769_ = v___y_788_;
goto v___jp_764_;
}
}
v___jp_794_:
{
if (lean_ptr_tag(v___y_797_) == 0)
{
lean_object* v_a_798_; 
v_a_798_ = lean_ctor_get(v___y_797_, 0);
lean_inc(v_a_798_);
lean_dec_ref_known(v___y_797_, 1);
v_proof_786_ = v_a_798_;
v___y_787_ = v___y_796_;
v___y_788_ = v___y_795_;
goto v___jp_785_;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_797_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_797_);
lean_dec_ref(v___y_797_);
return _res;
}
}
v___jp_801_:
{
lean_object* v___x_809_; double v___x_810_; double v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_809_ = lean_io_get_num_heartbeats();
v___x_810_ = lean_float_of_nat(v___y_806_);
lean_dec(v___y_806_);
v___x_811_ = lean_float_of_nat(v___x_809_);
lean_dec(v___x_809_);
v___x_812_ = lean_box_float(v___x_810_);
v___x_813_ = lean_box_float(v___x_811_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v___x_812_);
lean_ctor_set(v___x_814_, 1, v___x_813_);
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v_a_808_);
lean_ctor_set(v___x_815_, 1, v___x_814_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3(v___x_763_, v___x_799_, v___x_800_, v___y_802_, v___y_804_, v___y_805_, v___f_755_, v___x_815_, v___y_807_, v___y_803_);
v___x_816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_816_, 0, _res.v0);
}
v___y_795_ = v___y_803_;
v___y_796_ = v___y_807_;
v___y_797_ = v___x_816_;
goto v___jp_794_;
}
v___jp_817_:
{
lean_object* v___x_825_; 
v___x_825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_825_, 0, v_a_824_);
v___y_802_ = v___y_818_;
v___y_803_ = v___y_819_;
v___y_804_ = v___y_820_;
v___y_805_ = v___y_821_;
v___y_806_ = v___y_822_;
v___y_807_ = v___y_823_;
v_a_808_ = v___x_825_;
goto v___jp_801_;
}
v___jp_826_:
{
lean_object* v___x_834_; double v___x_835_; double v___x_836_; double v___x_837_; double v___x_838_; double v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_834_ = lean_io_mono_nanos_now();
v___x_835_ = lean_float_of_nat(v___y_828_);
lean_dec(v___y_828_);
v___x_836_ = lean_float_of_bits(4741671816366391296ULL);
v___x_837_ = lean_float_div(v___x_835_, v___x_836_);
v___x_838_ = lean_float_of_nat(v___x_834_);
lean_dec(v___x_834_);
v___x_839_ = lean_float_div(v___x_838_, v___x_836_);
v___x_840_ = lean_box_float(v___x_837_);
v___x_841_ = lean_box_float(v___x_839_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_840_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v_a_833_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3(v___x_763_, v___x_799_, v___x_800_, v___y_827_, v___y_830_, v___y_831_, v___f_755_, v___x_843_, v___y_832_, v___y_829_);
v___x_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_844_, 0, _res.v0);
}
v___y_795_ = v___y_829_;
v___y_796_ = v___y_832_;
v___y_797_ = v___x_844_;
goto v___jp_794_;
}
v___jp_845_:
{
lean_object* v___x_853_; 
v___x_853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_853_, 0, v_a_852_);
v___y_827_ = v___y_846_;
v___y_828_ = v___y_847_;
v___y_829_ = v___y_848_;
v___y_830_ = v___y_849_;
v___y_831_ = v___y_850_;
v___y_832_ = v___y_851_;
v_a_833_ = v___x_853_;
goto v___jp_826_;
}
v___jp_854_:
{
lean_object* v___y_861_; uint8_t v___y_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(v___y_858_);
v___y_861_ = _res.v0;
v___y_862_ = _res.v1;
}
v___x_863_ = l_Lean_trace_profiler_useHeartbeats;
v___x_864_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v___y_856_, v___x_863_);
if (v___x_864_ == 0)
{
lean_object* v___x_865_; lean_object* v___y_866_; uint8_t v___y_867_; 
v___x_865_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___y_855_);
v___y_866_ = _res.v0;
v___y_867_ = _res.v1;
}
if (v___y_867_ == 0)
{
lean_object* v___y_868_; uint8_t v___y_869_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(v___y_866_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
lean_object* v___x_870_; 
v___x_870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_870_, 0, v___y_868_);
v___y_827_ = v___y_856_;
v___y_828_ = v___x_865_;
v___y_829_ = v___y_858_;
v___y_830_ = v___y_859_;
v___y_831_ = v___y_861_;
v___y_832_ = v___y_860_;
v_a_833_ = v___x_870_;
goto v___jp_826_;
}
else
{
lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_871_ = lean_io_error_to_string(v___y_868_);
v___x_872_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_872_, 0, v___x_871_);
v___x_873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_873_, 0, v___x_872_);
lean_inc(v___y_857_);
v___x_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_874_, 0, v___y_857_);
lean_ctor_set(v___x_874_, 1, v___x_873_);
v___y_846_ = v___y_856_;
v___y_847_ = v___x_865_;
v___y_848_ = v___y_858_;
v___y_849_ = v___y_859_;
v___y_850_ = v___y_861_;
v___y_851_ = v___y_860_;
v_a_852_ = v___x_874_;
goto v___jp_845_;
}
}
else
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_875_ = lean_io_error_to_string(v___y_866_);
v___x_876_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_876_, 0, v___x_875_);
v___x_877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_877_, 0, v___x_876_);
lean_inc(v___y_857_);
v___x_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_878_, 0, v___y_857_);
lean_ctor_set(v___x_878_, 1, v___x_877_);
v___y_846_ = v___y_856_;
v___y_847_ = v___x_865_;
v___y_848_ = v___y_858_;
v___y_849_ = v___y_859_;
v___y_850_ = v___y_861_;
v___y_851_ = v___y_860_;
v_a_852_ = v___x_878_;
goto v___jp_845_;
}
}
else
{
lean_object* v___x_879_; lean_object* v___y_880_; uint8_t v___y_881_; 
v___x_879_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___y_855_);
v___y_880_ = _res.v0;
v___y_881_ = _res.v1;
}
if (v___y_881_ == 0)
{
lean_object* v___y_882_; uint8_t v___y_883_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(v___y_880_);
v___y_882_ = _res.v0;
v___y_883_ = _res.v1;
}
if (v___y_883_ == 0)
{
lean_object* v___x_884_; 
v___x_884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_884_, 0, v___y_882_);
v___y_802_ = v___y_856_;
v___y_803_ = v___y_858_;
v___y_804_ = v___y_859_;
v___y_805_ = v___y_861_;
v___y_806_ = v___x_879_;
v___y_807_ = v___y_860_;
v_a_808_ = v___x_884_;
goto v___jp_801_;
}
else
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_885_ = lean_io_error_to_string(v___y_882_);
v___x_886_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
v___x_887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
lean_inc(v___y_857_);
v___x_888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_888_, 0, v___y_857_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
v___y_818_ = v___y_856_;
v___y_819_ = v___y_858_;
v___y_820_ = v___y_859_;
v___y_821_ = v___y_861_;
v___y_822_ = v___x_879_;
v___y_823_ = v___y_860_;
v_a_824_ = v___x_888_;
goto v___jp_817_;
}
}
else
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_889_ = lean_io_error_to_string(v___y_880_);
v___x_890_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_890_, 0, v___x_889_);
v___x_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
lean_inc(v___y_857_);
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v___y_857_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
v___y_818_ = v___y_856_;
v___y_819_ = v___y_858_;
v___y_820_ = v___y_859_;
v___y_821_ = v___y_861_;
v___y_822_ = v___x_879_;
v___y_823_ = v___y_860_;
v_a_824_ = v___x_892_;
goto v___jp_817_;
}
}
}
v___jp_893_:
{
if (v_trimProofs_749_ == 0)
{
lean_dec_ref(v___y_894_);
v_proof_786_ = v___y_895_;
v___y_787_ = v___y_896_;
v___y_788_ = v___y_897_;
goto v___jp_785_;
}
else
{
lean_object* v_toCold_898_; lean_object* v_options_899_; uint8_t v_hasTrace_900_; 
lean_dec_ref(v___y_895_);
v_toCold_898_ = lean_ctor_get(v___y_896_, 0);
v_options_899_ = lean_ctor_get(v_toCold_898_, 2);
v_hasTrace_900_ = lean_ctor_get_uint8(v_options_899_, sizeof(void*)*1);
if (v_hasTrace_900_ == 0)
{
lean_object* v_ref_901_; lean_object* v___y_902_; uint8_t v___y_903_; 
v_ref_901_ = lean_ctor_get(v___y_896_, 2);
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___y_894_);
v___y_902_ = _res.v0;
v___y_903_ = _res.v1;
}
if (v___y_903_ == 0)
{
lean_object* v___y_904_; uint8_t v___y_905_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(v___y_902_);
v___y_904_ = _res.v0;
v___y_905_ = _res.v1;
}
if (v___y_905_ == 0)
{
uint8_t v_tag_906_; 
v_tag_906_ = 0;
struct lean_results_1 _res = {v___y_904_, v_tag_906_};
return _res;
}
else
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v_tag_911_; 
v___x_907_ = lean_io_error_to_string(v___y_904_);
v___x_908_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
v___x_909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
lean_inc(v_ref_901_);
v___x_910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_910_, 0, v_ref_901_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v_tag_911_ = 1;
struct lean_results_1 _res = {v___x_910_, v_tag_911_};
return _res;
}
}
else
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v_tag_916_; 
v___x_912_ = lean_io_error_to_string(v___y_902_);
v___x_913_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
v___x_914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_914_, 0, v___x_913_);
lean_inc(v_ref_901_);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v_ref_901_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v_tag_916_ = 1;
struct lean_results_1 _res = {v___x_915_, v_tag_916_};
return _res;
}
}
else
{
lean_object* v_ref_917_; lean_object* v_inheritedTraceOptions_918_; lean_object* v___x_919_; uint8_t v___x_920_; 
v_ref_917_ = lean_ctor_get(v___y_896_, 2);
v_inheritedTraceOptions_918_ = lean_ctor_get(v_toCold_898_, 11);
v___x_919_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7);
v___x_920_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_918_, v_options_899_, v___x_919_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; uint8_t v___x_922_; 
v___x_921_ = l_Lean_trace_profiler;
v___x_922_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_options_899_, v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___y_923_; uint8_t v___y_924_; 
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___y_894_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
lean_object* v___y_925_; uint8_t v___y_926_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__4___redArg(v___y_923_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
v_proof_765_ = v___y_925_;
v___y_766_ = v___y_896_;
v_options_767_ = v_options_899_;
v_inheritedTraceOptions_768_ = v_inheritedTraceOptions_918_;
v___y_769_ = v___y_897_;
goto v___jp_764_;
}
else
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; uint8_t v_tag_931_; 
v___x_927_ = lean_io_error_to_string(v___y_925_);
v___x_928_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
v___x_929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
lean_inc(v_ref_917_);
v___x_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_930_, 0, v_ref_917_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v_tag_931_ = 1;
struct lean_results_1 _res = {v___x_930_, v_tag_931_};
return _res;
}
}
else
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; uint8_t v_tag_936_; 
v___x_932_ = lean_io_error_to_string(v___y_923_);
v___x_933_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
v___x_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_934_, 0, v___x_933_);
lean_inc(v_ref_917_);
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v_ref_917_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v_tag_936_ = 1;
struct lean_results_1 _res = {v___x_935_, v_tag_936_};
return _res;
}
}
else
{
v___y_855_ = v___y_894_;
v___y_856_ = v_options_899_;
v___y_857_ = v_ref_917_;
v___y_858_ = v___y_897_;
v___y_859_ = v___x_920_;
v___y_860_ = v___y_896_;
goto v___jp_854_;
}
}
else
{
v___y_855_ = v___y_894_;
v___y_856_ = v_options_899_;
v___y_857_ = v_ref_917_;
v___y_858_ = v___y_897_;
v___y_859_ = v___x_920_;
v___y_860_ = v___y_896_;
goto v___jp_854_;
}
}
}
}
v___jp_937_:
{
lean_object* v___f_939_; 
lean_inc_ref(v_a_938_);
v___f_939_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___lam__3___boxed), 2, 1);
lean_closure_set(v___f_939_, 0, v_a_938_);
if (v_hasTrace_761_ == 0)
{
v___y_894_ = v___f_939_;
v___y_895_ = v_a_938_;
v___y_896_ = v_a_750_;
v___y_897_ = v_a_751_;
goto v___jp_893_;
}
else
{
lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_940_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7);
v___x_941_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_760_, v_options_759_, v___x_940_);
if (v___x_941_ == 0)
{
v___y_894_ = v___f_939_;
v___y_895_ = v_a_938_;
v___y_896_ = v_a_750_;
v___y_897_ = v_a_751_;
goto v___jp_893_;
}
else
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___y_950_; uint8_t v___y_951_; 
v___x_942_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__8));
v___x_943_ = lean_array_get_size(v_a_938_);
v___x_944_ = l_Nat_reprFast(v___x_943_);
v___x_945_ = lean_string_append(v___x_942_, v___x_944_);
lean_dec_ref(v___x_944_);
v___x_946_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__10));
v___x_947_ = lean_string_append(v___x_945_, v___x_946_);
v___x_948_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_948_, 0, v___x_947_);
v___x_949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_949_, 0, v___x_948_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0(v___x_763_, v___x_949_, v_a_750_, v_a_751_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
if (v___y_951_ == 0)
{
lean_dec(v___y_950_);
v___y_894_ = v___f_939_;
v___y_895_ = v_a_938_;
v___y_896_ = v_a_750_;
v___y_897_ = v_a_751_;
goto v___jp_893_;
}
else
{
uint8_t v_tag_952_; 
lean_dec_ref(v___f_939_);
lean_dec_ref(v_a_938_);
v_tag_952_ = 1;
struct lean_results_1 _res = {v___y_950_, v_tag_952_};
return _res;
}
}
}
}
v___jp_953_:
{
if (lean_ptr_tag(v___y_954_) == 0)
{
lean_object* v_a_955_; 
v_a_955_ = lean_ctor_get(v___y_954_, 0);
lean_inc(v_a_955_);
lean_dec_ref_known(v___y_954_, 1);
v_a_938_ = v_a_955_;
goto v___jp_937_;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_954_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_954_);
lean_dec_ref(v___y_954_);
return _res;
}
}
}
else
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; uint8_t v_tag_1070_; 
v___x_1066_ = lean_io_error_to_string(v___y_757_);
v___x_1067_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1067_, 0, v___x_1066_);
v___x_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1067_);
lean_inc(v_ref_754_);
v___x_1069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1069_, 0, v_ref_754_);
lean_ctor_set(v___x_1069_, 1, v___x_1068_);
v_tag_1070_ = 1;
struct lean_results_1 _res = {v___x_1069_, v_tag_1070_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_load___boxed(lean_object* v_lratPath_1071_, lean_object* v_trimProofs_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
uint8_t v_trimProofs_boxed_1076_; lean_object* v_res_1077_; 
v_trimProofs_boxed_1076_ = lean_unbox(v_trimProofs_1072_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_load(v_lratPath_1071_, v_trimProofs_boxed_1076_, v_a_1073_, v_a_1074_);
v_res_1077_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1077_, 0, _res.v0);
}
lean_dec(v_a_1074_);
lean_dec_ref(v_a_1073_);
lean_dec_ref(v_lratPath_1071_);
return v_res_1077_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5(lean_object* v_00_u03b1_1078_, lean_object* v_x_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_x_1079_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1085_, lean_object* v_x_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v_res_1090_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5(v_00_u03b1_1085_, v_x_1086_, v___y_1087_, v___y_1088_);
v_res_1090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1090_, 0, _res.v0);
}
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec_ref(v_x_1086_);
return v_res_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5(lean_object* v_00_u03b1_1091_, lean_object* v_msg_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___redArg(v_msg_1092_, v___y_1093_, v___y_1094_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5___boxed(lean_object* v_00_u03b1_1098_, lean_object* v_msg_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__5(v_00_u03b1_1098_, v_msg_1099_, v___y_1100_, v___y_1101_);
v_res_1103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1103_, 0, _res.v0);
}
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
return v_res_1103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(lean_object* v_lratPath_1104_, uint8_t v_trimProofs_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_){
_start:
{
lean_object* v___y_1109_; uint8_t v___y_1110_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_load(v_lratPath_1104_, v_trimProofs_1105_, v_a_1106_, v_a_1107_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
if (v___y_1110_ == 0)
{
lean_object* v___x_1111_; uint8_t v_tag_1112_; 
v___x_1111_ = l_Std_Tactic_BVDecide_LRAT_lratProofToString(v___y_1109_);
lean_dec(v___y_1109_);
v_tag_1112_ = 0;
struct lean_results_1 _res = {v___x_1111_, v_tag_1112_};
return _res;
}
else
{
uint8_t v_tag_1113_; 
v_tag_1113_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1113_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile___boxed(lean_object* v_lratPath_1114_, lean_object* v_trimProofs_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_){
_start:
{
uint8_t v_trimProofs_boxed_1119_; lean_object* v_res_1120_; 
v_trimProofs_boxed_1119_ = lean_unbox(v_trimProofs_1115_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_1114_, v_trimProofs_boxed_1119_, v_a_1116_, v_a_1117_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec(v_a_1117_);
lean_dec_ref(v_a_1116_);
lean_dec_ref(v_lratPath_1114_);
return v_res_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___lam__0(lean_object* v_snd_1121_, lean_object* v_ref_1122_, lean_object* v_a_x3f_1123_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = lean_io_remove_file(v_snd_1121_);
if (lean_ptr_tag(v___x_1125_) == 0)
{
lean_object* v_a_1126_; uint8_t v_tag_1127_; 
lean_dec(v_ref_1122_);
v_a_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc(v_a_1126_);
lean_dec_ref_known(v___x_1125_, 1);
v_tag_1127_ = 0;
struct lean_results_1 _res = {v_a_1126_, v_tag_1127_};
return _res;
}
else
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1139_; 
v_a_1128_ = lean_ctor_get(v___x_1125_, 0);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1125_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1130_ = v___x_1125_;
v_isShared_1131_ = v_isSharedCheck_1139_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v___x_1125_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1139_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v___x_1132_; lean_object* v___x_1134_; 
v___x_1132_ = lean_io_error_to_string(v_a_1128_);
if (v_isShared_1131_ == 0)
{
lean_ctor_set_tag(v___x_1130_, 3);
lean_ctor_set(v___x_1130_, 0, v___x_1132_);
v___x_1134_ = v___x_1130_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1132_);
v___x_1134_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; uint8_t v_tag_1137_; 
v___x_1135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
v___x_1136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1136_, 0, v_ref_1122_);
lean_ctor_set(v___x_1136_, 1, v___x_1135_);
v_tag_1137_ = 1;
struct lean_results_1 _res = {v___x_1136_, v_tag_1137_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___lam__0___boxed(lean_object* v_snd_1140_, lean_object* v_ref_1141_, lean_object* v_a_x3f_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v_res_1144_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___lam__0(v_snd_1140_, v_ref_1141_, v_a_x3f_1142_);
v_res_1144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1144_, 0, _res.v0);
}
lean_dec(v_a_x3f_1142_);
lean_dec_ref(v_snd_1140_);
return v_res_1144_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg(lean_object* v_f_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v_ref_1149_; lean_object* v___x_1150_; 
v_ref_1149_ = lean_ctor_get(v___y_1146_, 2);
v___x_1150_ = lean_io_create_tempfile();
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_object* v_a_1151_; lean_object* v_fst_1152_; lean_object* v_snd_1153_; lean_object* v_r_1154_; 
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1151_);
lean_dec_ref_known(v___x_1150_, 1);
v_fst_1152_ = lean_ctor_get(v_a_1151_, 0);
lean_inc(v_fst_1152_);
v_snd_1153_ = lean_ctor_get(v_a_1151_, 1);
lean_inc_n(v_snd_1153_, 2);
lean_dec(v_a_1151_);
lean_inc(v___y_1147_);
lean_inc_ref(v___y_1146_);
v_r_1154_ = lean_apply_5(v_f_1145_, v_fst_1152_, v_snd_1153_, v___y_1146_, v___y_1147_, lean_box(0));
if (lean_ptr_tag(v_r_1154_) == 0)
{
lean_object* v_a_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1166_; 
v_a_1155_ = lean_ctor_get(v_r_1154_, 0);
v_isSharedCheck_1166_ = !lean_is_exclusive(v_r_1154_);
if (v_isSharedCheck_1166_ == 0)
{
v___x_1157_ = v_r_1154_;
v_isShared_1158_ = v_isSharedCheck_1166_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_a_1155_);
lean_dec(v_r_1154_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1166_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v___x_1160_; 
lean_inc(v_a_1155_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set_tag(v___x_1157_, 1);
v___x_1160_ = v___x_1157_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v_a_1155_);
v___x_1160_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___y_1161_; uint8_t v___y_1162_; 
lean_inc(v_ref_1149_);
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___lam__0(v_snd_1153_, v_ref_1149_, v___x_1160_);
v___y_1161_ = _res.v0;
v___y_1162_ = _res.v1;
}
lean_dec_ref(v___x_1160_);
lean_dec(v_snd_1153_);
if (v___y_1162_ == 0)
{
uint8_t v_tag_1163_; 
lean_dec(v___y_1161_);
v_tag_1163_ = 0;
struct lean_results_1 _res = {v_a_1155_, v_tag_1163_};
return _res;
}
else
{
uint8_t v_tag_1164_; 
lean_dec(v_a_1155_);
v_tag_1164_ = 1;
struct lean_results_1 _res = {v___y_1161_, v_tag_1164_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1167_; lean_object* v___x_1168_; lean_object* v___y_1169_; uint8_t v___y_1170_; 
v_a_1167_ = lean_ctor_get(v_r_1154_, 0);
lean_inc(v_a_1167_);
lean_dec_ref_known(v_r_1154_, 1);
v___x_1168_ = lean_box(0);
lean_inc(v_ref_1149_);
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___lam__0(v_snd_1153_, v_ref_1149_, v___x_1168_);
v___y_1169_ = _res.v0;
v___y_1170_ = _res.v1;
}
lean_dec(v_snd_1153_);
if (v___y_1170_ == 0)
{
uint8_t v_tag_1171_; 
lean_dec(v___y_1169_);
v_tag_1171_ = 1;
struct lean_results_1 _res = {v_a_1167_, v_tag_1171_};
return _res;
}
else
{
uint8_t v_tag_1172_; 
lean_dec(v_a_1167_);
v_tag_1172_ = 1;
struct lean_results_1 _res = {v___y_1169_, v_tag_1172_};
return _res;
}
}
}
else
{
lean_object* v_a_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1184_; 
lean_dec_ref(v_f_1145_);
v_a_1173_ = lean_ctor_get(v___x_1150_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1175_ = v___x_1150_;
v_isShared_1176_ = v_isSharedCheck_1184_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_a_1173_);
lean_dec(v___x_1150_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1184_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1177_; lean_object* v___x_1179_; 
v___x_1177_ = lean_io_error_to_string(v_a_1173_);
if (v_isShared_1176_ == 0)
{
lean_ctor_set_tag(v___x_1175_, 3);
lean_ctor_set(v___x_1175_, 0, v___x_1177_);
v___x_1179_ = v___x_1175_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1177_);
v___x_1179_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v_tag_1182_; 
v___x_1180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
lean_inc(v_ref_1149_);
v___x_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1181_, 0, v_ref_1149_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v_tag_1182_ = 1;
struct lean_results_1 _res = {v___x_1181_, v_tag_1182_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg___boxed(lean_object* v_f_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v_res_1189_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg(v_f_1185_, v___y_1186_, v___y_1187_);
v_res_1189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1189_, 0, _res.v0);
}
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
return v_res_1189_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3(lean_object* v_00_u03b1_1190_, lean_object* v_f_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
return l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg(v_f_1191_, v___y_1192_, v___y_1193_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___boxed(lean_object* v_00_u03b1_1197_, lean_object* v_f_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_res_1202_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3(v_00_u03b1_1197_, v_f_1198_, v___y_1199_, v___y_1200_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__0(lean_object* v_cnf_1203_, lean_object* v_x_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Std_Internal_Sat_CNF_dimacs(v_cnf_1203_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__0___boxed(lean_object* v_cnf_1206_, lean_object* v_x_1207_){
_start:
{
lean_object* v_res_1208_; 
v_res_1208_ = l_Lean_Meta_Tactic_BVDecide_runExternal___lam__0(v_cnf_1206_, v_x_1207_);
lean_dec_ref(v_cnf_1206_);
return v_res_1208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1(lean_object* v_x_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_){
_start:
{
lean_object* v___x_1218_; uint8_t v_tag_1219_; 
v___x_1218_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___closed__2));
v_tag_1219_ = 0;
struct lean_results_1 _res = {v___x_1218_, v_tag_1219_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1___boxed(lean_object* v_x_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v_res_1224_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal___lam__1(v_x_1220_, v___y_1221_, v___y_1222_);
v_res_1224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1224_, 0, _res.v0);
}
lean_dec(v___y_1222_);
lean_dec_ref(v___y_1221_);
lean_dec_ref(v_x_1220_);
return v_res_1224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2(lean_object* v_x_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v___x_1234_; uint8_t v_tag_1235_; 
v___x_1234_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___closed__2));
v_tag_1235_ = 0;
struct lean_results_1 _res = {v___x_1234_, v_tag_1235_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2___boxed(lean_object* v_x_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v_res_1240_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal___lam__2(v_x_1236_, v___y_1237_, v___y_1238_);
v_res_1240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1240_, 0, _res.v0);
}
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec_ref(v_x_1236_);
return v_res_1240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3(lean_object* v_x_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
lean_object* v___x_1250_; uint8_t v_tag_1251_; 
v___x_1250_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___closed__2));
v_tag_1251_ = 0;
struct lean_results_1 _res = {v___x_1250_, v_tag_1251_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3___boxed(lean_object* v_x_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v_res_1256_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal___lam__3(v_x_1252_, v___y_1253_, v___y_1254_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec(v___y_1254_);
lean_dec_ref(v___y_1253_);
lean_dec_ref(v_x_1252_);
return v_res_1256_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2_spec__4(lean_object* v_e_1257_){
_start:
{
if (lean_ptr_tag(v_e_1257_) == 0)
{
uint8_t v___x_1258_; 
v___x_1258_ = 2;
return v___x_1258_;
}
else
{
uint8_t v___x_1259_; 
v___x_1259_ = 0;
return v___x_1259_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2_spec__4___boxed(lean_object* v_e_1260_){
_start:
{
uint8_t v_res_1261_; lean_object* v_r_1262_; 
v_res_1261_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2_spec__4(v_e_1260_);
lean_dec_ref(v_e_1260_);
v_r_1262_ = lean_box(v_res_1261_);
return v_r_1262_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2(lean_object* v_cls_1263_, uint8_t v_collapsed_1264_, lean_object* v_tag_1265_, lean_object* v_opts_1266_, uint8_t v_clsEnabled_1267_, lean_object* v_oldTraces_1268_, lean_object* v_msg_1269_, lean_object* v_resStartStop_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v_fst_1274_; lean_object* v_snd_1275_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v_data_1279_; lean_object* v_fst_1284_; lean_object* v_snd_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; lean_object* v___y_1289_; lean_object* v_a_1290_; uint8_t v___y_1305_; double v___y_1338_; 
v_fst_1274_ = lean_ctor_get(v_resStartStop_1270_, 0);
lean_inc(v_fst_1274_);
v_snd_1275_ = lean_ctor_get(v_resStartStop_1270_, 1);
lean_inc(v_snd_1275_);
lean_dec_ref(v_resStartStop_1270_);
v_fst_1284_ = lean_ctor_get(v_snd_1275_, 0);
lean_inc(v_fst_1284_);
v_snd_1285_ = lean_ctor_get(v_snd_1275_, 1);
lean_inc(v_snd_1285_);
lean_dec(v_snd_1275_);
v___x_1286_ = l_Lean_trace_profiler;
v___x_1287_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_1266_, v___x_1286_);
if (v___x_1287_ == 0)
{
v___y_1305_ = v___x_1287_;
goto v___jp_1304_;
}
else
{
lean_object* v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1344_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_1266_, v___x_1343_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1345_; lean_object* v___x_1346_; double v___x_1347_; double v___x_1348_; double v___x_1349_; 
v___x_1345_ = l_Lean_trace_profiler_threshold;
v___x_1346_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_1266_, v___x_1345_);
v___x_1347_ = lean_float_of_nat(v___x_1346_);
lean_dec(v___x_1346_);
v___x_1348_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1349_ = lean_float_div(v___x_1347_, v___x_1348_);
v___y_1338_ = v___x_1349_;
goto v___jp_1337_;
}
else
{
lean_object* v___x_1350_; lean_object* v___x_1351_; double v___x_1352_; 
v___x_1350_ = l_Lean_trace_profiler_threshold;
v___x_1351_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_1266_, v___x_1350_);
v___x_1352_ = lean_float_of_nat(v___x_1351_);
lean_dec(v___x_1351_);
v___y_1338_ = v___x_1352_;
goto v___jp_1337_;
}
}
v___jp_1276_:
{
lean_object* v___y_1280_; uint8_t v___y_1281_; 
lean_inc(v___y_1278_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4(v_oldTraces_1268_, v_data_1279_, v___y_1278_, v___y_1277_, v___y_1271_, v___y_1272_);
v___y_1280_ = _res.v0;
v___y_1281_ = _res.v1;
}
if (v___y_1281_ == 0)
{
lean_object* v___y_1282_; uint8_t v___y_1283_; 
lean_dec(v___y_1280_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_1274_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
lean_dec(v_fst_1274_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
else
{
lean_dec(v_fst_1274_);
struct lean_results_1 _res = {v___y_1280_, v___y_1281_};
return _res;
}
}
v___jp_1288_:
{
uint8_t v_result_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; double v___x_1294_; lean_object* v_data_1295_; 
v_result_1291_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2_spec__4(v_fst_1274_);
v___x_1292_ = lean_box(v_result_1291_);
v___x_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
v___x_1294_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1265_);
lean_inc_ref(v___x_1293_);
lean_inc(v_cls_1263_);
v_data_1295_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1295_, 0, v_cls_1263_);
lean_ctor_set(v_data_1295_, 1, v___x_1293_);
lean_ctor_set(v_data_1295_, 2, v_tag_1265_);
lean_ctor_set_float(v_data_1295_, sizeof(void*)*3, v___x_1294_);
lean_ctor_set_float(v_data_1295_, sizeof(void*)*3 + 8, v___x_1294_);
lean_ctor_set_uint8(v_data_1295_, sizeof(void*)*3 + 16, v_collapsed_1264_);
if (v___x_1287_ == 0)
{
lean_dec_ref_known(v___x_1293_, 1);
lean_dec(v_snd_1285_);
lean_dec(v_fst_1284_);
lean_dec_ref(v_tag_1265_);
lean_dec(v_cls_1263_);
v___y_1277_ = v_a_1290_;
v___y_1278_ = v___y_1289_;
v_data_1279_ = v_data_1295_;
goto v___jp_1276_;
}
else
{
lean_object* v_data_1296_; double v___x_1297_; double v___x_1298_; 
lean_dec_ref_known(v_data_1295_, 3);
v_data_1296_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1296_, 0, v_cls_1263_);
lean_ctor_set(v_data_1296_, 1, v___x_1293_);
lean_ctor_set(v_data_1296_, 2, v_tag_1265_);
v___x_1297_ = lean_unbox_float(v_fst_1284_);
lean_dec(v_fst_1284_);
lean_ctor_set_float(v_data_1296_, sizeof(void*)*3, v___x_1297_);
v___x_1298_ = lean_unbox_float(v_snd_1285_);
lean_dec(v_snd_1285_);
lean_ctor_set_float(v_data_1296_, sizeof(void*)*3 + 8, v___x_1298_);
lean_ctor_set_uint8(v_data_1296_, sizeof(void*)*3 + 16, v_collapsed_1264_);
v___y_1277_ = v_a_1290_;
v___y_1278_ = v___y_1289_;
v_data_1279_ = v_data_1296_;
goto v___jp_1276_;
}
}
v___jp_1299_:
{
lean_object* v_ref_1300_; lean_object* v___x_1301_; 
v_ref_1300_ = lean_ctor_get(v___y_1271_, 2);
lean_inc(v___y_1272_);
lean_inc_ref(v___y_1271_);
lean_inc(v_fst_1274_);
v___x_1301_ = lean_apply_4(v_msg_1269_, v_fst_1274_, v___y_1271_, v___y_1272_, lean_box(0));
if (lean_ptr_tag(v___x_1301_) == 0)
{
lean_object* v_a_1302_; 
v_a_1302_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1302_);
lean_dec_ref_known(v___x_1301_, 1);
v___y_1289_ = v_ref_1300_;
v_a_1290_ = v_a_1302_;
goto v___jp_1288_;
}
else
{
lean_object* v___x_1303_; 
lean_dec_ref_known(v___x_1301_, 1);
v___x_1303_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1);
v___y_1289_ = v_ref_1300_;
v_a_1290_ = v___x_1303_;
goto v___jp_1288_;
}
}
v___jp_1304_:
{
if (v_clsEnabled_1267_ == 0)
{
if (v___y_1305_ == 0)
{
lean_object* v___x_1306_; lean_object* v_traceState_1307_; lean_object* v_env_1308_; lean_object* v_nextMacroScope_1309_; lean_object* v_ngen_1310_; lean_object* v_auxDeclNGen_1311_; lean_object* v_cache_1312_; lean_object* v_recordedDeps_1313_; lean_object* v_messages_1314_; lean_object* v_infoState_1315_; lean_object* v_snapshotTasks_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1336_; 
lean_dec(v_snd_1285_);
lean_dec(v_fst_1284_);
lean_dec_ref(v_msg_1269_);
lean_dec_ref(v_tag_1265_);
lean_dec(v_cls_1263_);
v___x_1306_ = lean_st_ref_take(v___y_1272_);
v_traceState_1307_ = lean_ctor_get(v___x_1306_, 4);
v_env_1308_ = lean_ctor_get(v___x_1306_, 0);
v_nextMacroScope_1309_ = lean_ctor_get(v___x_1306_, 1);
v_ngen_1310_ = lean_ctor_get(v___x_1306_, 2);
v_auxDeclNGen_1311_ = lean_ctor_get(v___x_1306_, 3);
v_cache_1312_ = lean_ctor_get(v___x_1306_, 5);
v_recordedDeps_1313_ = lean_ctor_get(v___x_1306_, 6);
v_messages_1314_ = lean_ctor_get(v___x_1306_, 7);
v_infoState_1315_ = lean_ctor_get(v___x_1306_, 8);
v_snapshotTasks_1316_ = lean_ctor_get(v___x_1306_, 9);
v_isSharedCheck_1336_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1336_ == 0)
{
v___x_1318_ = v___x_1306_;
v_isShared_1319_ = v_isSharedCheck_1336_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_snapshotTasks_1316_);
lean_inc(v_infoState_1315_);
lean_inc(v_messages_1314_);
lean_inc(v_recordedDeps_1313_);
lean_inc(v_cache_1312_);
lean_inc(v_traceState_1307_);
lean_inc(v_auxDeclNGen_1311_);
lean_inc(v_ngen_1310_);
lean_inc(v_nextMacroScope_1309_);
lean_inc(v_env_1308_);
lean_dec(v___x_1306_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1336_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
uint64_t v_tid_1320_; lean_object* v_traces_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1335_; 
v_tid_1320_ = lean_ctor_get_uint64(v_traceState_1307_, sizeof(void*)*1);
v_traces_1321_ = lean_ctor_get(v_traceState_1307_, 0);
v_isSharedCheck_1335_ = !lean_is_exclusive(v_traceState_1307_);
if (v_isSharedCheck_1335_ == 0)
{
v___x_1323_ = v_traceState_1307_;
v_isShared_1324_ = v_isSharedCheck_1335_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_traces_1321_);
lean_dec(v_traceState_1307_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1335_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1325_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1268_, v_traces_1321_);
lean_dec_ref(v_traces_1321_);
if (v_isShared_1324_ == 0)
{
lean_ctor_set(v___x_1323_, 0, v___x_1325_);
v___x_1327_ = v___x_1323_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v___x_1325_);
lean_ctor_set_uint64(v_reuseFailAlloc_1334_, sizeof(void*)*1, v_tid_1320_);
v___x_1327_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
lean_object* v___x_1329_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1327_);
v___x_1329_ = v___x_1318_;
goto v_reusejp_1328_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_env_1308_);
lean_ctor_set(v_reuseFailAlloc_1333_, 1, v_nextMacroScope_1309_);
lean_ctor_set(v_reuseFailAlloc_1333_, 2, v_ngen_1310_);
lean_ctor_set(v_reuseFailAlloc_1333_, 3, v_auxDeclNGen_1311_);
lean_ctor_set(v_reuseFailAlloc_1333_, 4, v___x_1327_);
lean_ctor_set(v_reuseFailAlloc_1333_, 5, v_cache_1312_);
lean_ctor_set(v_reuseFailAlloc_1333_, 6, v_recordedDeps_1313_);
lean_ctor_set(v_reuseFailAlloc_1333_, 7, v_messages_1314_);
lean_ctor_set(v_reuseFailAlloc_1333_, 8, v_infoState_1315_);
lean_ctor_set(v_reuseFailAlloc_1333_, 9, v_snapshotTasks_1316_);
v___x_1329_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1328_;
}
v_reusejp_1328_:
{
lean_object* v___x_1330_; lean_object* v___y_1331_; uint8_t v___y_1332_; 
v___x_1330_ = lean_st_ref_put(v___y_1272_, v___x_1329_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_1274_);
v___y_1331_ = _res.v0;
v___y_1332_ = _res.v1;
}
lean_dec(v_fst_1274_);
struct lean_results_1 _res = {v___y_1331_, v___y_1332_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1299_;
}
}
else
{
goto v___jp_1299_;
}
}
v___jp_1337_:
{
double v___x_1339_; double v___x_1340_; double v___x_1341_; uint8_t v___x_1342_; 
v___x_1339_ = lean_unbox_float(v_snd_1285_);
v___x_1340_ = lean_unbox_float(v_fst_1284_);
v___x_1341_ = lean_float_sub(v___x_1339_, v___x_1340_);
v___x_1342_ = lean_float_decLt(v___y_1338_, v___x_1341_);
v___y_1305_ = v___x_1342_;
goto v___jp_1304_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2___boxed(lean_object* v_cls_1353_, lean_object* v_collapsed_1354_, lean_object* v_tag_1355_, lean_object* v_opts_1356_, lean_object* v_clsEnabled_1357_, lean_object* v_oldTraces_1358_, lean_object* v_msg_1359_, lean_object* v_resStartStop_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
uint8_t v_collapsed_boxed_1364_; uint8_t v_clsEnabled_boxed_1365_; lean_object* v_res_1366_; 
v_collapsed_boxed_1364_ = lean_unbox(v_collapsed_1354_);
v_clsEnabled_boxed_1365_ = lean_unbox(v_clsEnabled_1357_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2(v_cls_1353_, v_collapsed_boxed_1364_, v_tag_1355_, v_opts_1356_, v_clsEnabled_boxed_1365_, v_oldTraces_1358_, v_msg_1359_, v_resStartStop_1360_, v___y_1361_, v___y_1362_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec_ref(v_opts_1356_);
return v_res_1366_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0_spec__0(lean_object* v_e_1367_){
_start:
{
if (lean_ptr_tag(v_e_1367_) == 0)
{
uint8_t v___x_1368_; 
v___x_1368_ = 2;
return v___x_1368_;
}
else
{
uint8_t v___x_1369_; 
v___x_1369_ = 0;
return v___x_1369_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0_spec__0___boxed(lean_object* v_e_1370_){
_start:
{
uint8_t v_res_1371_; lean_object* v_r_1372_; 
v_res_1371_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0_spec__0(v_e_1370_);
lean_dec_ref(v_e_1370_);
v_r_1372_ = lean_box(v_res_1371_);
return v_r_1372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0(lean_object* v_cls_1373_, uint8_t v_collapsed_1374_, lean_object* v_tag_1375_, lean_object* v_opts_1376_, uint8_t v_clsEnabled_1377_, lean_object* v_oldTraces_1378_, lean_object* v_msg_1379_, lean_object* v_resStartStop_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v_fst_1384_; lean_object* v_snd_1385_; lean_object* v___y_1387_; lean_object* v___y_1388_; lean_object* v_data_1389_; lean_object* v_fst_1395_; lean_object* v_snd_1396_; lean_object* v___x_1397_; uint8_t v___x_1398_; lean_object* v___y_1400_; lean_object* v_a_1401_; uint8_t v___y_1416_; double v___y_1449_; 
v_fst_1384_ = lean_ctor_get(v_resStartStop_1380_, 0);
lean_inc(v_fst_1384_);
v_snd_1385_ = lean_ctor_get(v_resStartStop_1380_, 1);
lean_inc(v_snd_1385_);
lean_dec_ref(v_resStartStop_1380_);
v_fst_1395_ = lean_ctor_get(v_snd_1385_, 0);
lean_inc(v_fst_1395_);
v_snd_1396_ = lean_ctor_get(v_snd_1385_, 1);
lean_inc(v_snd_1396_);
lean_dec(v_snd_1385_);
v___x_1397_ = l_Lean_trace_profiler;
v___x_1398_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_1376_, v___x_1397_);
if (v___x_1398_ == 0)
{
v___y_1416_ = v___x_1398_;
goto v___jp_1415_;
}
else
{
lean_object* v___x_1454_; uint8_t v___x_1455_; 
v___x_1454_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1455_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_1376_, v___x_1454_);
if (v___x_1455_ == 0)
{
lean_object* v___x_1456_; lean_object* v___x_1457_; double v___x_1458_; double v___x_1459_; double v___x_1460_; 
v___x_1456_ = l_Lean_trace_profiler_threshold;
v___x_1457_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_1376_, v___x_1456_);
v___x_1458_ = lean_float_of_nat(v___x_1457_);
lean_dec(v___x_1457_);
v___x_1459_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1460_ = lean_float_div(v___x_1458_, v___x_1459_);
v___y_1449_ = v___x_1460_;
goto v___jp_1448_;
}
else
{
lean_object* v___x_1461_; lean_object* v___x_1462_; double v___x_1463_; 
v___x_1461_ = l_Lean_trace_profiler_threshold;
v___x_1462_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_1376_, v___x_1461_);
v___x_1463_ = lean_float_of_nat(v___x_1462_);
lean_dec(v___x_1462_);
v___y_1449_ = v___x_1463_;
goto v___jp_1448_;
}
}
v___jp_1386_:
{
lean_object* v___y_1390_; uint8_t v___y_1391_; 
lean_inc(v___y_1387_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4(v_oldTraces_1378_, v_data_1389_, v___y_1387_, v___y_1388_, v___y_1381_, v___y_1382_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
if (v___y_1391_ == 0)
{
lean_object* v___y_1392_; uint8_t v___y_1393_; 
lean_dec(v___y_1390_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_1384_);
v___y_1392_ = _res.v0;
v___y_1393_ = _res.v1;
}
lean_dec(v_fst_1384_);
struct lean_results_1 _res = {v___y_1392_, v___y_1393_};
return _res;
}
else
{
uint8_t v_tag_1394_; 
lean_dec(v_fst_1384_);
v_tag_1394_ = 1;
struct lean_results_1 _res = {v___y_1390_, v_tag_1394_};
return _res;
}
}
v___jp_1399_:
{
uint8_t v_result_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; double v___x_1405_; lean_object* v_data_1406_; 
v_result_1402_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0_spec__0(v_fst_1384_);
v___x_1403_ = lean_box(v_result_1402_);
v___x_1404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1403_);
v___x_1405_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1375_);
lean_inc_ref(v___x_1404_);
lean_inc(v_cls_1373_);
v_data_1406_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1406_, 0, v_cls_1373_);
lean_ctor_set(v_data_1406_, 1, v___x_1404_);
lean_ctor_set(v_data_1406_, 2, v_tag_1375_);
lean_ctor_set_float(v_data_1406_, sizeof(void*)*3, v___x_1405_);
lean_ctor_set_float(v_data_1406_, sizeof(void*)*3 + 8, v___x_1405_);
lean_ctor_set_uint8(v_data_1406_, sizeof(void*)*3 + 16, v_collapsed_1374_);
if (v___x_1398_ == 0)
{
lean_dec_ref_known(v___x_1404_, 1);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1395_);
lean_dec_ref(v_tag_1375_);
lean_dec(v_cls_1373_);
v___y_1387_ = v___y_1400_;
v___y_1388_ = v_a_1401_;
v_data_1389_ = v_data_1406_;
goto v___jp_1386_;
}
else
{
lean_object* v_data_1407_; double v___x_1408_; double v___x_1409_; 
lean_dec_ref_known(v_data_1406_, 3);
v_data_1407_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1407_, 0, v_cls_1373_);
lean_ctor_set(v_data_1407_, 1, v___x_1404_);
lean_ctor_set(v_data_1407_, 2, v_tag_1375_);
v___x_1408_ = lean_unbox_float(v_fst_1395_);
lean_dec(v_fst_1395_);
lean_ctor_set_float(v_data_1407_, sizeof(void*)*3, v___x_1408_);
v___x_1409_ = lean_unbox_float(v_snd_1396_);
lean_dec(v_snd_1396_);
lean_ctor_set_float(v_data_1407_, sizeof(void*)*3 + 8, v___x_1409_);
lean_ctor_set_uint8(v_data_1407_, sizeof(void*)*3 + 16, v_collapsed_1374_);
v___y_1387_ = v___y_1400_;
v___y_1388_ = v_a_1401_;
v_data_1389_ = v_data_1407_;
goto v___jp_1386_;
}
}
v___jp_1410_:
{
lean_object* v_ref_1411_; lean_object* v___x_1412_; 
v_ref_1411_ = lean_ctor_get(v___y_1381_, 2);
lean_inc(v___y_1382_);
lean_inc_ref(v___y_1381_);
lean_inc(v_fst_1384_);
v___x_1412_ = lean_apply_4(v_msg_1379_, v_fst_1384_, v___y_1381_, v___y_1382_, lean_box(0));
if (lean_ptr_tag(v___x_1412_) == 0)
{
lean_object* v_a_1413_; 
v_a_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_a_1413_);
lean_dec_ref_known(v___x_1412_, 1);
v___y_1400_ = v_ref_1411_;
v_a_1401_ = v_a_1413_;
goto v___jp_1399_;
}
else
{
lean_object* v___x_1414_; 
lean_dec_ref_known(v___x_1412_, 1);
v___x_1414_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1);
v___y_1400_ = v_ref_1411_;
v_a_1401_ = v___x_1414_;
goto v___jp_1399_;
}
}
v___jp_1415_:
{
if (v_clsEnabled_1377_ == 0)
{
if (v___y_1416_ == 0)
{
lean_object* v___x_1417_; lean_object* v_traceState_1418_; lean_object* v_env_1419_; lean_object* v_nextMacroScope_1420_; lean_object* v_ngen_1421_; lean_object* v_auxDeclNGen_1422_; lean_object* v_cache_1423_; lean_object* v_recordedDeps_1424_; lean_object* v_messages_1425_; lean_object* v_infoState_1426_; lean_object* v_snapshotTasks_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1447_; 
lean_dec(v_snd_1396_);
lean_dec(v_fst_1395_);
lean_dec_ref(v_msg_1379_);
lean_dec_ref(v_tag_1375_);
lean_dec(v_cls_1373_);
v___x_1417_ = lean_st_ref_take(v___y_1382_);
v_traceState_1418_ = lean_ctor_get(v___x_1417_, 4);
v_env_1419_ = lean_ctor_get(v___x_1417_, 0);
v_nextMacroScope_1420_ = lean_ctor_get(v___x_1417_, 1);
v_ngen_1421_ = lean_ctor_get(v___x_1417_, 2);
v_auxDeclNGen_1422_ = lean_ctor_get(v___x_1417_, 3);
v_cache_1423_ = lean_ctor_get(v___x_1417_, 5);
v_recordedDeps_1424_ = lean_ctor_get(v___x_1417_, 6);
v_messages_1425_ = lean_ctor_get(v___x_1417_, 7);
v_infoState_1426_ = lean_ctor_get(v___x_1417_, 8);
v_snapshotTasks_1427_ = lean_ctor_get(v___x_1417_, 9);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1429_ = v___x_1417_;
v_isShared_1430_ = v_isSharedCheck_1447_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_snapshotTasks_1427_);
lean_inc(v_infoState_1426_);
lean_inc(v_messages_1425_);
lean_inc(v_recordedDeps_1424_);
lean_inc(v_cache_1423_);
lean_inc(v_traceState_1418_);
lean_inc(v_auxDeclNGen_1422_);
lean_inc(v_ngen_1421_);
lean_inc(v_nextMacroScope_1420_);
lean_inc(v_env_1419_);
lean_dec(v___x_1417_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1447_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
uint64_t v_tid_1431_; lean_object* v_traces_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1446_; 
v_tid_1431_ = lean_ctor_get_uint64(v_traceState_1418_, sizeof(void*)*1);
v_traces_1432_ = lean_ctor_get(v_traceState_1418_, 0);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_traceState_1418_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1434_ = v_traceState_1418_;
v_isShared_1435_ = v_isSharedCheck_1446_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_traces_1432_);
lean_dec(v_traceState_1418_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1446_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1436_; lean_object* v___x_1438_; 
v___x_1436_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1378_, v_traces_1432_);
lean_dec_ref(v_traces_1432_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 0, v___x_1436_);
v___x_1438_ = v___x_1434_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1436_);
lean_ctor_set_uint64(v_reuseFailAlloc_1445_, sizeof(void*)*1, v_tid_1431_);
v___x_1438_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1440_; 
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 4, v___x_1438_);
v___x_1440_ = v___x_1429_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_env_1419_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v_nextMacroScope_1420_);
lean_ctor_set(v_reuseFailAlloc_1444_, 2, v_ngen_1421_);
lean_ctor_set(v_reuseFailAlloc_1444_, 3, v_auxDeclNGen_1422_);
lean_ctor_set(v_reuseFailAlloc_1444_, 4, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1444_, 5, v_cache_1423_);
lean_ctor_set(v_reuseFailAlloc_1444_, 6, v_recordedDeps_1424_);
lean_ctor_set(v_reuseFailAlloc_1444_, 7, v_messages_1425_);
lean_ctor_set(v_reuseFailAlloc_1444_, 8, v_infoState_1426_);
lean_ctor_set(v_reuseFailAlloc_1444_, 9, v_snapshotTasks_1427_);
v___x_1440_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
v___x_1441_ = lean_st_ref_put(v___y_1382_, v___x_1440_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_1384_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
lean_dec(v_fst_1384_);
struct lean_results_1 _res = {v___y_1442_, v___y_1443_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1410_;
}
}
else
{
goto v___jp_1410_;
}
}
v___jp_1448_:
{
double v___x_1450_; double v___x_1451_; double v___x_1452_; uint8_t v___x_1453_; 
v___x_1450_ = lean_unbox_float(v_snd_1396_);
v___x_1451_ = lean_unbox_float(v_fst_1395_);
v___x_1452_ = lean_float_sub(v___x_1450_, v___x_1451_);
v___x_1453_ = lean_float_decLt(v___y_1449_, v___x_1452_);
v___y_1416_ = v___x_1453_;
goto v___jp_1415_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0___boxed(lean_object* v_cls_1464_, lean_object* v_collapsed_1465_, lean_object* v_tag_1466_, lean_object* v_opts_1467_, lean_object* v_clsEnabled_1468_, lean_object* v_oldTraces_1469_, lean_object* v_msg_1470_, lean_object* v_resStartStop_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
uint8_t v_collapsed_boxed_1475_; uint8_t v_clsEnabled_boxed_1476_; lean_object* v_res_1477_; 
v_collapsed_boxed_1475_ = lean_unbox(v_collapsed_1465_);
v_clsEnabled_boxed_1476_ = lean_unbox(v_clsEnabled_1468_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0(v_cls_1464_, v_collapsed_boxed_1475_, v_tag_1466_, v_opts_1467_, v_clsEnabled_boxed_1476_, v_oldTraces_1469_, v_msg_1470_, v_resStartStop_1471_, v___y_1472_, v___y_1473_);
v_res_1477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1477_, 0, _res.v0);
}
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec_ref(v_opts_1467_);
return v_res_1477_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1_spec__2(lean_object* v_e_1478_){
_start:
{
if (lean_ptr_tag(v_e_1478_) == 0)
{
uint8_t v___x_1479_; 
v___x_1479_ = 2;
return v___x_1479_;
}
else
{
uint8_t v___x_1480_; 
v___x_1480_ = 0;
return v___x_1480_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1_spec__2___boxed(lean_object* v_e_1481_){
_start:
{
uint8_t v_res_1482_; lean_object* v_r_1483_; 
v_res_1482_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1_spec__2(v_e_1481_);
lean_dec_ref(v_e_1481_);
v_r_1483_ = lean_box(v_res_1482_);
return v_r_1483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1(lean_object* v_cls_1484_, uint8_t v_collapsed_1485_, lean_object* v_tag_1486_, lean_object* v_opts_1487_, uint8_t v_clsEnabled_1488_, lean_object* v_oldTraces_1489_, lean_object* v_msg_1490_, lean_object* v_resStartStop_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
lean_object* v_fst_1495_; lean_object* v_snd_1496_; lean_object* v___y_1498_; lean_object* v___y_1499_; lean_object* v_data_1500_; lean_object* v_fst_1506_; lean_object* v_snd_1507_; lean_object* v___x_1508_; uint8_t v___x_1509_; lean_object* v___y_1511_; lean_object* v_a_1512_; uint8_t v___y_1527_; double v___y_1560_; 
v_fst_1495_ = lean_ctor_get(v_resStartStop_1491_, 0);
lean_inc(v_fst_1495_);
v_snd_1496_ = lean_ctor_get(v_resStartStop_1491_, 1);
lean_inc(v_snd_1496_);
lean_dec_ref(v_resStartStop_1491_);
v_fst_1506_ = lean_ctor_get(v_snd_1496_, 0);
lean_inc(v_fst_1506_);
v_snd_1507_ = lean_ctor_get(v_snd_1496_, 1);
lean_inc(v_snd_1507_);
lean_dec(v_snd_1496_);
v___x_1508_ = l_Lean_trace_profiler;
v___x_1509_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_1487_, v___x_1508_);
if (v___x_1509_ == 0)
{
v___y_1527_ = v___x_1509_;
goto v___jp_1526_;
}
else
{
lean_object* v___x_1565_; uint8_t v___x_1566_; 
v___x_1565_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1566_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_opts_1487_, v___x_1565_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1567_; lean_object* v___x_1568_; double v___x_1569_; double v___x_1570_; double v___x_1571_; 
v___x_1567_ = l_Lean_trace_profiler_threshold;
v___x_1568_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_1487_, v___x_1567_);
v___x_1569_ = lean_float_of_nat(v___x_1568_);
lean_dec(v___x_1568_);
v___x_1570_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1571_ = lean_float_div(v___x_1569_, v___x_1570_);
v___y_1560_ = v___x_1571_;
goto v___jp_1559_;
}
else
{
lean_object* v___x_1572_; lean_object* v___x_1573_; double v___x_1574_; 
v___x_1572_ = l_Lean_trace_profiler_threshold;
v___x_1573_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__7(v_opts_1487_, v___x_1572_);
v___x_1574_ = lean_float_of_nat(v___x_1573_);
lean_dec(v___x_1573_);
v___y_1560_ = v___x_1574_;
goto v___jp_1559_;
}
}
v___jp_1497_:
{
lean_object* v___y_1501_; uint8_t v___y_1502_; 
lean_inc(v___y_1498_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__4(v_oldTraces_1489_, v_data_1500_, v___y_1498_, v___y_1499_, v___y_1492_, v___y_1493_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
if (v___y_1502_ == 0)
{
lean_object* v___y_1503_; uint8_t v___y_1504_; 
lean_dec(v___y_1501_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_1495_);
v___y_1503_ = _res.v0;
v___y_1504_ = _res.v1;
}
lean_dec(v_fst_1495_);
struct lean_results_1 _res = {v___y_1503_, v___y_1504_};
return _res;
}
else
{
uint8_t v_tag_1505_; 
lean_dec(v_fst_1495_);
v_tag_1505_ = 1;
struct lean_results_1 _res = {v___y_1501_, v_tag_1505_};
return _res;
}
}
v___jp_1510_:
{
uint8_t v_result_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; double v___x_1516_; lean_object* v_data_1517_; 
v_result_1513_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1_spec__2(v_fst_1495_);
v___x_1514_ = lean_box(v_result_1513_);
v___x_1515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1514_);
v___x_1516_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1486_);
lean_inc_ref(v___x_1515_);
lean_inc(v_cls_1484_);
v_data_1517_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1517_, 0, v_cls_1484_);
lean_ctor_set(v_data_1517_, 1, v___x_1515_);
lean_ctor_set(v_data_1517_, 2, v_tag_1486_);
lean_ctor_set_float(v_data_1517_, sizeof(void*)*3, v___x_1516_);
lean_ctor_set_float(v_data_1517_, sizeof(void*)*3 + 8, v___x_1516_);
lean_ctor_set_uint8(v_data_1517_, sizeof(void*)*3 + 16, v_collapsed_1485_);
if (v___x_1509_ == 0)
{
lean_dec_ref_known(v___x_1515_, 1);
lean_dec(v_snd_1507_);
lean_dec(v_fst_1506_);
lean_dec_ref(v_tag_1486_);
lean_dec(v_cls_1484_);
v___y_1498_ = v___y_1511_;
v___y_1499_ = v_a_1512_;
v_data_1500_ = v_data_1517_;
goto v___jp_1497_;
}
else
{
lean_object* v_data_1518_; double v___x_1519_; double v___x_1520_; 
lean_dec_ref_known(v_data_1517_, 3);
v_data_1518_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1518_, 0, v_cls_1484_);
lean_ctor_set(v_data_1518_, 1, v___x_1515_);
lean_ctor_set(v_data_1518_, 2, v_tag_1486_);
v___x_1519_ = lean_unbox_float(v_fst_1506_);
lean_dec(v_fst_1506_);
lean_ctor_set_float(v_data_1518_, sizeof(void*)*3, v___x_1519_);
v___x_1520_ = lean_unbox_float(v_snd_1507_);
lean_dec(v_snd_1507_);
lean_ctor_set_float(v_data_1518_, sizeof(void*)*3 + 8, v___x_1520_);
lean_ctor_set_uint8(v_data_1518_, sizeof(void*)*3 + 16, v_collapsed_1485_);
v___y_1498_ = v___y_1511_;
v___y_1499_ = v_a_1512_;
v_data_1500_ = v_data_1518_;
goto v___jp_1497_;
}
}
v___jp_1521_:
{
lean_object* v_ref_1522_; lean_object* v___x_1523_; 
v_ref_1522_ = lean_ctor_get(v___y_1492_, 2);
lean_inc(v___y_1493_);
lean_inc_ref(v___y_1492_);
lean_inc(v_fst_1495_);
v___x_1523_ = lean_apply_4(v_msg_1490_, v_fst_1495_, v___y_1492_, v___y_1493_, lean_box(0));
if (lean_ptr_tag(v___x_1523_) == 0)
{
lean_object* v_a_1524_; 
v_a_1524_ = lean_ctor_get(v___x_1523_, 0);
lean_inc(v_a_1524_);
lean_dec_ref_known(v___x_1523_, 1);
v___y_1511_ = v_ref_1522_;
v_a_1512_ = v_a_1524_;
goto v___jp_1510_;
}
else
{
lean_object* v___x_1525_; 
lean_dec_ref_known(v___x_1523_, 1);
v___x_1525_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3___closed__1);
v___y_1511_ = v_ref_1522_;
v_a_1512_ = v___x_1525_;
goto v___jp_1510_;
}
}
v___jp_1526_:
{
if (v_clsEnabled_1488_ == 0)
{
if (v___y_1527_ == 0)
{
lean_object* v___x_1528_; lean_object* v_traceState_1529_; lean_object* v_env_1530_; lean_object* v_nextMacroScope_1531_; lean_object* v_ngen_1532_; lean_object* v_auxDeclNGen_1533_; lean_object* v_cache_1534_; lean_object* v_recordedDeps_1535_; lean_object* v_messages_1536_; lean_object* v_infoState_1537_; lean_object* v_snapshotTasks_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1558_; 
lean_dec(v_snd_1507_);
lean_dec(v_fst_1506_);
lean_dec_ref(v_msg_1490_);
lean_dec_ref(v_tag_1486_);
lean_dec(v_cls_1484_);
v___x_1528_ = lean_st_ref_take(v___y_1493_);
v_traceState_1529_ = lean_ctor_get(v___x_1528_, 4);
v_env_1530_ = lean_ctor_get(v___x_1528_, 0);
v_nextMacroScope_1531_ = lean_ctor_get(v___x_1528_, 1);
v_ngen_1532_ = lean_ctor_get(v___x_1528_, 2);
v_auxDeclNGen_1533_ = lean_ctor_get(v___x_1528_, 3);
v_cache_1534_ = lean_ctor_get(v___x_1528_, 5);
v_recordedDeps_1535_ = lean_ctor_get(v___x_1528_, 6);
v_messages_1536_ = lean_ctor_get(v___x_1528_, 7);
v_infoState_1537_ = lean_ctor_get(v___x_1528_, 8);
v_snapshotTasks_1538_ = lean_ctor_get(v___x_1528_, 9);
v_isSharedCheck_1558_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1540_ = v___x_1528_;
v_isShared_1541_ = v_isSharedCheck_1558_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_snapshotTasks_1538_);
lean_inc(v_infoState_1537_);
lean_inc(v_messages_1536_);
lean_inc(v_recordedDeps_1535_);
lean_inc(v_cache_1534_);
lean_inc(v_traceState_1529_);
lean_inc(v_auxDeclNGen_1533_);
lean_inc(v_ngen_1532_);
lean_inc(v_nextMacroScope_1531_);
lean_inc(v_env_1530_);
lean_dec(v___x_1528_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1558_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
uint64_t v_tid_1542_; lean_object* v_traces_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1557_; 
v_tid_1542_ = lean_ctor_get_uint64(v_traceState_1529_, sizeof(void*)*1);
v_traces_1543_ = lean_ctor_get(v_traceState_1529_, 0);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_traceState_1529_);
if (v_isSharedCheck_1557_ == 0)
{
v___x_1545_ = v_traceState_1529_;
v_isShared_1546_ = v_isSharedCheck_1557_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_traces_1543_);
lean_dec(v_traceState_1529_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1557_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1547_; lean_object* v___x_1549_; 
v___x_1547_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1489_, v_traces_1543_);
lean_dec_ref(v_traces_1543_);
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 0, v___x_1547_);
v___x_1549_ = v___x_1545_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v___x_1547_);
lean_ctor_set_uint64(v_reuseFailAlloc_1556_, sizeof(void*)*1, v_tid_1542_);
v___x_1549_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
lean_object* v___x_1551_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 4, v___x_1549_);
v___x_1551_ = v___x_1540_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_env_1530_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_nextMacroScope_1531_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_ngen_1532_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v_auxDeclNGen_1533_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v___x_1549_);
lean_ctor_set(v_reuseFailAlloc_1555_, 5, v_cache_1534_);
lean_ctor_set(v_reuseFailAlloc_1555_, 6, v_recordedDeps_1535_);
lean_ctor_set(v_reuseFailAlloc_1555_, 7, v_messages_1536_);
lean_ctor_set(v_reuseFailAlloc_1555_, 8, v_infoState_1537_);
lean_ctor_set(v_reuseFailAlloc_1555_, 9, v_snapshotTasks_1538_);
v___x_1551_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1552_; lean_object* v___y_1553_; uint8_t v___y_1554_; 
v___x_1552_ = lean_st_ref_put(v___y_1493_, v___x_1551_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__3_spec__5___redArg(v_fst_1495_);
v___y_1553_ = _res.v0;
v___y_1554_ = _res.v1;
}
lean_dec(v_fst_1495_);
struct lean_results_1 _res = {v___y_1553_, v___y_1554_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1521_;
}
}
else
{
goto v___jp_1521_;
}
}
v___jp_1559_:
{
double v___x_1561_; double v___x_1562_; double v___x_1563_; uint8_t v___x_1564_; 
v___x_1561_ = lean_unbox_float(v_snd_1507_);
v___x_1562_ = lean_unbox_float(v_fst_1506_);
v___x_1563_ = lean_float_sub(v___x_1561_, v___x_1562_);
v___x_1564_ = lean_float_decLt(v___y_1560_, v___x_1563_);
v___y_1527_ = v___x_1564_;
goto v___jp_1526_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1___boxed(lean_object* v_cls_1575_, lean_object* v_collapsed_1576_, lean_object* v_tag_1577_, lean_object* v_opts_1578_, lean_object* v_clsEnabled_1579_, lean_object* v_oldTraces_1580_, lean_object* v_msg_1581_, lean_object* v_resStartStop_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_){
_start:
{
uint8_t v_collapsed_boxed_1586_; uint8_t v_clsEnabled_boxed_1587_; lean_object* v_res_1588_; 
v_collapsed_boxed_1586_ = lean_unbox(v_collapsed_1576_);
v_clsEnabled_boxed_1587_ = lean_unbox(v_clsEnabled_1579_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1(v_cls_1575_, v_collapsed_boxed_1586_, v_tag_1577_, v_opts_1578_, v_clsEnabled_boxed_1587_, v_oldTraces_1580_, v_msg_1581_, v_resStartStop_1582_, v___y_1583_, v___y_1584_);
v_res_1588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1588_, 0, _res.v0);
}
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec_ref(v_opts_1578_);
return v_res_1588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal___lam__4(lean_object* v___f_1589_, lean_object* v_lratPath_1590_, uint8_t v_trimProofs_1591_, lean_object* v___f_1592_, lean_object* v_solver_1593_, lean_object* v_timeout_1594_, uint8_t v_binaryProofs_1595_, uint8_t v_solverMode_1596_, lean_object* v___f_1597_, lean_object* v___f_1598_, lean_object* v_cnfHandle_1599_, lean_object* v_cnfPath_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_){
_start:
{
lean_object* v___y_1605_; lean_object* v_toCold_1617_; lean_object* v_options_1618_; lean_object* v_ref_1619_; lean_object* v_inheritedTraceOptions_1620_; uint8_t v_hasTrace_1621_; lean_object* v___x_1622_; uint8_t v___x_1623_; lean_object* v___x_1624_; uint8_t v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v_a_1630_; uint8_t v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v_a_1647_; uint8_t v___y_1657_; lean_object* v___y_1658_; lean_object* v___y_1674_; uint8_t v___y_1694_; lean_object* v___y_1695_; lean_object* v___y_1696_; lean_object* v___y_1697_; lean_object* v_a_1698_; uint8_t v___y_1711_; lean_object* v___y_1712_; lean_object* v___y_1713_; lean_object* v___y_1714_; lean_object* v_a_1715_; uint8_t v___y_1725_; lean_object* v___y_1726_; lean_object* v___y_1749_; 
v_toCold_1617_ = lean_ctor_get(v___y_1601_, 0);
v_options_1618_ = lean_ctor_get(v_toCold_1617_, 2);
v_ref_1619_ = lean_ctor_get(v___y_1601_, 2);
v_inheritedTraceOptions_1620_ = lean_ctor_get(v_toCold_1617_, 11);
v_hasTrace_1621_ = lean_ctor_get_uint8(v_options_1618_, sizeof(void*)*1);
v___x_1622_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__4));
v___x_1623_ = 1;
v___x_1624_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__0___closed__0));
if (v_hasTrace_1621_ == 0)
{
lean_object* v___y_1752_; uint8_t v___y_1753_; 
lean_dec_ref(v___f_1598_);
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1597_);
v___y_1752_ = _res.v0;
v___y_1753_ = _res.v1;
}
if (v___y_1753_ == 0)
{
lean_object* v___x_1754_; 
v___x_1754_ = lean_io_prim_handle_put_str(v_cnfHandle_1599_, v___y_1752_);
lean_dec(v___y_1752_);
if (lean_ptr_tag(v___x_1754_) == 0)
{
lean_object* v___x_1756_; uint8_t v_isShared_1757_; uint8_t v_isSharedCheck_1773_; 
v_isSharedCheck_1773_ = !lean_is_exclusive(v___x_1754_);
if (v_isSharedCheck_1773_ == 0)
{
lean_object* v_unused_1774_; 
v_unused_1774_ = lean_ctor_get(v___x_1754_, 0);
lean_dec(v_unused_1774_);
v___x_1756_ = v___x_1754_;
v_isShared_1757_ = v_isSharedCheck_1773_;
goto v_resetjp_1755_;
}
else
{
lean_dec(v___x_1754_);
v___x_1756_ = lean_box(0);
v_isShared_1757_ = v_isSharedCheck_1773_;
goto v_resetjp_1755_;
}
v_resetjp_1755_:
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_io_prim_handle_flush(v_cnfHandle_1599_);
if (lean_ptr_tag(v___x_1758_) == 0)
{
lean_dec_ref_known(v___x_1758_, 1);
lean_del_object(v___x_1756_);
goto v___jp_1741_;
}
else
{
lean_object* v_a_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1772_; 
lean_dec_ref(v_cnfPath_1600_);
lean_dec_ref(v_solver_1593_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v_a_1759_ = lean_ctor_get(v___x_1758_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1758_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1761_ = v___x_1758_;
v_isShared_1762_ = v_isSharedCheck_1772_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_a_1759_);
lean_dec(v___x_1758_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1772_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v___x_1763_; lean_object* v___x_1765_; 
v___x_1763_ = lean_io_error_to_string(v_a_1759_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set_tag(v___x_1761_, 3);
lean_ctor_set(v___x_1761_, 0, v___x_1763_);
v___x_1765_ = v___x_1761_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1763_);
v___x_1765_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
lean_object* v___x_1767_; 
if (v_isShared_1757_ == 0)
{
lean_ctor_set(v___x_1756_, 0, v___x_1765_);
v___x_1767_ = v___x_1756_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v___x_1765_);
v___x_1767_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v___x_1768_; uint8_t v_tag_1769_; 
lean_inc(v_ref_1619_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v_ref_1619_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
v_tag_1769_ = 1;
struct lean_results_1 _res = {v___x_1768_, v_tag_1769_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1786_; 
lean_dec_ref(v_cnfPath_1600_);
lean_dec_ref(v_solver_1593_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v_a_1775_ = lean_ctor_get(v___x_1754_, 0);
v_isSharedCheck_1786_ = !lean_is_exclusive(v___x_1754_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1777_ = v___x_1754_;
v_isShared_1778_ = v_isSharedCheck_1786_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_a_1775_);
lean_dec(v___x_1754_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1786_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1779_ = lean_io_error_to_string(v_a_1775_);
if (v_isShared_1778_ == 0)
{
lean_ctor_set_tag(v___x_1777_, 3);
lean_ctor_set(v___x_1777_, 0, v___x_1779_);
v___x_1781_ = v___x_1777_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v_tag_1784_; 
v___x_1782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1781_);
lean_inc(v_ref_1619_);
v___x_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1783_, 0, v_ref_1619_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
v_tag_1784_ = 1;
struct lean_results_1 _res = {v___x_1783_, v_tag_1784_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; uint8_t v_tag_1791_; 
lean_dec_ref(v_cnfPath_1600_);
lean_dec_ref(v_solver_1593_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v___x_1787_ = lean_io_error_to_string(v___y_1752_);
v___x_1788_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1787_);
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
lean_inc(v_ref_1619_);
v___x_1790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1790_, 0, v_ref_1619_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v___x_1790_, v_tag_1791_};
return _res;
}
}
else
{
lean_object* v___x_1792_; uint8_t v___x_1793_; lean_object* v___y_1795_; lean_object* v___y_1796_; lean_object* v_a_1797_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v_a_1812_; lean_object* v___y_1815_; lean_object* v___y_1816_; lean_object* v_a_1817_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v_a_1829_; 
v___x_1792_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7);
v___x_1793_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1620_, v_options_1618_, v___x_1792_);
if (v___x_1793_ == 0)
{
lean_object* v___x_1928_; uint8_t v___x_1929_; 
v___x_1928_ = l_Lean_trace_profiler;
v___x_1929_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_options_1618_, v___x_1928_);
if (v___x_1929_ == 0)
{
lean_object* v___y_1930_; uint8_t v___y_1931_; 
lean_dec_ref(v___f_1598_);
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1597_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
lean_object* v___x_1932_; 
v___x_1932_ = lean_io_prim_handle_put_str(v_cnfHandle_1599_, v___y_1930_);
lean_dec(v___y_1930_);
if (lean_ptr_tag(v___x_1932_) == 0)
{
lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1951_; 
v_isSharedCheck_1951_ = !lean_is_exclusive(v___x_1932_);
if (v_isSharedCheck_1951_ == 0)
{
lean_object* v_unused_1952_; 
v_unused_1952_ = lean_ctor_get(v___x_1932_, 0);
lean_dec(v_unused_1952_);
v___x_1934_ = v___x_1932_;
v_isShared_1935_ = v_isSharedCheck_1951_;
goto v_resetjp_1933_;
}
else
{
lean_dec(v___x_1932_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1951_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1936_; 
v___x_1936_ = lean_io_prim_handle_flush(v_cnfHandle_1599_);
if (lean_ptr_tag(v___x_1936_) == 0)
{
lean_dec_ref_known(v___x_1936_, 1);
lean_del_object(v___x_1934_);
goto v___jp_1741_;
}
else
{
lean_object* v_a_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1950_; 
lean_dec_ref(v_cnfPath_1600_);
lean_dec_ref(v_solver_1593_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v_a_1937_ = lean_ctor_get(v___x_1936_, 0);
v_isSharedCheck_1950_ = !lean_is_exclusive(v___x_1936_);
if (v_isSharedCheck_1950_ == 0)
{
v___x_1939_ = v___x_1936_;
v_isShared_1940_ = v_isSharedCheck_1950_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_a_1937_);
lean_dec(v___x_1936_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1950_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v___x_1941_; lean_object* v___x_1943_; 
v___x_1941_ = lean_io_error_to_string(v_a_1937_);
if (v_isShared_1940_ == 0)
{
lean_ctor_set_tag(v___x_1939_, 3);
lean_ctor_set(v___x_1939_, 0, v___x_1941_);
v___x_1943_ = v___x_1939_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v___x_1941_);
v___x_1943_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
lean_object* v___x_1945_; 
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 0, v___x_1943_);
v___x_1945_ = v___x_1934_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
lean_object* v___x_1946_; uint8_t v_tag_1947_; 
lean_inc(v_ref_1619_);
v___x_1946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1946_, 0, v_ref_1619_);
lean_ctor_set(v___x_1946_, 1, v___x_1945_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___x_1946_, v_tag_1947_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1964_; 
lean_dec_ref(v_cnfPath_1600_);
lean_dec_ref(v_solver_1593_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v_a_1953_ = lean_ctor_get(v___x_1932_, 0);
v_isSharedCheck_1964_ = !lean_is_exclusive(v___x_1932_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1955_ = v___x_1932_;
v_isShared_1956_ = v_isSharedCheck_1964_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v___x_1932_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1964_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1957_; lean_object* v___x_1959_; 
v___x_1957_ = lean_io_error_to_string(v_a_1953_);
if (v_isShared_1956_ == 0)
{
lean_ctor_set_tag(v___x_1955_, 3);
lean_ctor_set(v___x_1955_, 0, v___x_1957_);
v___x_1959_ = v___x_1955_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1957_);
v___x_1959_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v_tag_1962_; 
v___x_1960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
lean_inc(v_ref_1619_);
v___x_1961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1961_, 0, v_ref_1619_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v_tag_1962_ = 1;
struct lean_results_1 _res = {v___x_1961_, v_tag_1962_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; uint8_t v_tag_1969_; 
lean_dec_ref(v_cnfPath_1600_);
lean_dec_ref(v_solver_1593_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v___x_1965_ = lean_io_error_to_string(v___y_1930_);
v___x_1966_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
v___x_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1966_);
lean_inc(v_ref_1619_);
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v_ref_1619_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
v_tag_1969_ = 1;
struct lean_results_1 _res = {v___x_1968_, v_tag_1969_};
return _res;
}
}
else
{
goto v___jp_1831_;
}
}
else
{
goto v___jp_1831_;
}
v___jp_1794_:
{
lean_object* v___x_1798_; double v___x_1799_; double v___x_1800_; double v___x_1801_; double v___x_1802_; double v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1798_ = lean_io_mono_nanos_now();
v___x_1799_ = lean_float_of_nat(v___y_1795_);
lean_dec(v___y_1795_);
v___x_1800_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1801_ = lean_float_div(v___x_1799_, v___x_1800_);
v___x_1802_ = lean_float_of_nat(v___x_1798_);
lean_dec(v___x_1798_);
v___x_1803_ = lean_float_div(v___x_1802_, v___x_1800_);
v___x_1804_ = lean_box_float(v___x_1801_);
v___x_1805_ = lean_box_float(v___x_1803_);
v___x_1806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1806_, 0, v___x_1804_);
lean_ctor_set(v___x_1806_, 1, v___x_1805_);
v___x_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1807_, 0, v_a_1797_);
lean_ctor_set(v___x_1807_, 1, v___x_1806_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2(v___x_1622_, v___x_1623_, v___x_1624_, v_options_1618_, v___x_1793_, v___y_1796_, v___f_1598_, v___x_1807_, v___y_1601_, v___y_1602_);
v___x_1808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1808_, 0, _res.v0);
}
v___y_1749_ = v___x_1808_;
goto v___jp_1748_;
}
v___jp_1809_:
{
lean_object* v___x_1813_; 
v___x_1813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1813_, 0, v_a_1812_);
v___y_1795_ = v___y_1810_;
v___y_1796_ = v___y_1811_;
v_a_1797_ = v___x_1813_;
goto v___jp_1794_;
}
v___jp_1814_:
{
lean_object* v___x_1818_; double v___x_1819_; double v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1818_ = lean_io_get_num_heartbeats();
v___x_1819_ = lean_float_of_nat(v___y_1816_);
lean_dec(v___y_1816_);
v___x_1820_ = lean_float_of_nat(v___x_1818_);
lean_dec(v___x_1818_);
v___x_1821_ = lean_box_float(v___x_1819_);
v___x_1822_ = lean_box_float(v___x_1820_);
v___x_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1821_);
lean_ctor_set(v___x_1823_, 1, v___x_1822_);
v___x_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1824_, 0, v_a_1817_);
lean_ctor_set(v___x_1824_, 1, v___x_1823_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__2(v___x_1622_, v___x_1623_, v___x_1624_, v_options_1618_, v___x_1793_, v___y_1815_, v___f_1598_, v___x_1824_, v___y_1601_, v___y_1602_);
v___x_1825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1825_, 0, _res.v0);
}
v___y_1749_ = v___x_1825_;
goto v___jp_1748_;
}
v___jp_1826_:
{
lean_object* v___x_1830_; 
v___x_1830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1830_, 0, v_a_1829_);
v___y_1815_ = v___y_1828_;
v___y_1816_ = v___y_1827_;
v_a_1817_ = v___x_1830_;
goto v___jp_1814_;
}
v___jp_1831_:
{
lean_object* v___y_1832_; uint8_t v___y_1833_; lean_object* v___x_1834_; uint8_t v___x_1835_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(v___y_1602_);
v___y_1832_ = _res.v0;
v___y_1833_ = _res.v1;
}
v___x_1834_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1835_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_options_1618_, v___x_1834_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v___y_1837_; uint8_t v___y_1838_; 
v___x_1836_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1597_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
if (v___y_1838_ == 0)
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_io_prim_handle_put_str(v_cnfHandle_1599_, v___y_1837_);
lean_dec(v___y_1837_);
if (lean_ptr_tag(v___x_1839_) == 0)
{
lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1865_; 
v_isSharedCheck_1865_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1865_ == 0)
{
lean_object* v_unused_1866_; 
v_unused_1866_ = lean_ctor_get(v___x_1839_, 0);
lean_dec(v_unused_1866_);
v___x_1841_ = v___x_1839_;
v_isShared_1842_ = v_isSharedCheck_1865_;
goto v_resetjp_1840_;
}
else
{
lean_dec(v___x_1839_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1865_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v___x_1843_; 
v___x_1843_ = lean_io_prim_handle_flush(v_cnfHandle_1599_);
if (lean_ptr_tag(v___x_1843_) == 0)
{
lean_object* v_a_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1851_; 
lean_del_object(v___x_1841_);
v_a_1844_ = lean_ctor_get(v___x_1843_, 0);
v_isSharedCheck_1851_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1846_ = v___x_1843_;
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_a_1844_);
lean_dec(v___x_1843_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___x_1849_; 
if (v_isShared_1847_ == 0)
{
lean_ctor_set_tag(v___x_1846_, 1);
v___x_1849_ = v___x_1846_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_a_1844_);
v___x_1849_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
v___y_1795_ = v___x_1836_;
v___y_1796_ = v___y_1832_;
v_a_1797_ = v___x_1849_;
goto v___jp_1794_;
}
}
}
else
{
lean_object* v_a_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1864_; 
v_a_1852_ = lean_ctor_get(v___x_1843_, 0);
v_isSharedCheck_1864_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1864_ == 0)
{
v___x_1854_ = v___x_1843_;
v_isShared_1855_ = v_isSharedCheck_1864_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_a_1852_);
lean_dec(v___x_1843_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1864_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1856_; lean_object* v___x_1858_; 
v___x_1856_ = lean_io_error_to_string(v_a_1852_);
if (v_isShared_1855_ == 0)
{
lean_ctor_set_tag(v___x_1854_, 3);
lean_ctor_set(v___x_1854_, 0, v___x_1856_);
v___x_1858_ = v___x_1854_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v___x_1856_);
v___x_1858_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
lean_object* v___x_1860_; 
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 0, v___x_1858_);
v___x_1860_ = v___x_1841_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v___x_1858_);
v___x_1860_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
lean_object* v___x_1861_; 
lean_inc(v_ref_1619_);
v___x_1861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1861_, 0, v_ref_1619_);
lean_ctor_set(v___x_1861_, 1, v___x_1860_);
v___y_1810_ = v___x_1836_;
v___y_1811_ = v___y_1832_;
v_a_1812_ = v___x_1861_;
goto v___jp_1809_;
}
}
}
}
}
}
else
{
lean_object* v_a_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1877_; 
v_a_1867_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1877_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1877_ == 0)
{
v___x_1869_ = v___x_1839_;
v_isShared_1870_ = v_isSharedCheck_1877_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_a_1867_);
lean_dec(v___x_1839_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1877_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = lean_io_error_to_string(v_a_1867_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set_tag(v___x_1869_, 3);
lean_ctor_set(v___x_1869_, 0, v___x_1871_);
v___x_1873_ = v___x_1869_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v___x_1871_);
v___x_1873_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
lean_inc(v_ref_1619_);
v___x_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1875_, 0, v_ref_1619_);
lean_ctor_set(v___x_1875_, 1, v___x_1874_);
v___y_1810_ = v___x_1836_;
v___y_1811_ = v___y_1832_;
v_a_1812_ = v___x_1875_;
goto v___jp_1809_;
}
}
}
}
else
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1878_ = lean_io_error_to_string(v___y_1837_);
v___x_1879_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1878_);
v___x_1880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1879_);
lean_inc(v_ref_1619_);
v___x_1881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1881_, 0, v_ref_1619_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
v___y_1810_ = v___x_1836_;
v___y_1811_ = v___y_1832_;
v_a_1812_ = v___x_1881_;
goto v___jp_1809_;
}
}
else
{
lean_object* v___x_1882_; lean_object* v___y_1883_; uint8_t v___y_1884_; 
v___x_1882_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1597_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
lean_object* v___x_1885_; 
v___x_1885_ = lean_io_prim_handle_put_str(v_cnfHandle_1599_, v___y_1883_);
lean_dec(v___y_1883_);
if (lean_ptr_tag(v___x_1885_) == 0)
{
lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1911_; 
v_isSharedCheck_1911_ = !lean_is_exclusive(v___x_1885_);
if (v_isSharedCheck_1911_ == 0)
{
lean_object* v_unused_1912_; 
v_unused_1912_ = lean_ctor_get(v___x_1885_, 0);
lean_dec(v_unused_1912_);
v___x_1887_ = v___x_1885_;
v_isShared_1888_ = v_isSharedCheck_1911_;
goto v_resetjp_1886_;
}
else
{
lean_dec(v___x_1885_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1911_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
lean_object* v___x_1889_; 
v___x_1889_ = lean_io_prim_handle_flush(v_cnfHandle_1599_);
if (lean_ptr_tag(v___x_1889_) == 0)
{
lean_object* v_a_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1897_; 
lean_del_object(v___x_1887_);
v_a_1890_ = lean_ctor_get(v___x_1889_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1889_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1892_ = v___x_1889_;
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_a_1890_);
lean_dec(v___x_1889_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1895_; 
if (v_isShared_1893_ == 0)
{
lean_ctor_set_tag(v___x_1892_, 1);
v___x_1895_ = v___x_1892_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_a_1890_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
v___y_1815_ = v___y_1832_;
v___y_1816_ = v___x_1882_;
v_a_1817_ = v___x_1895_;
goto v___jp_1814_;
}
}
}
else
{
lean_object* v_a_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1910_; 
v_a_1898_ = lean_ctor_get(v___x_1889_, 0);
v_isSharedCheck_1910_ = !lean_is_exclusive(v___x_1889_);
if (v_isSharedCheck_1910_ == 0)
{
v___x_1900_ = v___x_1889_;
v_isShared_1901_ = v_isSharedCheck_1910_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_a_1898_);
lean_dec(v___x_1889_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1910_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1902_; lean_object* v___x_1904_; 
v___x_1902_ = lean_io_error_to_string(v_a_1898_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set_tag(v___x_1900_, 3);
lean_ctor_set(v___x_1900_, 0, v___x_1902_);
v___x_1904_ = v___x_1900_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1902_);
v___x_1904_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
lean_object* v___x_1906_; 
if (v_isShared_1888_ == 0)
{
lean_ctor_set(v___x_1887_, 0, v___x_1904_);
v___x_1906_ = v___x_1887_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v___x_1904_);
v___x_1906_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
lean_object* v___x_1907_; 
lean_inc(v_ref_1619_);
v___x_1907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1907_, 0, v_ref_1619_);
lean_ctor_set(v___x_1907_, 1, v___x_1906_);
v___y_1827_ = v___x_1882_;
v___y_1828_ = v___y_1832_;
v_a_1829_ = v___x_1907_;
goto v___jp_1826_;
}
}
}
}
}
}
else
{
lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1923_; 
v_a_1913_ = lean_ctor_get(v___x_1885_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1885_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1915_ = v___x_1885_;
v_isShared_1916_ = v_isSharedCheck_1923_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_dec(v___x_1885_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1923_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1917_; lean_object* v___x_1919_; 
v___x_1917_ = lean_io_error_to_string(v_a_1913_);
if (v_isShared_1916_ == 0)
{
lean_ctor_set_tag(v___x_1915_, 3);
lean_ctor_set(v___x_1915_, 0, v___x_1917_);
v___x_1919_ = v___x_1915_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1917_);
v___x_1919_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; 
v___x_1920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_inc(v_ref_1619_);
v___x_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1921_, 0, v_ref_1619_);
lean_ctor_set(v___x_1921_, 1, v___x_1920_);
v___y_1827_ = v___x_1882_;
v___y_1828_ = v___y_1832_;
v_a_1829_ = v___x_1921_;
goto v___jp_1826_;
}
}
}
}
else
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1924_ = lean_io_error_to_string(v___y_1883_);
v___x_1925_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1924_);
v___x_1926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
lean_inc(v_ref_1619_);
v___x_1927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1927_, 0, v_ref_1619_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
v___y_1827_ = v___x_1882_;
v___y_1828_ = v___y_1832_;
v_a_1829_ = v___x_1927_;
goto v___jp_1826_;
}
}
}
}
v___jp_1604_:
{
if (lean_ptr_tag(v___y_1605_) == 0)
{
lean_object* v_a_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1614_; 
v_a_1606_ = lean_ctor_get(v___y_1605_, 0);
v_isSharedCheck_1614_ = !lean_is_exclusive(v___y_1605_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1608_ = v___y_1605_;
v_isShared_1609_ = v_isSharedCheck_1614_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_a_1606_);
lean_dec(v___y_1605_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1614_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1611_; 
if (v_isShared_1609_ == 0)
{
lean_ctor_set_tag(v___x_1608_, 1);
v___x_1611_ = v___x_1608_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v_a_1606_);
v___x_1611_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
uint8_t v_tag_1612_; 
v_tag_1612_ = 0;
struct lean_results_1 _res = {v___x_1611_, v_tag_1612_};
return _res;
}
}
}
else
{
lean_object* v_a_1615_; uint8_t v_tag_1616_; 
v_a_1615_ = lean_ctor_get(v___y_1605_, 0);
lean_inc(v_a_1615_);
lean_dec_ref_known(v___y_1605_, 1);
v_tag_1616_ = 1;
struct lean_results_1 _res = {v_a_1615_, v_tag_1616_};
return _res;
}
}
v___jp_1625_:
{
lean_object* v___x_1631_; double v___x_1632_; double v___x_1633_; double v___x_1634_; double v___x_1635_; double v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1631_ = lean_io_mono_nanos_now();
v___x_1632_ = lean_float_of_nat(v___y_1627_);
lean_dec(v___y_1627_);
v___x_1633_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1634_ = lean_float_div(v___x_1632_, v___x_1633_);
v___x_1635_ = lean_float_of_nat(v___x_1631_);
lean_dec(v___x_1631_);
v___x_1636_ = lean_float_div(v___x_1635_, v___x_1633_);
v___x_1637_ = lean_box_float(v___x_1634_);
v___x_1638_ = lean_box_float(v___x_1636_);
v___x_1639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1637_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
v___x_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1640_, 0, v_a_1630_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0(v___x_1622_, v___x_1623_, v___x_1624_, v___y_1629_, v___y_1626_, v___y_1628_, v___f_1589_, v___x_1640_, v___y_1601_, v___y_1602_);
v___x_1641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1641_, 0, _res.v0);
}
v___y_1605_ = v___x_1641_;
goto v___jp_1604_;
}
v___jp_1642_:
{
lean_object* v___x_1648_; double v___x_1649_; double v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1648_ = lean_io_get_num_heartbeats();
v___x_1649_ = lean_float_of_nat(v___y_1644_);
lean_dec(v___y_1644_);
v___x_1650_ = lean_float_of_nat(v___x_1648_);
lean_dec(v___x_1648_);
v___x_1651_ = lean_box_float(v___x_1649_);
v___x_1652_ = lean_box_float(v___x_1650_);
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1651_);
lean_ctor_set(v___x_1653_, 1, v___x_1652_);
v___x_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1654_, 0, v_a_1647_);
lean_ctor_set(v___x_1654_, 1, v___x_1653_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__0(v___x_1622_, v___x_1623_, v___x_1624_, v___y_1646_, v___y_1643_, v___y_1645_, v___f_1589_, v___x_1654_, v___y_1601_, v___y_1602_);
v___x_1655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1655_, 0, _res.v0);
}
v___y_1605_ = v___x_1655_;
goto v___jp_1604_;
}
v___jp_1656_:
{
lean_object* v___y_1659_; uint8_t v___y_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(v___y_1602_);
v___y_1659_ = _res.v0;
v___y_1660_ = _res.v1;
}
v___x_1661_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1662_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v___y_1658_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; lean_object* v___y_1664_; uint8_t v___y_1665_; 
v___x_1663_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_1590_, v_trimProofs_1591_, v___y_1601_, v___y_1602_);
v___y_1664_ = _res.v0;
v___y_1665_ = _res.v1;
}
lean_dec_ref(v_lratPath_1590_);
if (v___y_1665_ == 0)
{
lean_object* v___x_1666_; 
v___x_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1666_, 0, v___y_1664_);
v___y_1626_ = v___y_1657_;
v___y_1627_ = v___x_1663_;
v___y_1628_ = v___y_1659_;
v___y_1629_ = v___y_1658_;
v_a_1630_ = v___x_1666_;
goto v___jp_1625_;
}
else
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1667_, 0, v___y_1664_);
v___y_1626_ = v___y_1657_;
v___y_1627_ = v___x_1663_;
v___y_1628_ = v___y_1659_;
v___y_1629_ = v___y_1658_;
v_a_1630_ = v___x_1667_;
goto v___jp_1625_;
}
}
else
{
lean_object* v___x_1668_; lean_object* v___y_1669_; uint8_t v___y_1670_; 
v___x_1668_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_1590_, v_trimProofs_1591_, v___y_1601_, v___y_1602_);
v___y_1669_ = _res.v0;
v___y_1670_ = _res.v1;
}
lean_dec_ref(v_lratPath_1590_);
if (v___y_1670_ == 0)
{
lean_object* v___x_1671_; 
v___x_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1671_, 0, v___y_1669_);
v___y_1643_ = v___y_1657_;
v___y_1644_ = v___x_1668_;
v___y_1645_ = v___y_1659_;
v___y_1646_ = v___y_1658_;
v_a_1647_ = v___x_1671_;
goto v___jp_1642_;
}
else
{
lean_object* v___x_1672_; 
v___x_1672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1672_, 0, v___y_1669_);
v___y_1643_ = v___y_1657_;
v___y_1644_ = v___x_1668_;
v___y_1645_ = v___y_1659_;
v___y_1646_ = v___y_1658_;
v_a_1647_ = v___x_1672_;
goto v___jp_1642_;
}
}
}
v___jp_1673_:
{
if (lean_ptr_tag(v___y_1674_) == 0)
{
lean_object* v_a_1675_; 
v_a_1675_ = lean_ctor_get(v___y_1674_, 0);
lean_inc(v_a_1675_);
lean_dec_ref_known(v___y_1674_, 1);
if (lean_obj_tag(v_a_1675_) == 0)
{
lean_object* v_assignment_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1684_; 
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v_assignment_1676_ = lean_ctor_get(v_a_1675_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v_a_1675_);
if (v_isSharedCheck_1684_ == 0)
{
v___x_1678_ = v_a_1675_;
v_isShared_1679_ = v_isSharedCheck_1684_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_assignment_1676_);
lean_dec(v_a_1675_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1684_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
lean_object* v___x_1681_; 
if (v_isShared_1679_ == 0)
{
v___x_1681_ = v___x_1678_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v_assignment_1676_);
v___x_1681_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
uint8_t v_tag_1682_; 
v_tag_1682_ = 0;
struct lean_results_1 _res = {v___x_1681_, v_tag_1682_};
return _res;
}
}
}
else
{
lean_dec(v_a_1675_);
if (v_hasTrace_1621_ == 0)
{
lean_object* v___x_1685_; 
lean_dec_ref(v___f_1589_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_1590_, v_trimProofs_1591_, v___y_1601_, v___y_1602_);
v___x_1685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1685_, 0, _res.v0);
}
lean_dec_ref(v_lratPath_1590_);
v___y_1605_ = v___x_1685_;
goto v___jp_1604_;
}
else
{
lean_object* v___x_1686_; uint8_t v___x_1687_; 
v___x_1686_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7);
v___x_1687_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1620_, v_options_1618_, v___x_1686_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1688_; uint8_t v___x_1689_; 
v___x_1688_ = l_Lean_trace_profiler;
v___x_1689_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_options_1618_, v___x_1688_);
if (v___x_1689_ == 0)
{
lean_object* v___x_1690_; 
lean_dec_ref(v___f_1589_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_1590_, v_trimProofs_1591_, v___y_1601_, v___y_1602_);
v___x_1690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1690_, 0, _res.v0);
}
lean_dec_ref(v_lratPath_1590_);
v___y_1605_ = v___x_1690_;
goto v___jp_1604_;
}
else
{
v___y_1657_ = v___x_1687_;
v___y_1658_ = v_options_1618_;
goto v___jp_1656_;
}
}
else
{
v___y_1657_ = v___x_1687_;
v___y_1658_ = v_options_1618_;
goto v___jp_1656_;
}
}
}
}
else
{
lean_object* v_a_1691_; uint8_t v_tag_1692_; 
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v_a_1691_ = lean_ctor_get(v___y_1674_, 0);
lean_inc(v_a_1691_);
lean_dec_ref_known(v___y_1674_, 1);
v_tag_1692_ = 1;
struct lean_results_1 _res = {v_a_1691_, v_tag_1692_};
return _res;
}
}
v___jp_1693_:
{
lean_object* v___x_1699_; double v___x_1700_; double v___x_1701_; double v___x_1702_; double v___x_1703_; double v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1699_ = lean_io_mono_nanos_now();
v___x_1700_ = lean_float_of_nat(v___y_1695_);
lean_dec(v___y_1695_);
v___x_1701_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1702_ = lean_float_div(v___x_1700_, v___x_1701_);
v___x_1703_ = lean_float_of_nat(v___x_1699_);
lean_dec(v___x_1699_);
v___x_1704_ = lean_float_div(v___x_1703_, v___x_1701_);
v___x_1705_ = lean_box_float(v___x_1702_);
v___x_1706_ = lean_box_float(v___x_1704_);
v___x_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1705_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
v___x_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1708_, 0, v_a_1698_);
lean_ctor_set(v___x_1708_, 1, v___x_1707_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1(v___x_1622_, v___x_1623_, v___x_1624_, v___y_1696_, v___y_1694_, v___y_1697_, v___f_1592_, v___x_1708_, v___y_1601_, v___y_1602_);
v___x_1709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1709_, 0, _res.v0);
}
v___y_1674_ = v___x_1709_;
goto v___jp_1673_;
}
v___jp_1710_:
{
lean_object* v___x_1716_; double v___x_1717_; double v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1716_ = lean_io_get_num_heartbeats();
v___x_1717_ = lean_float_of_nat(v___y_1712_);
lean_dec(v___y_1712_);
v___x_1718_ = lean_float_of_nat(v___x_1716_);
lean_dec(v___x_1716_);
v___x_1719_ = lean_box_float(v___x_1717_);
v___x_1720_ = lean_box_float(v___x_1718_);
v___x_1721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1719_);
lean_ctor_set(v___x_1721_, 1, v___x_1720_);
v___x_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1722_, 0, v_a_1715_);
lean_ctor_set(v___x_1722_, 1, v___x_1721_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__1(v___x_1622_, v___x_1623_, v___x_1624_, v___y_1713_, v___y_1711_, v___y_1714_, v___f_1592_, v___x_1722_, v___y_1601_, v___y_1602_);
v___x_1723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1723_, 0, _res.v0);
}
v___y_1674_ = v___x_1723_;
goto v___jp_1673_;
}
v___jp_1724_:
{
lean_object* v___y_1727_; uint8_t v___y_1728_; lean_object* v___x_1729_; uint8_t v___x_1730_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__1___redArg(v___y_1602_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
v___x_1729_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1730_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v___y_1726_, v___x_1729_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1731_; lean_object* v___y_1732_; uint8_t v___y_1733_; 
v___x_1731_ = lean_io_mono_nanos_now();
lean_inc_ref(v_lratPath_1590_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_External_satQuery(v_solver_1593_, v_cnfPath_1600_, v_lratPath_1590_, v_timeout_1594_, v_binaryProofs_1595_, v_solverMode_1596_, v___y_1601_, v___y_1602_);
v___y_1732_ = _res.v0;
v___y_1733_ = _res.v1;
}
if (v___y_1733_ == 0)
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___y_1732_);
v___y_1694_ = v___y_1725_;
v___y_1695_ = v___x_1731_;
v___y_1696_ = v___y_1726_;
v___y_1697_ = v___y_1727_;
v_a_1698_ = v___x_1734_;
goto v___jp_1693_;
}
else
{
lean_object* v___x_1735_; 
v___x_1735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1735_, 0, v___y_1732_);
v___y_1694_ = v___y_1725_;
v___y_1695_ = v___x_1731_;
v___y_1696_ = v___y_1726_;
v___y_1697_ = v___y_1727_;
v_a_1698_ = v___x_1735_;
goto v___jp_1693_;
}
}
else
{
lean_object* v___x_1736_; lean_object* v___y_1737_; uint8_t v___y_1738_; 
v___x_1736_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_lratPath_1590_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_External_satQuery(v_solver_1593_, v_cnfPath_1600_, v_lratPath_1590_, v_timeout_1594_, v_binaryProofs_1595_, v_solverMode_1596_, v___y_1601_, v___y_1602_);
v___y_1737_ = _res.v0;
v___y_1738_ = _res.v1;
}
if (v___y_1738_ == 0)
{
lean_object* v___x_1739_; 
v___x_1739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1739_, 0, v___y_1737_);
v___y_1711_ = v___y_1725_;
v___y_1712_ = v___x_1736_;
v___y_1713_ = v___y_1726_;
v___y_1714_ = v___y_1727_;
v_a_1715_ = v___x_1739_;
goto v___jp_1710_;
}
else
{
lean_object* v___x_1740_; 
v___x_1740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___y_1737_);
v___y_1711_ = v___y_1725_;
v___y_1712_ = v___x_1736_;
v___y_1713_ = v___y_1726_;
v___y_1714_ = v___y_1727_;
v_a_1715_ = v___x_1740_;
goto v___jp_1710_;
}
}
}
v___jp_1741_:
{
if (v_hasTrace_1621_ == 0)
{
lean_object* v___x_1742_; 
lean_dec_ref(v___f_1592_);
lean_inc_ref(v_lratPath_1590_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_External_satQuery(v_solver_1593_, v_cnfPath_1600_, v_lratPath_1590_, v_timeout_1594_, v_binaryProofs_1595_, v_solverMode_1596_, v___y_1601_, v___y_1602_);
v___x_1742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1742_, 0, _res.v0);
}
v___y_1674_ = v___x_1742_;
goto v___jp_1673_;
}
else
{
lean_object* v___x_1743_; uint8_t v___x_1744_; 
v___x_1743_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7, &l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_LratCert_load___closed__7);
v___x_1744_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1620_, v_options_1618_, v___x_1743_);
if (v___x_1744_ == 0)
{
lean_object* v___x_1745_; uint8_t v___x_1746_; 
v___x_1745_ = l_Lean_trace_profiler;
v___x_1746_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_LratCert_load_spec__2(v_options_1618_, v___x_1745_);
if (v___x_1746_ == 0)
{
lean_object* v___x_1747_; 
lean_dec_ref(v___f_1592_);
lean_inc_ref(v_lratPath_1590_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_External_satQuery(v_solver_1593_, v_cnfPath_1600_, v_lratPath_1590_, v_timeout_1594_, v_binaryProofs_1595_, v_solverMode_1596_, v___y_1601_, v___y_1602_);
v___x_1747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1747_, 0, _res.v0);
}
v___y_1674_ = v___x_1747_;
goto v___jp_1673_;
}
else
{
v___y_1725_ = v___x_1744_;
v___y_1726_ = v_options_1618_;
goto v___jp_1724_;
}
}
else
{
v___y_1725_ = v___x_1744_;
v___y_1726_ = v_options_1618_;
goto v___jp_1724_;
}
}
}
v___jp_1748_:
{
if (lean_ptr_tag(v___y_1749_) == 0)
{
lean_dec_ref_known(v___y_1749_, 1);
goto v___jp_1741_;
}
else
{
lean_object* v_a_1750_; uint8_t v_tag_1751_; 
lean_dec_ref(v_cnfPath_1600_);
lean_dec_ref(v_solver_1593_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_lratPath_1590_);
lean_dec_ref(v___f_1589_);
v_a_1750_ = lean_ctor_get(v___y_1749_, 0);
lean_inc(v_a_1750_);
lean_dec_ref_known(v___y_1749_, 1);
v_tag_1751_ = 1;
struct lean_results_1 _res = {v_a_1750_, v_tag_1751_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___lam__4___boxed(lean_object* v___f_1970_, lean_object* v_lratPath_1971_, lean_object* v_trimProofs_1972_, lean_object* v___f_1973_, lean_object* v_solver_1974_, lean_object* v_timeout_1975_, lean_object* v_binaryProofs_1976_, lean_object* v_solverMode_1977_, lean_object* v___f_1978_, lean_object* v___f_1979_, lean_object* v_cnfHandle_1980_, lean_object* v_cnfPath_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
uint8_t v_trimProofs_boxed_1985_; uint8_t v_binaryProofs_boxed_1986_; uint8_t v_solverMode_boxed_1987_; lean_object* v_res_1988_; 
v_trimProofs_boxed_1985_ = lean_unbox(v_trimProofs_1972_);
v_binaryProofs_boxed_1986_ = lean_unbox(v_binaryProofs_1976_);
v_solverMode_boxed_1987_ = lean_unbox(v_solverMode_1977_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal___lam__4(v___f_1970_, v_lratPath_1971_, v_trimProofs_boxed_1985_, v___f_1973_, v_solver_1974_, v_timeout_1975_, v_binaryProofs_boxed_1986_, v_solverMode_boxed_1987_, v___f_1978_, v___f_1979_, v_cnfHandle_1980_, v_cnfPath_1981_, v___y_1982_, v___y_1983_);
v_res_1988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1988_, 0, _res.v0);
}
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
lean_dec(v_cnfHandle_1980_);
lean_dec(v_timeout_1975_);
return v_res_1988_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal(lean_object* v_cnf_1992_, lean_object* v_solver_1993_, lean_object* v_lratPath_1994_, uint8_t v_trimProofs_1995_, lean_object* v_timeout_1996_, uint8_t v_binaryProofs_1997_, uint8_t v_solverMode_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_){
_start:
{
lean_object* v___f_2002_; lean_object* v___f_2003_; lean_object* v___f_2004_; lean_object* v___f_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___f_2009_; 
v___f_2002_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_runExternal___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2002_, 0, v_cnf_1992_);
v___f_2003_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_runExternal___closed__0));
v___f_2004_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_runExternal___closed__1));
v___f_2005_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_runExternal___closed__2));
v___x_2006_ = lean_box(v_trimProofs_1995_);
v___x_2007_ = lean_box(v_binaryProofs_1997_);
v___x_2008_ = lean_box(v_solverMode_1998_);
v___f_2009_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_runExternal___lam__4___boxed), 15, 10);
lean_closure_set(v___f_2009_, 0, v___f_2004_);
lean_closure_set(v___f_2009_, 1, v_lratPath_1994_);
lean_closure_set(v___f_2009_, 2, v___x_2006_);
lean_closure_set(v___f_2009_, 3, v___f_2003_);
lean_closure_set(v___f_2009_, 4, v_solver_1993_);
lean_closure_set(v___f_2009_, 5, v_timeout_1996_);
lean_closure_set(v___f_2009_, 6, v___x_2007_);
lean_closure_set(v___f_2009_, 7, v___x_2008_);
lean_closure_set(v___f_2009_, 8, v___f_2002_);
lean_closure_set(v___f_2009_, 9, v___f_2005_);
return l_IO_FS_withTempFile___at___00Lean_Meta_Tactic_BVDecide_runExternal_spec__3___redArg(v___f_2009_, v_a_1999_, v_a_2000_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_runExternal___boxed(lean_object* v_cnf_2012_, lean_object* v_solver_2013_, lean_object* v_lratPath_2014_, lean_object* v_trimProofs_2015_, lean_object* v_timeout_2016_, lean_object* v_binaryProofs_2017_, lean_object* v_solverMode_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_){
_start:
{
uint8_t v_trimProofs_boxed_2022_; uint8_t v_binaryProofs_boxed_2023_; uint8_t v_solverMode_boxed_2024_; lean_object* v_res_2025_; 
v_trimProofs_boxed_2022_ = lean_unbox(v_trimProofs_2015_);
v_binaryProofs_boxed_2023_ = lean_unbox(v_binaryProofs_2017_);
v_solverMode_boxed_2024_ = lean_unbox(v_solverMode_2018_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v_cnf_2012_, v_solver_2013_, v_lratPath_2014_, v_trimProofs_boxed_2022_, v_timeout_2016_, v_binaryProofs_boxed_2023_, v_solverMode_boxed_2024_, v_a_2019_, v_a_2020_);
v_res_2025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2025_, 0, _res.v0);
}
lean_dec(v_a_2020_);
lean_dec_ref(v_a_2019_);
return v_res_2025_;
}
}
lean_object* runtime_initialize_Std_Tactic_BVDecide_LRAT_Checker(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_LRAT_Parser(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_External(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Tactic_BVDecide_LRAT_Checker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_LRAT_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_External(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction = _init_l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Tactic_BVDecide_LRAT_Checker(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_LRAT_Parser(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_External(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Tactic_BVDecide_LRAT_Checker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_LRAT_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_External(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(builtin);
}
#ifdef __cplusplus
}
#endif
